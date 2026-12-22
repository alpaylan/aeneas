(** This files contains passes we apply on the AST *before* calling the
    (concrete/symbolic) interpreter on it *)

open Types
open TypesUtils
open Expressions
open ExpressionsUtils
open LlbcAst
open Utils
open LlbcAstUtils
open Errors

let log = Logging.pre_passes_log

let statement_to_string (crate : crate) =
  let fmt_env = Print.crate_to_fmt_env crate in
  Print.statement_to_string fmt_env "" "  "

let call_to_string (crate : crate) =
  let fmt_env = Print.crate_to_fmt_env crate in
  Print.call_to_string fmt_env "  "

let fun_decl_ref_to_string (crate : crate) =
  let fmt_env = Print.crate_to_fmt_env crate in
  Print.fun_decl_ref_to_string fmt_env

let generic_args_to_string (crate : crate) (generics : generic_args) =
  let fmt_env = Print.crate_to_fmt_env crate in
  let generics, traits = Print.generic_args_to_strings fmt_env generics in
  "<" ^ String.concat ", " (generics @ traits) ^ ">"

let generic_params_to_string (crate : crate) (generics : generic_params) =
  let fmt_env = Print.crate_to_fmt_env crate in
  let generics, traits = Print.generic_params_to_strings fmt_env generics in
  "<" ^ String.concat ", " (generics @ traits) ^ ">"

(** Erase the useless body regions.

    We erase the body regions which appear in:
    - locals
    - places

    We only keep those used in function calls. *)
let erase_body_regions (crate : crate) (f : fun_decl) : fun_decl =
  let f0 = f in

  let erase_visitor =
    object
      inherit [_] map_statement

      method! visit_fn_operand _ x =
        (* Do not erase the use of body regions inside function operands *)
        x

      method! visit_RBody _ _ = RErased
      method! visit_RVar _ _ = RErased
    end
  in

  (* Map  *)
  let body =
    match f.body with
    | StructuredBody body ->
        let body =
          {
            body with
            locals =
              {
                body.locals with
                locals =
                  List.map Contexts.local_erase_regions body.locals.locals;
              };
          }
        in
        StructuredBody
          { body with body = erase_visitor#visit_block 0 body.body }
    | other -> other
  in

  let f : fun_decl = { f with body } in
  [%ldebug
    let env = Print.crate_to_fmt_env crate in
    "Before/after [erase_body_regions]:\n"
    ^ Print.fun_decl_to_string env "" "  " f0
    ^ "\n\n"
    ^ Print.fun_decl_to_string env "" "  " f];
  f

(** Replace the occurrences of [core::intrinsics::unreachable] with
    [UndefinedBehavior]. This helps with the analyzes and the symbolic
    evaluation (in particular, we stop the evaluation when encountering an
    [UndefinedBehavior] - this can help us avoid merging control-flow after a
    match for instance *)
let remove_unreachable (crate : crate) (f : fun_decl) : fun_decl =
  let impl_pat = NameMatcher.parse_pattern "core::intrinsics::unreachable" in
  let match_name = ExtractName.match_name crate in

  let is_unreachable (st : statement) : bool =
    match st.kind with
    | Call (call, _, _) -> (
        match call.func with
        | FnOpRegular { kind; _ } -> (
            match kind with
            | Fun fid ->
                let fun_decl =
                  [%silent_unwrap_opt_span] (Some st.span)
                    (FunDeclId.Map.find_opt fid crate.fun_decls)
                in
                match_name impl_pat fun_decl.item_meta.name
            | _ -> false)
        | FnOpDynamic _ -> false)
    | _ -> false
  in
  let rec update (stl : statement list) : statement list =
    match stl with
    | [] -> []
    | st :: stl ->
        if is_unreachable st then [ { st with kind = UndefinedBehavior } ]
        else st :: update stl
  in
  let visitor =
    object
      inherit [_] map_statement_base as super

      method! visit_block env b =
        let b = { b with statements = update b.statements } in
        super#visit_block env b
    end
  in
  match f.body with
  | StructuredBody body ->
      let body = { body with body = visitor#visit_block () body.body } in
      { f with body = StructuredBody body }
  | _ -> f

(** The Rust compiler generates a unique implementation of [Default] for arrays
    for every choice of length. For instance, if we write:
    {[
      let a: [u8; 32] = default ();
      let b: [u8; 64] = default ();
      ...
    ]}
    then rustc will introduce two different implementations of [Default]: an
    implementation for [u8; 32] and a different one for [u8; 64].

    For the purpose of the translation, we prefer using a single implementation
    which is generic in the length of the array. This pass thus replaces all the
    implementations of [Default<[T; N]>] with a single implementation.

    Concretely, we spot all the instances of [Default<[T; N]>] where [N] is a
    concrete array. We update the first such implementation so that it becomes
    generic in the length of the array, and replace all the other ones with this
    implementation. We also remove the useless implementations. *)
let update_array_default (crate : crate) : crate =
  let pctx = Print.crate_to_fmt_env crate in
  let impl_pat = NameMatcher.parse_pattern "core::default::Default" in
  let match_name = ExtractName.match_name crate in

  (* Helper: check whether a trait impl matches the [Default<[T; N]>] pattern,
     and if so return its array length [N]. We ignore the case where the length
     is equal to 0, because in this case rustc uses a different impl which
     doesn't require that the type of the elements also has a default
     implementation. *)
  let matches_default_array (impl : trait_impl) : constant_expr option =
    let trait_decl =
      [%silent_unwrap_opt_span] (Some impl.item_meta.span)
        (TraitDeclId.Map.find_opt impl.impl_trait.id crate.trait_decls)
    in
    if not (match_name impl_pat trait_decl.item_meta.name) then None
    else
      match impl.impl_trait.generics with
      | {
       regions = [];
       types =
         [
           TArray
             ( TVar (Free _),
               ({ kind = CInteger (UnsignedInteger (Usize, nv)); _ } as n),
               _ );
         ];
       const_generics = [];
       trait_refs = _;
      }
        when Z.to_int nv != 0 -> Some n
      | _ -> None
  in

  (* First pass: collect all the trait impls matching [Default<[T; N]>] and
     their default methods, together with the array length [N]. *)
  let impls = ref TraitImplId.TreeMap.empty in
  let methods = ref FunDeclId.TreeMap.empty in
  TraitImplId.Map.iter
    (fun _ (impl : trait_impl) ->
      match matches_default_array impl with
      | None -> ()
      | Some n ->
          [%ldebug
            "found a matching impl.\n - decl_generics: "
            ^ Print.generic_args_to_string pctx impl.impl_trait.generics];
          impls := TraitImplId.TreeMap.add impl.def_id n !impls;
          [%sanity_check_opt_span] None
            (TraitMethodId.Map.cardinal impl.methods = 1);
          let meth = List.hd (TraitMethodId.Map.values impl.methods) in
          [%sanity_check_opt_span] None
            (meth.binder_params = empty_generic_params);
          let method_id = meth.binder_value.id in
          methods := FunDeclId.TreeMap.add method_id n !methods)
    crate.trait_impls;
  let impls = !impls in
  let methods = !methods in

  (* If we didn't find any matching impl, there is nothing to do. *)
  if TraitImplId.TreeMap.is_empty impls then crate
  else
    (* Pick the impl into which we will merge all the others.  Prefer the smallest id
       among the impls whose def_id appears in the declarations to extract, so that the
       merged impl is actually emitted. If none of the matching impls is in the
       declarations, fall back to the smallest id: the merging is still useful so that
       builtin name mappings (which match the generic pattern [@T; @N]) can resolve
       references at use sites. *)
    let decl_ids = ref TraitImplId.TreeSet.empty in
    let collect_visitor =
      object
        inherit [_] iter_crate

        method! visit_trait_impl_id _ id =
          TraitImplId.TreeSet.add_in_place id decl_ids
      end
    in
    List.iter
      (collect_visitor#visit_declaration_group ())
      (Option.get crate.declarations);
    let impls_in_decls =
      TraitImplId.TreeMap.filter
        (fun id _ -> TraitImplId.TreeSet.mem id !decl_ids)
        impls
    in
    let merged_impl_id, _ =
      if TraitImplId.TreeMap.is_empty impls_in_decls then
        TraitImplId.TreeMap.min_binding impls
      else TraitImplId.TreeMap.min_binding impls_in_decls
    in
    let merged_impl =
      [%silent_unwrap_opt_span] None
        (TraitImplId.Map.find_opt merged_impl_id crate.trait_impls)
    in
    let merged_method =
      let meth = List.hd (TraitMethodId.Map.values merged_impl.methods) in
      meth.binder_value.id
    in

    (* Update the chosen merged_impl in place: make it generic in the
       array length. *)
    let merged_impl =
      let cg_id = ConstGenericVarId.zero in
      let cg : Types.constant_expr =
        { kind = CVar (Free cg_id); ty = TypesUtils.mk_usize_ty }
      in
      let elem_ty =
        match merged_impl.impl_trait.generics.types with
        | [ TArray ((TVar (Free _) as elem_ty), _, _) ] -> elem_ty
        | _ -> [%internal_error] merged_impl.item_meta.span
      in
      let generics =
        {
          merged_impl.impl_trait.generics with
          types = [ TArray (elem_ty, cg, None) ];
        }
      in
      let impl_trait = { merged_impl.impl_trait with generics } in
      let params =
        {
          merged_impl.generics with
          const_generics =
            [ { index = cg_id; name = "N"; ty = TypesUtils.mk_usize_ty } ];
        }
      in
      { merged_impl with impl_trait; generics = params }
    in

    (* Replace [merged_impl] in [crate.trait_impls] and filter out the
       other matching impls. *)
    let crate =
      {
        crate with
        trait_impls =
          TraitImplId.Map.filter_map
            (fun id impl ->
              if id = merged_impl.def_id then Some merged_impl
              else if TraitImplId.TreeMap.mem id impls then None
              else Some impl)
            crate.trait_impls;
      }
    in

    (* Filter the functions *)
    let visit_fun id (fdecl : fun_decl) =
      match FunDeclId.TreeMap.find_opt id methods with
      | None -> Some fdecl
      | Some _ ->
          if id = merged_method then (
            (* Update the method *)
            let cg_id = ConstGenericVarId.zero in
            let cg : Types.constant_expr =
              { kind = CVar (Free cg_id); ty = TypesUtils.mk_usize_ty }
            in
            let sg = fdecl.signature in
            [%sanity_check_opt_span] None (sg.inputs = []);
            match sg.output with
            | TArray ((TVar (Free _) as elem_ty), _, _) ->
                let generics =
                  {
                    fdecl.generics with
                    const_generics =
                      [
                        {
                          index = cg_id;
                          name = "N";
                          ty = TypesUtils.mk_usize_ty;
                        };
                      ];
                  }
                in
                let sg = { sg with output = TArray (elem_ty, cg, None) } in
                let fdecl = { fdecl with signature = sg; generics } in
                Some fdecl
            | _ -> [%internal_error] fdecl.item_meta.span)
          else (* Filter *)
            None
    in
    let filter_ids_visitor =
      object
        inherit [_] filter_decl_id

        method! visit_trait_impl_id _ id =
          match TraitImplId.TreeMap.find_opt id impls with
          | None -> Some id
          | Some _ -> if id = merged_impl.def_id then Some id else None

        method! visit_fun_decl_id _ id =
          match FunDeclId.TreeMap.find_opt id methods with
          | None -> Some id
          | Some _ -> if id = merged_method then Some id else None
      end
    in
    let crate =
      {
        crate with
        fun_decls = FunDeclId.Map.filter_map visit_fun crate.fun_decls;
        declarations =
          Some
            (filter_ids_visitor#visit_declaration_groups ()
               (Option.get crate.declarations));
      }
    in

    (* Update all the definitions in the crate *)
    let visitor =
      object
        inherit [_] map_crate_with_span as super

        method! visit_TraitImpl env impl_ref =
          match TraitImplId.TreeMap.find_opt impl_ref.id impls with
          | None -> super#visit_TraitImpl env impl_ref
          | Some n ->
              super#visit_TraitImpl env
                {
                  id = merged_impl.def_id;
                  generics = { impl_ref.generics with const_generics = [ n ] };
                }

        method! visit_fn_ptr env fn_ptr =
          match fn_ptr.kind with
          | Fun fid -> begin
              match FunDeclId.TreeMap.find_opt fid methods with
              | None -> super#visit_fn_ptr env fn_ptr
              | Some n ->
                  let fn_ptr =
                    {
                      kind = Fun merged_method;
                      generics = { fn_ptr.generics with const_generics = [ n ] };
                    }
                  in
                  super#visit_fn_ptr env fn_ptr
            end
          | _ -> super#visit_fn_ptr env fn_ptr
      end
    in
    visitor#visit_crate None crate

(** Expand the three-way comparison [dst := a cmp b] (MIR's [BinOp::Cmp], used
    by [Ord::cmp] on the primitive types) into the comparisons it is defined by:

    {[
      lt := a < b;
      if lt { dst := Ordering::Less }
      else { eq := a == b; if eq { dst := Ordering::Equal } else { dst := Ordering::Greater } }
    ]}

    [Ordering] is the type of [dst], whatever crate defines it: the variants are
    found by name in its declaration, so the expansion is the same whether
    [core] is translated or mapped to the builtin library. The operands are
    integers, chars or booleans, so reading them twice is a copy. *)
let expand_three_way_compare (crate : crate) (f : fun_decl) : fun_decl =
  match f.body with
  | StructuredBody body ->
      let new_locals = ref [] in
      let _, gen =
        LocalId.mk_stateful_generator_starting_at_id
          (LocalId.of_int (List.length body.locals.locals))
      in
      let bool_ty = TScalar TBool in
      let fresh_bool name : place =
        let local =
          {
            index = gen ();
            local_ty = bool_ty;
            name = Some name;
            span = f.item_meta.span;
            is_mutable = true;
            borrowck_constraints = [];
            drop_flag_for = None;
          }
        in
        new_locals := local :: !new_locals;
        { kind = PlaceLocal local.index; ty = bool_ty }
      in
      (* The variants [Less], [Equal], [Greater] of the destination type *)
      let ordering_variants (ty : ty) =
        match ty with
        | TAdt ({ id; builtin = None; _ } as tref) -> (
            match TypeDeclId.Map.find_opt id crate.type_decls with
            | Some { kind = Enum variants; _ } -> (
                let find name =
                  List.find_opt
                    (fun (v : variant) -> v.variant_name = name)
                    variants
                in
                match (find "Less", find "Equal", find "Greater") with
                | Some lt, Some eq, Some gt -> Some (tref, lt.id, eq.id, gt.id)
                | _ -> None)
            | _ -> None)
        | _ -> None
      in
      let reread (op : operand) : operand =
        match op with
        | Move p | Copy (p, _) -> Read p
        | Read _ | Constant _ -> op
      in
      let mk_st span kind : statement =
        { span; statement_id = StatementId.zero; kind; comments_before = [] }
      in
      let mk_block span statements : block =
        { span; block_id = BlockId.zero; statements }
      in
      let mk_if span (cond : place) (then_ : statement list)
          (else_ : statement list) : statement =
        let data : switch_data =
          {
            scrutinee = SwitchValue (Move cond);
            branches =
              [ ({ kind = CBool false; ty = bool_ty }, BranchId.of_int 1) ];
            fallback = Some (BranchId.of_int 0);
          }
        in
        mk_st span (Switch (data, [ mk_block span then_; mk_block span else_ ]))
      in
      let expand (st : statement) : statement list =
        match st.kind with
        | Assign (dst, BinaryOp (Cmp, a, b)) -> (
            match ordering_variants dst.ty with
            | None -> [ st ]
            | Some (tref, less, equal, greater) ->
                let span = st.span in
                let set v =
                  mk_st span
                    (Assign
                       (dst, Aggregate (AggregatedAdt (tref, Some v, None), [])))
                in
                let lt = fresh_bool "lt" and eq = fresh_bool "eq" in
                [
                  mk_st span (Assign (lt, BinaryOp (Lt, reread a, reread b)));
                  mk_if span lt
                    [ set less ]
                    [
                      mk_st span
                        (Assign (eq, BinaryOp (Eq, reread a, reread b)));
                      mk_if span eq [ set equal ] [ set greater ];
                    ];
                ])
        | _ -> [ st ]
      in
      let body_body = map_statement expand body.body in
      if !new_locals = [] then f
      else
        let locals =
          {
            body.locals with
            locals = body.locals.locals @ List.rev !new_locals;
          }
        in
        { f with body = StructuredBody { body with body = body_body; locals } }
  | _ -> f

(** {1 Exit lines}

    The {i exit line} of a point of a function body is the code which runs from
    this point until the function returns or panics, when this code is a
    sequence of statements which contains no loop and no jump: it ends with the
    [return] (or the panic), and the jumps out of blocks which lead to it
    ([break]s, the ends of the branches of a [switch]) are left out. We can copy
    an exit line to another point of the body, in particular into a loop,
    without changing its meaning. *)

(** The context of a block. *)
type block_context = {
  at_end : statement list option;  (** The exit line of the end of the block *)
  at_breaks : statement list option list;
      (** The exit line of [break i], for each loop [i] around the block (from
          the innermost one) *)
  returning : bool;
      (** Whether the returned value [_0] was written before the block. Rust
          writes [_0] on the way to a [return] only, and Charon reconstructs a
          [return v] from a loop as [_0 := v] followed by jumps to a [return]
          after the loop: the jumps of a block after which [_0] was written are
          returns. *)
}

(** The context of the body of a function. *)
let body_context : block_context =
  { at_end = None; at_breaks = []; returning = false }

(** Whether a statement contains a loop, a jump or a [return]: an exit line
    containing it would change meaning when moved. *)
let has_jumps (st : statement) : bool =
  let visitor =
    object
      inherit [_] iter_statement as super

      method! visit_statement env st =
        match st.kind with
        | Loop _ | Break _ | Continue _ | Return -> raise Found
        | _ -> super#visit_statement env st
    end
  in
  try
    visitor#visit_statement () st;
    false
  with Found -> true

(** Whether a statement writes the returned value [_0]. *)
let writes_return_value (st : statement) : bool =
  let is_return_value (p : place) = p.kind = PlaceLocal LocalId.zero in
  match st.kind with
  | Assign (p, _) | Call (_, p, _) -> is_return_value p
  | _ -> false

(** The exit line of the statements [stl] in a block of context [k]. *)
let rec exit_line (k : block_context) (stl : statement list) :
    statement list option =
  match stl with
  | [] -> k.at_end
  | st :: stl -> (
      match st.kind with
      | Return | Panic _ | UnwindTerminate _ | UndefinedBehavior -> Some [ st ]
      | Break i -> Option.join (List.nth_opt k.at_breaks i)
      | Continue _ | Loop _ -> None
      | _ ->
          if has_jumps st then None
          else Option.map (fun line -> st :: line) (exit_line k stl))

(** A visitor which rewrites the statements of the blocks in their context.

    The blocks are rewritten from their last statement: [rewrite k st after]
    rewrites the statement [st] in the context [k] (whose [returning] is that of
    the point before [st]), where [after] are the statements which follow [st]
    in the block, already rewritten, and the blocks inside [st] were already
    rewritten. *)
class virtual map_in_context =
  object (self)
    inherit [_] map_statement_base as super

    method virtual rewrite
        : block_context -> statement -> statement list -> statement list

    method! visit_block (k : block_context) (b : block) : block =
      let rec update (returning : bool) (stl : statement list) : statement list
          =
        match stl with
        | [] -> []
        | st :: after ->
            let after = update (returning || writes_return_value st) after in
            let k = { k with returning } in
            let inner_k =
              match st.kind with
              | Loop _ ->
                  (* The end of a loop body continues the loop *)
                  {
                    k with
                    at_end = None;
                    at_breaks = exit_line k after :: k.at_breaks;
                  }
              | Switch _ -> { k with at_end = exit_line k after }
              (* The blocks of the other statements are unwinding paths *)
              | _ -> { k with at_end = None }
            in
            self#rewrite k (super#visit_statement inner_k st) after
      in
      { b with statements = update k.returning b.statements }
  end

(** The first statement of a loop body at its own level (not in its inner loops)
    which satisfies [p]. *)
let find_at_loop_level (p : statement -> bool) (b : block) : statement option =
  let exception Found_statement of statement in
  let visitor =
    object
      inherit [_] iter_statement as super
      method! visit_Loop _ _ = ()

      method! visit_statement env st =
        if p st then raise (Found_statement st)
        else super#visit_statement env st
    end
  in
  try
    visitor#visit_block () b;
    None
  with Found_statement st -> Some st

let exists_at_loop_level (p : statement -> bool) (b : block) : bool =
  Option.is_some (find_at_loop_level p b)

(** Map the statements of a loop body at its own level (not in its inner loops).
*)
let map_loop_level (g : statement -> statement list) (b : block) : block =
  let visitor =
    object (self)
      inherit [_] map_statement_base
      method! visit_Loop _ loop = Loop loop

      method! visit_block env b =
        {
          b with
          statements =
            List.concat_map
              (fun st -> g (self#visit_statement env st))
              b.statements;
        }
    end
  in
  visitor#visit_block () b

(** Whether a loop body contains jumps out of an outer loop (which
    {!eliminate_outer_jumps} replaces by breaks and a dispatch after the loop).
*)
let has_outer_jumps (body : block) : bool =
  let visitor =
    object
      inherit [_] iter_statement as super

      (* [depth]: the number of loops between the loop body and the statement *)
      method! visit_Loop depth b = super#visit_Loop (depth + 1) b
      method! visit_Break depth i = if i > depth then raise Found
      method! visit_Continue depth i = if i > depth then raise Found
    end
  in
  try
    visitor#visit_block 0 body;
    false
  with Found -> true

(** Make the jumps which Charon reconstructs from the [return]s in loops
    [return]s again, where the jump would make the returned value undefined.

    Charon reconstructs a [return v] from a loop as [_0 := v] followed by a jump
    to a [return] after the loop. The returned value [_0] is then carried out of
    the loops, which the interpreter supports when the exits of a loop all write
    [_0], or none does: the join at the exit of the loop makes [_0] undefined
    otherwise. We replace the following jumps after which [_0] was written by
    their exit line, which ends with the [return] (and which {!update_loops}
    moves out of the loops):
    - the jumps out of an outer loop ([break i] with [i >= 1]):
      {!eliminate_outer_jumps} makes them exits of the inner loop, which join
      the other exits of the inner loop;
    - the breaks of a loop which has jumps out of an outer loop: they join the
      exits of these jumps. *)
let restore_returns (_ : crate) (f : fun_decl) : fun_decl =
  match f.body with
  | StructuredBody body ->
      (* Replace the breaks of a loop body after which [_0] was written by
         [line] ([returning]: whether [_0] was written before the loop) *)
      let replace_breaks (returning : bool) (line : statement list)
          (body : block) : block =
        let visitor =
          object (self)
            inherit [_] map_statement_base
            method! visit_Loop _ loop = Loop loop

            method! visit_block returning b =
              let rec update returning (stl : statement list) =
                match stl with
                | [] -> []
                | st :: stl ->
                    let st' =
                      match st.kind with
                      | Break 0 when returning -> line
                      | _ -> [ self#visit_statement returning st ]
                    in
                    st' @ update (returning || writes_return_value st) stl
              in
              { b with statements = update returning b.statements }
          end
        in
        visitor#visit_block returning body
      in
      let visitor =
        object
          inherit map_in_context

          method rewrite k st after =
            match st.kind with
            | Break i when i >= 1 && k.returning -> (
                match exit_line k [ st ] with
                (* The statements after the jump are dead *)
                | Some line -> line
                | None -> st :: after)
            | Loop body when has_outer_jumps body -> (
                match exit_line k after with
                | Some line ->
                    let body = replace_breaks k.returning line body in
                    { st with kind = Loop body } :: after
                | None -> st :: after)
            | _ -> st :: after
        end
      in
      let body_body = visitor#visit_block body_context body.body in
      { f with body = StructuredBody { body with body = body_body } }
  | _ -> f

(** Eliminate the jumps that leave more than the innermost loop.

    The rest of the translation (in particular {!update_loops} and the loop
    fixed points of the interpreter) supports [break 0] and [continue 0]. This
    pass rewrites [break i] and [continue i] with [i >= 1] (Rust's
    [break 'outer] and [continue 'outer]).

    The jumps which Charon reconstructs from a [return] were replaced by this
    [return] before ({!restore_returns}): the returned value would be carried
    out of the inner loop, and the join at the loop exit would make it undefined
    on the paths that do not return.

    For each loop that contains such jumps (outside of its own inner loops), we
    introduce a fresh local [exit : u32], initialized to [0] before the loop.
    Each distinct jump gets a code [c >= 1]; the jump becomes
    [exit := c; break 0] and, right after the loop, a switch on [exit] performs
    the jump from one level up:
    {[
      loop {                        loop {
        ...                           ...
        loop {                        exit := 0;
          ... break 1 ...     ~~>     loop {
          ... continue 1 ...            ... exit := 1; break 0 ...
        }                               ... exit := 2; break 0 ...
        ...                           }
      }                               switch move exit {
                                        1 => break 0, 2 => continue 0, _ => nop }
                                      ...
                                    }
    ]}
    When the loop has no breaks of its own (its other exits are returns), no
    path goes on after the loop: the last jump is the fallback of the switch (or
    replaces it, if it is the only one). The switch would otherwise have a path
    after the loop which no execution takes, but on which the values that the
    code after the loop reads (the returned value, for instance) are undefined.

    The loops are processed from the innermost one: a [break i] becomes a
    [break (i - 1)] after its loop, which is in turn eliminated if [i - 1 >= 1].
    The functions without such jumps are not modified. *)
let eliminate_outer_jumps (_ : crate) (f : fun_decl) : fun_decl =
  match f.body with
  | StructuredBody body ->
      let new_locals = ref [] in
      let _, gen =
        LocalId.mk_stateful_generator_starting_at_id
          (LocalId.of_int (List.length body.locals.locals))
      in
      let exit_ty = TScalar (TInteger (Unsigned U32)) in
      let fresh_exit_local () : place =
        let local =
          {
            index = gen ();
            local_ty = exit_ty;
            name = Some "exit";
            span = f.item_meta.span;
            is_mutable = true;
            borrowck_constraints = [];
            drop_flag_for = None;
          }
        in
        new_locals := local :: !new_locals;
        { kind = PlaceLocal local.index; ty = exit_ty }
      in
      let code_const (c : int) : constant_expr =
        { kind = CInteger (UnsignedInteger (U32, Z.of_int c)); ty = exit_ty }
      in
      let mk_st span kind : statement =
        { span; statement_id = StatementId.zero; kind; comments_before = [] }
      in
      let mk_block span statements : block =
        { span; block_id = BlockId.zero; statements }
      in
      (* The jumps out of a loop that the rest of the translation does not
         support. *)
      let escapes (k : statement_kind) : bool =
        match k with
        | Break i | Continue i -> i >= 1
        | _ -> false
      in
      (* Replace the escaping jumps of a loop body by [exit := c; break 0],
         without entering its inner loops (they were processed before: their
         escaping jumps are now dispatches which belong to this body).

         A jump moves together with the [StorageDead]s right before it: they
         end the scopes the jump leaves (for a [return], every local), and
         must run on the jump's path only. Left inside the loop, they would
         make those locals dead at the loop exit, where the path of the jump
         joins the other paths out of the loop.

         Returns the new body and the moved epilogues ([StorageDead]s, then
         the jump) with their codes, in order. *)
      let rewrite_body (exit : place) (body : block) :
          block * (int * statement list) list =
        let jumps = ref [] in
        let same (e0 : statement list) (e1 : statement list) =
          List.length e0 = List.length e1
          && List.for_all2 (fun (s0 : statement) s1 -> s0.kind = s1.kind) e0 e1
        in
        let code_of (epilogue : statement list) : int =
          match List.find_opt (fun (_, e) -> same e epilogue) !jumps with
          | Some (c, _) -> c
          | None ->
              let c = List.length !jumps + 1 in
              jumps := (c, epilogue) :: !jumps;
              c
        in
        let is_storage_dead (st : statement) =
          match st.kind with
          | StorageDead _ -> true
          | _ -> false
        in
        let visitor =
          object (self)
            inherit [_] map_statement_base
            method! visit_Loop _ loop = Loop loop

            method! visit_block env b =
              (* [rev_out]: the statements produced so far, in reverse order *)
              let update (rev_out : statement list) (st : statement) =
                let st = self#visit_statement env st in
                if escapes st.kind then
                  let rec split dead = function
                    | s :: rest when is_storage_dead s -> split (s :: dead) rest
                    | rest -> (dead, rest)
                  in
                  let dead, rev_out = split [] rev_out in
                  let c = code_of (dead @ [ st ]) in
                  { st with kind = Break 0 }
                  :: mk_st st.span
                       (Assign (exit, Use (Constant (code_const c), NoRetag)))
                  :: rev_out
                else st :: rev_out
              in
              {
                b with
                statements = List.rev (List.fold_left update [] b.statements);
              }
          end
        in
        let body = visitor#visit_block () body in
        (body, List.rev !jumps)
      in
      (* The jump which a dispatch performs, one level up. *)
      let lift_jump (st : statement) : statement =
        match st.kind with
        | Break i -> { st with kind = Break (i - 1) }
        | Continue i -> { st with kind = Continue (i - 1) }
        | _ -> st
      in
      let lift_epilogue (epilogue : statement list) : statement list =
        List.map lift_jump epilogue
      in
      (* A loop statement whose inner loops were processed. *)
      let process_loop (st : statement) (body : block) : statement list =
        if not (exists_at_loop_level (fun st -> escapes st.kind) body) then
          [ { st with kind = Loop body } ]
        else
          (* Whether the loop exits by its own breaks, besides the escaping
             jumps (and the returns) *)
          let has_breaks =
            exists_at_loop_level (fun st -> st.kind = Break 0) body
          in
          let exit = fresh_exit_local () in
          let body, jumps = rewrite_body exit body in
          let span = st.span in
          let init =
            mk_st span (Assign (exit, Use (Constant (code_const 0), NoRetag)))
          in
          let jump_block (epilogue : statement list) : block =
            mk_block span (lift_epilogue epilogue)
          in
          let switch (cases : (int * statement list) list) (fallback : block) :
              statement list =
            let dispatch : switch_data =
              {
                scrutinee = SwitchValue (Move exit);
                branches =
                  List.mapi
                    (fun i (c, _) -> (code_const c, BranchId.of_int i))
                    cases;
                fallback = Some (BranchId.of_int (List.length cases));
              }
            in
            let branches = List.map (fun (_, e) -> jump_block e) cases in
            [ mk_st span (Switch (dispatch, branches @ [ fallback ])) ]
          in
          (* The paths which leave the loop by its own breaks go on after the
             loop. Without such breaks, the last jump is the fallback of the
             dispatch: no path goes on after the loop. *)
          let dispatch =
            if has_breaks then switch jumps (mk_block span [ mk_st span Nop ])
            else
              match List.rev jumps with
              | [] -> [%internal_error] span
              | [ (_, e) ] -> lift_epilogue e
              | (_, e) :: rev_jumps ->
                  switch (List.rev rev_jumps) (jump_block e)
          in
          [ init; { st with kind = Loop body } ] @ dispatch
      in
      let visitor =
        object (self)
          inherit [_] map_statement_base as super

          (* The inner loops are processed first *)
          method! visit_block env b =
            let update (st : statement) : statement list =
              match st.kind with
              | Loop body -> process_loop st (self#visit_block env body)
              | _ -> [ super#visit_statement env st ]
            in
            { b with statements = List.concat_map update b.statements }
        end
      in
      let body_body = visitor#visit_block () body.body in
      if !new_locals = [] then f
      else
        let locals =
          {
            body.locals with
            locals = body.locals.locals @ List.rev !new_locals;
          }
        in
        { f with body = StructuredBody { body with body = body_body; locals } }
  | _ -> f

(** Fuse the switches on the discriminant of a place with the earlier switches
    on the same discriminant.

    The drop elaboration of rustc tests the variant of an enum again when a
    method takes it by value and moves a field out in some cases only:
    {[
      match self { Ok => { x = move (self as Ok).0; ... }, Err => { ... } }
      if drop_flag { drop default }              // other drops, maybe
      match self { Ok => { return }, _ => {} }   // the drop flag of [self]
      drop self
    ]}
    (in [Result::ok], [Result::unwrap_or], [Option::zip], ...). The interpreter
    joins the paths after the first switch: [self] is [Ok ⊥] on one and [Err e]
    on the other, which join to [⊥], and the second switch reads that
    discriminant. We rewrite the body with two rules.

    - Distribution: sequential composition distributes over the branches,
      [switch e {A; B}; M; S] is [switch e {A; M; S, B; M; S}]. We distribute a
      switch [S] on the discriminant of [p] over an earlier switch which tests
      that discriminant (itself, or in a branch, at any depth of switches), when
      the statements in between do not write [p].
    - Collapse: in the branch of a switch on the discriminant of [p], a switch
      on the same discriminant takes the branch of the variants of the outer
      branch, as long as nothing writes [p] (nor a place it is part of: moving a
      field out of an enum does not change its discriminant). A branch which
      stands for several variants (several values, or the fallback) must select
      a single branch, else the inner switch is kept.

    The duplicated statements get fresh identifiers in a later pass. A branch
    may end with a jump: what we append is then unreachable, as [S] was on that
    path. Aeneas ignores the unwinding paths of the drops and calls, and so do
    we. *)
let fuse_discriminant_switches (_ : crate) (f : fun_decl) : fun_decl =
  let exception Found in
  let rec is_part_of (q : place) (p : place) : bool =
    q = p
    ||
    match p.kind with
    | PlaceProjection (p', _) -> is_part_of q p'
    | _ -> false
  in
  (* Does the statement write [p], a place [p] is part of, or borrow one
     mutably? *)
  let writes (p : place) (st : statement) : bool =
    let check q = if is_part_of q p then raise Found in
    let visitor =
      object (self)
        inherit [_] iter_statement as super

        method! visit_statement env st =
          match st.kind with
          | Assign (q, rv) ->
              check q;
              self#visit_rvalue env rv
          | SetDiscriminant (q, _) | DropEmptyBox (q, _) -> check q
          | Drop (q, _, _, _) -> check q
          | Call (call, q, _) ->
              check q;
              self#visit_call env call
          | _ -> super#visit_statement env st

        method! visit_Move _ q = check q

        method! visit_RvRef env q kind op =
          (match kind with
          | BShared | BShallow -> ()
          | _ -> check q);
          super#visit_RvRef env q kind op

        method! visit_RawPtr _ q _ _ = check q
      end
    in
    try
      visitor#visit_statement () st;
      false
    with Found -> true
  in
  (* The branch of [d] for the discriminant value [c] *)
  let target (d : switch_data) (c : constant_expr) : BranchId.id option =
    match List.assoc_opt c d.branches with
    | Some b -> Some b
    | None -> d.fallback
  in
  (* The branch of [d2] selected by the branch [i] of [d1] ([None]: no single
     one; [Some None]: the branch [i] can not be taken). *)
  let selection (d1 : switch_data) (d2 : switch_data) (i : BranchId.id) :
      BranchId.id option option =
    let single (l : BranchId.id option list) =
      match List.sort_uniq compare l with
      | [] -> Some None
      | [ t ] -> Some t
      | _ -> None
    in
    let values =
      List.filter_map (fun (c, b) -> if b = i then Some c else None) d1.branches
    in
    let from_values = List.map (target d2) values in
    if d1.fallback <> Some i then single from_values
    else
      (* The other variants: those listed by [d2] only, and [d2]'s fallback *)
      let others =
        List.filter_map
          (fun (c, b) ->
            if List.mem_assoc c d1.branches then None else Some (Some b))
          d2.branches
      in
      single (from_values @ others @ [ d2.fallback ])
  in
  let switch_on (s : statement) : (place * switch_data * block list) option =
    match s.kind with
    | Switch (({ scrutinee = SwitchDiscriminant p; _ } as d), blocks) ->
        Some (p, d, blocks)
    | _ -> None
  in
  (* Does [s] test the discriminant of [p] (itself, or in a branch)? *)
  let rec tests (p : place) (s : statement) : bool =
    match s.kind with
    | Switch (d, blocks) ->
        d.scrutinee = SwitchDiscriminant p
        || List.exists
             (fun (b : block) -> List.exists (tests p) b.statements)
             blocks
    | _ -> false
  in
  (* Collapse the switches on [p] in the branch [i] of the switch [d] on [p] *)
  let collapse_branch (p : place) (d : switch_data) (i : int) (b : block) :
      block =
    let rec go (sts : statement list) : statement list =
      match sts with
      | [] -> []
      | s :: rest -> (
          match switch_on s with
          | Some (p', d', blocks') when p' = p -> (
              match selection d d' (BranchId.of_int i) with
              | Some (Some j) ->
                  go ((List.nth blocks' (BranchId.to_int j)).statements @ rest)
              | _ -> sts)
          | _ -> if writes p s then sts else s :: go rest)
    in
    { b with statements = go b.statements }
  in
  let collapse (s : statement) : statement =
    match switch_on s with
    | Some (p, d, blocks) ->
        let blocks = List.mapi (collapse_branch p d) blocks in
        { s with kind = Switch (d, blocks) }
    | None -> s
  in
  (* The statements [mid] up to a switch [s2] on the discriminant of a place
     [s1] tests, which they do not write *)
  let next_switch (s1 : statement) (sts : statement list) :
      (statement list * statement * statement list) option =
    let rec go acc sts =
      match sts with
      | [] -> None
      | s :: rest -> (
          match switch_on s with
          | Some (p, _, _) when tests p s1 && not (List.exists (writes p) acc)
            -> Some (List.rev acc, s, rest)
          | _ -> go (s :: acc) rest)
    in
    go [] sts
  in
  let rec fuse_list (sts : statement list) : statement list =
    match sts with
    | ({ kind = Switch (d, blocks); _ } as s1) :: rest -> (
        match next_switch s1 rest with
        | Some (mid, s2, rest') ->
            let blocks =
              List.map
                (fun (b : block) ->
                  { b with statements = b.statements @ mid @ [ s2 ] })
                blocks
            in
            let s1 = collapse { s1 with kind = Switch (d, blocks) } in
            let s1 =
              match s1.kind with
              | Switch (d, blocks) ->
                  let blocks =
                    List.map
                      (fun (b : block) ->
                        { b with statements = fuse_list b.statements })
                      blocks
                  in
                  { s1 with kind = Switch (d, blocks) }
              | _ -> s1
            in
            fuse_list (s1 :: rest')
        | None -> s1 :: fuse_list rest)
    | s :: rest -> s :: fuse_list rest
    | [] -> []
  in
  let visitor =
    object
      inherit [_] map_statement as super

      method! visit_block env b =
        let b = super#visit_block env b in
        { b with statements = fuse_list b.statements }
    end
  in
  match f.body with
  | StructuredBody body ->
      let body_body = visitor#visit_block () body.body in
      { f with body = StructuredBody { body with body = body_body } }
  | _ -> f

(** The declaration of [core::option::Option], for the passes which introduce
    locals of type [Option<T>] ({!update_loops}). *)
type option_decl = {
  get : Meta.span -> type_decl;
      (** The declaration (the span is that of the function which needs it) *)
  add_to_crate : crate -> crate;
      (** If [get] was called, add the declaration to the declarations to
          translate: Charon keeps the declaration of [Option] in the crate even
          when the crate doesn't use it, but doesn't list it among the
          declarations to translate then. *)
}

let mk_option_decl (crate : crate) : option_decl =
  let is_option (d : type_decl) =
    d.item_meta.lang_item = Some RustcLangItemOption
  in
  let decl = List.find_opt is_option (TypeDeclId.Map.values crate.type_decls) in
  let used = ref false in
  let get span =
    let d =
      [%unwrap_with_span] span decl
        "The crate doesn't contain the declaration of [core::option::Option], \
         which is needed to move the returns out of the loops"
    in
    used := true;
    d
  in
  let add_to_crate (crate : crate) =
    match decl with
    | Some d when !used ->
        let declarations = [%silent_unwrap_opt_span] None crate.declarations in
        let is_declared =
          List.exists
            (fun (g : declaration_group) ->
              match g with
              | TypeGroup g ->
                  List.mem d.def_id
                    (Charon.GAstUtils.g_declaration_group_to_list g)
              | _ -> false)
            declarations
        in
        if is_declared then crate
        else
          {
            crate with
            declarations =
              Some (TypeGroup (NonRecGroup d.def_id) :: declarations);
          }
    | _ -> crate
  in
  { get; add_to_crate }

(** Rewrite the loops so that no [return] is left inside a loop: the interpreter
    supports the exits [break 0] and [continue 0] only (the jumps to the
    enclosing loops were eliminated by {!eliminate_outer_jumps}).

    The loops are rewritten from the innermost one, and the statements of a
    block from the last one: when we rewrite a loop, the returns of its inner
    loops were moved to its own level, and the code which follows it is in its
    final form. A loop with returns (at its own level) is rewritten with the
    first transformation below which applies; it is then followed by a [return]
    at the level of the enclosing loop, which is rewritten in turn.

    # Transformation 1: the loop has no breaks. All the exits of the loop
    return: we replace the returns by breaks, and return after the loop.
    {[
      loop {                          loop {
        if e {                          if e {
          return;           ~~>           break;
        } else {                        } else {
          continue;                       continue;
        }                               }
      }                               };
                                      return;
    ]}

    # Transformations 2 and 3: the exit of the loop has an exit line, which ends
    with a [return] (2) or a panic (3). We copy the exit line into the breaks,
    so that all the exits of the loop return (or panic):
    {[
      loop {                          loop {
        if e0 {                         if e0 {
          st0;                            st0;
          return;                         break;
        } else if e1 {        ~~>       } else if e1 {
          st1;                            st1;
          break;                          st2;
        } else {                          break;      // [panic] for (3)
          continue;                     } else {
        }                                 continue;
      }                                 }
      st2;                            }
      return;  // [panic] for (3)     return;
    ]}
    The exit line may leave the block of the loop: [st2] may end with a [break]
    of an enclosing loop, after which the exit line goes on. This is the case of
    the [return]s from nested loops in the code which Charon reconstructs:
    [_0 := v; break] to a [return] after the outermost loop.

    # Transformation 4: otherwise. The exit of the loop leads to a loop, or to a
    [continue] of an enclosing loop. The returns of the loop and the paths which
    exit it normally join at the exit of the loop: the returned value, which
    [_0] holds on the first ones only, would be undefined after the join. We
    carry it out of the loop in a fresh local [ret : Option<T>] (with [T] the
    return type), which is [None] on the other paths:
    {[
      loop {                          ret := None;
        ...                           loop {
          _0 := v;                      ...
          return;           ~~>           _0 := v;
        ...                               ret := Some(move _0);
      }                                   break;
      st;                               ...
                                      }
                                      match ret {
                                        Some => { _0 := move (ret as Some).0;
                                                  return; }
                                        _ => {}
                                      }
                                      st;
    ]}
    The [StorageDead]s and [Drop]s right before the returns (which end the
    scopes the return leaves) which are common to all the returns move with the
    return after the loop: left inside the loop, they would end the locals of
    the enclosing scopes on the paths which return only, and those locals would
    be undefined after the join. *)
let update_loops (option_decl : option_decl) (crate : crate) (f : fun_decl) :
    fun_decl =
  match f.body with
  | StructuredBody body ->
      let f0 = f in
      let span = f.item_meta.span in
      let mk_st span kind : statement =
        { span; statement_id = StatementId.zero; kind; comments_before = [] }
      in
      let mk_block span statements : block =
        { span; block_id = BlockId.zero; statements }
      in
      (* The fresh locals [ret] of Transformation 4 *)
      let new_locals = ref [] in
      let _, gen_local =
        LocalId.mk_stateful_generator_starting_at_id
          (LocalId.of_int (List.length body.locals.locals))
      in
      let ret_ty =
        ([%unwrap_with_span] span
           (List.find_opt
              (fun (l : local) -> l.index = LocalId.zero)
              body.locals.locals)
           "The function has no return local")
          .local_ty
      in
      let ret_place : place = { kind = PlaceLocal LocalId.zero; ty = ret_ty } in

      let block_has_no_breaks (b : block) : bool =
        let visitor =
          object
            inherit [_] iter_statement
            method! visit_Break _ _ = raise Found
          end
        in
        try
          visitor#visit_block () b;
          true
        with Found -> false
      in

      let return_to_break (st : statement) : statement =
        match st.kind with
        | Return -> { st with kind = Break 0 }
        | _ -> st
      in

      (* Transformation 1 *)
      let transformation_1 (st : statement) (body : block) : statement list =
        let body = map_loop_level (fun st -> [ return_to_break st ]) body in
        [ { st with kind = Loop body }; mk_st st.span Return ]
      in

      (* Transformations 2 and 3, with the exit line [line] of the loop *)
      let transformation_2_3 (st : statement) (body : block)
          (return_st : statement) (line : statement list) : statement list =
        let line = List.map return_to_break line in
        let body =
          map_loop_level
            (fun st ->
              match st.kind with
              | Return -> [ return_to_break st ]
              | Break i ->
                  [%sanity_check] span (i = 0);
                  line
              | _ -> [ st ])
            body
        in
        [ { st with kind = Loop body }; return_st ]
      in

      (* Transformation 4 *)
      let transformation_4 (st : statement) (body : block)
          (return_st : statement) (after : statement list) : statement list =
        let span = st.span in
        let option = option_decl.get f.item_meta.span in
        let none, some =
          match option.kind with
          | Enum [ none; some ] -> (none, some)
          | _ -> [%internal_error] span
        in
        let tref : type_decl_ref =
          {
            id = option.def_id;
            generics = { empty_generic_args with types = [ ret_ty ] };
            builtin = None;
          }
        in
        let ret : place =
          let local : local =
            {
              index = gen_local ();
              local_ty = TAdt tref;
              name = Some "ret";
              span;
              is_mutable = true;
              borrowck_constraints = [];
              drop_flag_for = None;
            }
          in
          new_locals := local :: !new_locals;
          { kind = PlaceLocal local.index; ty = local.local_ty }
        in
        let mk_option (v : variant) (ops : operand list) : rvalue =
          Aggregate (AggregatedAdt (tref, Some v.id, None), ops)
        in
        (* The scope ends right before a return *)
        let is_epilogue (st : statement) =
          match st.kind with
          | StorageDead _ | Drop _ -> true
          | _ -> false
        in
        (* The longest suffix of the scope ends which is common to the returns *)
        let common_epilogue =
          let epilogues = ref [] in
          let visitor =
            object
              inherit [_] iter_statement as super
              method! visit_Loop _ _ = ()

              method! visit_block env b =
                let rec scan (rev_epilogue : statement list)
                    (stl : statement list) =
                  match stl with
                  | [] -> ()
                  | st :: stl -> (
                      match st.kind with
                      | Return ->
                          epilogues := List.rev rev_epilogue :: !epilogues;
                          scan [] stl
                      | _ when is_epilogue st -> scan (st :: rev_epilogue) stl
                      | _ -> scan [] stl)
                in
                scan [] b.statements;
                super#visit_block env b
            end
          in
          visitor#visit_block () body;
          (* The same end of scope (the unwinding blocks of drops differ) *)
          let same (s0 : statement) (s1 : statement) =
            match (s0.kind, s1.kind) with
            | StorageDead l0, StorageDead l1 -> l0 = l1
            | Drop (p0, f0, k0, _), Drop (p1, f1, k1, _) ->
                p0 = p1 && f0 = f1 && k0 = k1
            | _ -> false
          in
          let common_suffix (l0 : statement list) (l1 : statement list) =
            let rec go acc l0 l1 =
              match (l0, l1) with
              | s0 :: l0, s1 :: l1 when same s0 s1 -> go (s0 :: acc) l0 l1
              | _ -> acc
            in
            go [] (List.rev l0) (List.rev l1)
          in
          match !epilogues with
          | [] -> [%internal_error] span
          | e :: el -> List.fold_left common_suffix e el
        in
        let n_common = List.length common_epilogue in
        (* Replace the returns of the loop (and the common end of their
           epilogue) by [ret := Some(move _0); break 0] *)
        let body =
          let visitor =
            object (self)
              inherit [_] map_statement_base
              method! visit_Loop _ loop = Loop loop

              method! visit_block env b =
                let rewrite (rev_out : statement list) (st : statement) =
                  let st = self#visit_statement env st in
                  match st.kind with
                  | Return ->
                      let rev_out = Collections.List.drop n_common rev_out in
                      { st with kind = Break 0 }
                      :: mk_st st.span
                           (Assign (ret, mk_option some [ Move ret_place ]))
                      :: rev_out
                  | _ -> st :: rev_out
                in
                {
                  b with
                  statements = List.rev (List.fold_left rewrite [] b.statements);
                }
            end
          in
          visitor#visit_block () body
        in
        let discriminant (v : variant) : constant_expr =
          let ty : ty =
            match v.discriminant with
            | SignedInteger (ity, _) -> TScalar (TInteger (Signed ity))
            | UnsignedInteger (uty, _) -> TScalar (TInteger (Unsigned uty))
          in
          { kind = CDiscriminant (tref, v.id); ty }
        in
        let some_value : place =
          {
            kind = PlaceProjection (ret, Field (Some some.id, FieldId.zero));
            ty = ret_ty;
          }
        in
        let dispatch : switch_data =
          {
            scrutinee = SwitchDiscriminant ret;
            branches = [ (discriminant some, BranchId.zero) ];
            fallback = Some (BranchId.of_int 1);
          }
        in
        let on_return =
          mk_st span (Assign (ret_place, Use (Move some_value, NoRetag)))
          :: common_epilogue
          @ [ return_st ]
        in
        [
          mk_st span (Assign (ret, mk_option none []));
          { st with kind = Loop body };
          mk_st span
            (Switch
               ( dispatch,
                 [ mk_block span on_return; mk_block span [ mk_st span Nop ] ]
               ));
        ]
        @ after
      in

      (* Rewrite a loop whose body was rewritten, followed by [after], in a
         block of context [k] *)
      let update_loop (k : block_context) (st : statement) (body : block)
          (after : statement list) : statement list =
        match find_at_loop_level (fun st -> st.kind = Return) body with
        | None -> { st with kind = Loop body } :: after
        | Some return_st -> (
            if block_has_no_breaks body then transformation_1 st body @ after
            else
              match exit_line k after with
              | Some line -> transformation_2_3 st body return_st line
              | None -> transformation_4 st body return_st after)
      in
      let visitor =
        object
          inherit map_in_context

          method rewrite k st after =
            match st.kind with
            | Loop body -> update_loop k st body after
            | _ -> st :: after
        end
      in
      let body_body = visitor#visit_block body_context body.body in
      let locals =
        { body.locals with locals = body.locals.locals @ List.rev !new_locals }
      in
      let f =
        { f with body = StructuredBody { body with body = body_body; locals } }
      in
      [%ldebug
        let env = Print.crate_to_fmt_env crate in
        "Before/after [update_loops]:\n"
        ^ Print.fun_decl_to_string env "" " " f0
        ^ "\n\n"
        ^ Print.fun_decl_to_string env "" " " f];
      f
  | _ -> f

(** Inline what comes after an [if then else], a [switch] or a [match], etc.
    under certain conditions, to prevent useless joins from being performed by
    the symbolic execution.

    The main goal of this pass is to improve the quality of the generated code.
*)
let remove_useless_joins (crate : crate) (f : fun_decl) : fun_decl =
  let f0 = f in

  let rec update_block (to_inline : statement list) (block : block) :
      bool * block =
    let can_inline, statements = update_statements to_inline block.statements in
    (can_inline, { block with statements })
  and update_statements (to_inline : statement list) (ls : statement list) :
      bool * statement list =
    match ls with
    | [] -> (true, to_inline)
    | st :: ls -> (
        [%ldebug
          "ls:\n"
          ^ Print.list_to_string ~sep:"\n" (statement_to_string crate) ls];
        let can_inline, ls = update_statements to_inline ls in
        match st.kind with
        | Nop | StorageLive _ | StorageDead _ | PlaceMention _ | Borrowck _
        | Drop (_, _, _, _) -> (can_inline, st :: ls)
        | Panic _
        | UnwindTerminate _
        | UndefinedBehavior
        | Return
        | UnwindResume
        | Break _
        | Continue _ -> (true, [ st ])
        | Switch (data, branches) ->
            [%ldebug "Switch: can_inline: " ^ Print.bool_to_string can_inline];
            (* Attempt to inline inside the body *)
            let to_inline, ls = if can_inline then (ls, []) else ([], ls) in
            let update b = snd (update_block to_inline b) in
            let branches = List.map update branches in
            let ls = { st with kind = Switch (data, branches) } :: ls in
            [%ldebug
              "after updating the switch:\n"
              ^ Print.list_to_string ~sep:"\n" (statement_to_string crate) ls];
            (false, ls)
        | Loop loop ->
            (* Update the inside of the loop *)
            (false, { st with kind = Loop (snd (update_block [] loop)) } :: ls)
        | Assign (_, rv) -> (
            (* We allow inlining some assignments (otherwise the pass is too restrictive) *)
            match rv with
            | Use _ | RvRef _ | RawPtr _ | NullaryOp _ | Aggregate _ ->
                (can_inline, st :: ls)
            | BinaryOp _ | UnaryOp _ | Discriminant _ | Repeat _ ->
                (false, st :: ls))
        | SetDiscriminant _ | Assert (_, _, _) | Call (_, _, _) ->
            (false, st :: ls)
        | _ ->
            [%craise] st.span
              ("unsupported statement: " ^ show_statement_kind st.kind))
  in

  let body =
    match f.body with
    | StructuredBody body ->
        StructuredBody { body with body = snd (update_block [] body.body) }
    | other -> other
  in

  let f : fun_decl = { f with body } in
  [%ldebug
    let env = Print.crate_to_fmt_env crate in
    "Before/after [remove_useless_joins]:\n"
    ^ Print.fun_decl_to_string env "" " " f0
    ^ "\n\n"
    ^ Print.fun_decl_to_string env "" " " f];
  f

(** Remove the use of shallow borrows and the storage live/dead instructions.

    Storage live/dead instructions are not used by the symbolic/concrete
    interpreter, so we can safely remove them.

    Shallow borrows are used in early versions of MIR for the sole use of the
    borrow checker (they have no runtime semantics). They are used to prevent
    match guards from changing a discriminant that is being matched on.

    For instance, let's consider the following Rust code:
    {[
      let mut x = (true, true);
      match x {
          (false, _) => 1,
          (true, _) if { x.0 = false; false } => 0,
          (_, true) => 2,
          (true, _) => 3,
      }
    ]}

    If this code was allowed, it would reach an `unreachable_unchecked` code
    path. Rust disallows this by adding a shallow borrow of each place whose
    discriminant is read, and a fake (removed before codegen) read of that
    borrow.

    We discard these in Aeneas. This does allow more code to pass the
    borrow-checker, but the UB is still correctly caught by the
    evaluator/translation hence the translation is still sound. *)
let remove_shallow_borrows_storage_live_dead (crate : crate) (f : fun_decl) :
    fun_decl =
  let f0 = f in
  let filter_in_body (argument_locals : LocalId.Set.t) (body : block) : block =
    let filtered = ref LocalId.Set.empty in

    let filter_shallow (st : statement) : statement list =
      match st.kind with
      | Assign (p, rv) -> (
          match (p.kind, rv) with
          | PlaceLocal var_id, RvRef (_, BShallow, _) ->
              (* Filter *)
              filtered := LocalId.Set.add var_id !filtered;
              []
          | _ -> [ st ])
      | _ -> [ st ]
    in

    let filter_storage (st : statement) : statement list =
      match st.kind with
      | StorageLive _ | Borrowck _ -> []
      | StorageDead loc
        when LocalId.Set.mem loc !filtered
             || LocalId.Set.mem loc argument_locals -> []
      | _ -> [ st ]
    in

    (* Filter the variables *)
    let body = map_statement filter_shallow body in
    let body = map_statement filter_storage body in

    (* Check that the filtered variables have completely disappeared from the body *)
    let check_visitor =
      object
        inherit [_] iter_statement as super

        (* Remember the span of the statement we enter *)
        method! visit_statement _ st = super#visit_statement st.span st

        method! visit_local_id span id =
          [%cassert] span
            (not (LocalId.Set.mem id !filtered))
            "Filtered variables should have completely disappeared from the \
             body"
      end
    in
    check_visitor#visit_block body.span body;

    (* Return the updated body *)
    body
  in

  let body =
    match f.body with
    | StructuredBody body ->
        let argument_locals =
          body.locals.locals |> List.tl
          |> Collections.List.prefix body.locals.arg_count
          |> List.map (fun (var : local) -> var.index)
          |> LocalId.Set.of_list
        in
        StructuredBody
          { body with body = filter_in_body argument_locals body.body }
    | other -> other
  in
  let f = { f with body } in
  [%ldebug
    let env = Print.crate_to_fmt_env crate in
    "Before/after [remove_shallow_borrows]:\n"
    ^ Print.fun_decl_to_string env "" " " f0
    ^ "\n\n"
    ^ Print.fun_decl_to_string env "" " " f];
  f

(** Read the metadata of a raw pointer from the operand it was built with.

    For a slice pattern on a mutable borrow [s : &mut [T]], rustc reads the
    length of the slice through a raw pointer (which Aeneas doesn't support):
    {[
      _3 = &raw const ( *s) with_metadata(read s.metadata)
      _4 = copy _3.metadata
    ]}
    The metadata of a pointer is the one it was built with. When its read
    immediately follows the creation of the raw pointer, and the raw pointer is
    used nowhere else, we read the metadata from the operand and remove the raw
    pointer:
    {[
      _4 = read s.metadata
    ]}
    The metadata of a borrowed slice is then evaluated by the interpreter (it is
    the length of the slice). *)
let forward_raw_ptr_metadata (crate : crate) (f : fun_decl) : fun_decl =
  match f.body with
  | StructuredBody body ->
      let f0 = f in
      (* The number of uses of each local, outside of the storage statements *)
      let uses = ref LocalId.Map.empty in
      let count_visitor =
        object
          inherit [_] iter_statement as super

          method! visit_statement env st =
            match st.kind with
            | StorageLive _ | StorageDead _ -> ()
            | _ -> super#visit_statement env st

          method! visit_local_id _ l =
            uses :=
              LocalId.Map.update l
                (fun n -> Some (1 + Option.value n ~default:0))
                !uses
        end
      in
      count_visitor#visit_block () body.body;
      (* The raw pointer is used twice: by its assignment and by the read of
         its metadata *)
      let used_only_twice (l : local_id) : bool =
        LocalId.Map.find_opt l !uses = Some 2
      in
      (* Replace the read of [l.metadata] in an assignment with [metadata] *)
      let forward (l : local_id) (metadata : operand) (st : statement) :
          statement option =
        let found = ref false in
        let visitor =
          object
            inherit [_] map_statement as super

            method! visit_operand env op =
              match op with
              | Copy
                  ( {
                      kind =
                        PlaceProjection
                          ({ kind = PlaceLocal l'; _ }, PtrMetadata);
                      _;
                    },
                    _ )
              | Read
                  {
                    kind =
                      PlaceProjection ({ kind = PlaceLocal l'; _ }, PtrMetadata);
                    _;
                  }
              | Move
                  {
                    kind =
                      PlaceProjection ({ kind = PlaceLocal l'; _ }, PtrMetadata);
                    _;
                  }
                when l' = l ->
                  found := true;
                  metadata
              | _ -> super#visit_operand env op
          end
        in
        match st.kind with
        | Assign (p, rv) ->
            let rv = visitor#visit_rvalue () rv in
            if !found then Some { st with kind = Assign (p, rv) } else None
        | _ -> None
      in
      let rec update (stl : statement list) : statement list =
        match stl with
        | ({
             kind = Assign ({ kind = PlaceLocal l; _ }, RawPtr (_, _, metadata));
             _;
           } as st0)
          :: st1 :: stl
          when used_only_twice l -> (
            match forward l metadata st1 with
            | Some st1 -> st1 :: update stl
            | None -> st0 :: update (st1 :: stl))
        | st :: stl -> st :: update stl
        | [] -> []
      in
      let visitor =
        object
          inherit [_] map_statement_base as super

          method! visit_block env b =
            let b = super#visit_block env b in
            { b with statements = update b.statements }
        end
      in
      let f =
        {
          f with
          body =
            StructuredBody { body with body = visitor#visit_block () body.body };
        }
      in
      [%ldebug
        let env = Print.crate_to_fmt_env crate in
        "Before/after [forward_raw_ptr_metadata]:\n"
        ^ Print.fun_decl_to_string env "" " " f0
        ^ "\n\n"
        ^ Print.fun_decl_to_string env "" " " f];
      f
  | _ -> f

(** Strip unnecessary [PeTarget] suffixes from function and type names.

    Multi-target extraction appends [PeTarget] to per-target item names to
    disambiguate items that exist for multiple targets.

    For functions: if the function is not behind a target dispatch (its [src] is
    NOT [TargetDependentFun]), there is no ambiguity (the function is not used
    for several targets), so we remove the suffix.

    For types there is no notion of dispatch, meaning we can't use the item
    source. Instead, we compute a multi-set of base names (names without the
    [PeTarget] suffix) if a type has a suffix but its base name only appears
    once, it means there is no collision and the suffix is unnecessary. *)
let strip_unnecessary_target_suffixes (crate : crate) : crate =
  let module NameMap = Map.Make (struct
    type t = Types.name

    let compare = Types.compare_name
  end) in
  let add_name acc name =
    let base = strip_target_suffix name in
    let count =
      match NameMap.find_opt base acc with
      | Some n -> n
      | None -> 0
    in
    NameMap.add base (count + 1) acc
  in
  let get_name base_counts name =
    let base = strip_target_suffix name in
    if base = name then name
    else
      let count =
        match NameMap.find_opt base base_counts with
        | Some n -> n
        | None -> 0
      in
      if count <= 1 then base else name
  in
  (* --- Functions --- *)
  (* We also count how many non-dispatch functions share a base name.

     We shouldn't need to do this, but have to do it because of:
     https://github.com/AeneasVerif/charon/issues/1158

     Generally speaking it's a good way of being defensive against Charon's
     deduplication bugs.
  *)
  let fun_base_counts =
    FunDeclId.Map.fold
      (fun _ (f : fun_decl) acc ->
        match f.src with
        | TargetDependentFun _ -> acc
        | _ -> add_name acc f.item_meta.name)
      crate.fun_decls NameMap.empty
  in
  let fun_decls =
    FunDeclId.Map.map
      (fun (f : fun_decl) ->
        match f.src with
        | TargetDependentFun _ -> f
        | _ ->
            let name = get_name fun_base_counts f.item_meta.name in
            { f with item_meta = { f.item_meta with name } })
      crate.fun_decls
  in
  (* --- Types: strip PeTarget when the base name is unique --- *)
  let type_base_counts =
    TypeDeclId.Map.fold
      (fun _ (td : type_decl) acc -> add_name acc td.item_meta.name)
      crate.type_decls NameMap.empty
  in
  let type_decls =
    TypeDeclId.Map.map
      (fun (td : type_decl) ->
        let name = get_name type_base_counts td.item_meta.name in
        { td with item_meta = { td.item_meta with name } })
      crate.type_decls
  in
  { crate with fun_decls; type_decls }

(** Remove all occurrences of certain compiler-internal marker traits.

    These traits have no semantic content relevant to verification:
    - [Sized], [MetaSized], [PointeeSized]: type size plumbing
    - [Destruct]: carries drop information
    - [Pointee], [Thin]: pointer metadata plumbing
    - [Send], [Sync]: thread-safety markers
    - [Unpin]: pin-projection marker
    - [Tuple]: identifies tuples for use in the [Fn] family of traits
    - [TrivialClone]: internal marker trait used for some optimizations
    - [Allocator]: unstable API for custom allocators, present on Box/Vec/etc
      but not exposed to stable users

    When we will actually need to reason about these, we will capture their
    semantic content through separation logic predicates.

    We filter out the trait declarations, their impls, their associated items,
    and all references (trait refs, clauses, type constraints, parent clauses).
*)
let filter_marker_traits (crate : crate) : crate =
  let pats =
    List.map NameMatcher.parse_pattern
      [
        "core::marker::Sized";
        "core::marker::MetaSized";
        "core::marker::PointeeSized";
        "core::marker::Destruct";
        "core::ptr::metadata::Pointee";
        "core::ptr::metadata::Thin";
        "core::marker::Send";
        "core::marker::Sync";
        "core::marker::Unpin";
        "core::marker::Tuple";
        "core::clone::TrivialClone";
        "core::alloc::Allocator";
      ]
  in
  (* Collect the trait decl ids to filter *)
  let filtered_ids =
    TraitDeclId.Map.fold
      (fun id (decl : trait_decl) acc ->
        if
          List.exists
            (fun pat -> ExtractName.match_name crate pat decl.item_meta.name)
            pats
        then TraitDeclId.TreeSet.add id acc
        else acc)
      crate.trait_decls TraitDeclId.TreeSet.empty
  in
  if TraitDeclId.TreeSet.is_empty filtered_ids then crate
  else
    let is_filtered_id id = TraitDeclId.TreeSet.mem id filtered_ids in
    let is_filtered_ref (tr : poly_trait_ref) : bool =
      is_filtered_id tr.binder_value.trait_decl_ref.id
    in
    let is_filtered_clause (clause : trait_param) : bool =
      is_filtered_id clause.trait.binder_value.id
    in
    let check_not_filtered_type_constraint
        (c : trait_type_constraint region_binder) : unit =
      if is_filtered_id c.binder_value.trait_ref.trait_decl_ref.id then
        let span = c.binder_value.trait_ref.trait_decl_ref in
        [%craise_opt_span] None
          ("Unexpected trait type constraint referencing a filtered marker \
            trait (id: "
          ^ TraitDeclId.to_string span.id
          ^ ")")
    in
    (* Remove the trait decls and their impls from declarations and maps *)
    let filtered_impl_ids =
      TraitImplId.Map.fold
        (fun id (impl : trait_impl) acc ->
          if is_filtered_id impl.impl_trait.id then
            TraitImplId.TreeSet.add id acc
          else acc)
        crate.trait_impls TraitImplId.TreeSet.empty
    in
    let fun_source_is_filtered (src : fun_source) : bool =
      match src with
      | TraitDefaultFun (trait_ref, _) -> is_filtered_id trait_ref.id
      | TraitImplFun (impl_ref, trait_ref, _, _) ->
          TraitImplId.TreeSet.mem impl_ref.id filtered_impl_ids
          || is_filtered_id trait_ref.id
      | _ -> false
    in
    let global_source_is_filtered (src : global_source) : bool =
      match src with
      | TraitDefaultGlobal (trait_ref, _) -> is_filtered_id trait_ref.id
      | TraitImplGlobal (impl_ref, trait_ref, _, _) ->
          TraitImplId.TreeSet.mem impl_ref.id filtered_impl_ids
          || is_filtered_id trait_ref.id
      | _ -> false
    in
    let filtered_global_ids =
      GlobalDeclId.Map.fold
        (fun id (decl : global_decl) acc ->
          if global_source_is_filtered decl.src then
            GlobalDeclId.TreeSet.add id acc
          else acc)
        crate.global_decls GlobalDeclId.TreeSet.empty
    in
    let filtered_fun_ids =
      FunDeclId.Map.fold
        (fun id (decl : fun_decl) acc ->
          let initializer_is_filtered =
            match fun_decl_global_initializer decl with
            | None -> false
            | Some global ->
                GlobalDeclId.TreeSet.mem global.id filtered_global_ids
          in
          if fun_source_is_filtered decl.src || initializer_is_filtered then
            FunDeclId.TreeSet.add id acc
          else acc)
        crate.fun_decls FunDeclId.TreeSet.empty
    in
    let declarations =
      List.filter_map
        (fun (g : declaration_group) ->
          match g with
          | TraitDeclGroup (NonRecGroup id) ->
              if is_filtered_id id then None else Some g
          | TraitDeclGroup (RecGroup ids) ->
              let ids = List.filter (fun id -> not (is_filtered_id id)) ids in
              if ids <> [] then Some (TraitDeclGroup (RecGroup ids)) else None
          | TraitImplGroup (NonRecGroup id) ->
              if TraitImplId.TreeSet.mem id filtered_impl_ids then None
              else Some g
          | TraitImplGroup (RecGroup ids) ->
              let ids =
                List.filter
                  (fun id -> not (TraitImplId.TreeSet.mem id filtered_impl_ids))
                  ids
              in
              if ids <> [] then Some (TraitImplGroup (RecGroup ids)) else None
          | FunGroup (NonRecGroup id) ->
              if FunDeclId.TreeSet.mem id filtered_fun_ids then None else Some g
          | FunGroup (RecGroup ids) ->
              let ids =
                List.filter
                  (fun id -> not (FunDeclId.TreeSet.mem id filtered_fun_ids))
                  ids
              in
              if ids <> [] then Some (FunGroup (RecGroup ids)) else None
          | GlobalGroup (NonRecGroup id) ->
              if GlobalDeclId.TreeSet.mem id filtered_global_ids then None
              else Some g
          | GlobalGroup (RecGroup ids) ->
              let ids =
                List.filter
                  (fun id ->
                    not (GlobalDeclId.TreeSet.mem id filtered_global_ids))
                  ids
              in
              if ids <> [] then Some (GlobalGroup (RecGroup ids)) else None
          | MixedGroup g -> (
              let is_filtered_item (id : item_id) =
                match id with
                | IdFun id -> FunDeclId.TreeSet.mem id filtered_fun_ids
                | IdGlobal id -> GlobalDeclId.TreeSet.mem id filtered_global_ids
                | IdTraitDecl id -> is_filtered_id id
                | IdTraitImpl id -> TraitImplId.TreeSet.mem id filtered_impl_ids
                | _ -> false
              in
              match g with
              | NonRecGroup id ->
                  if is_filtered_item id then None else Some (MixedGroup g)
              | RecGroup ids ->
                  let ids =
                    List.filter (fun id -> not (is_filtered_item id)) ids
                  in
                  if ids <> [] then Some (MixedGroup (RecGroup ids)) else None)
          | _ -> Some g)
        (Option.get crate.declarations)
    in
    let trait_decls =
      TraitDeclId.Map.filter
        (fun id _ -> not (is_filtered_id id))
        crate.trait_decls
    in
    let trait_impls =
      TraitImplId.Map.filter
        (fun id _ -> not (TraitImplId.TreeSet.mem id filtered_impl_ids))
        crate.trait_impls
    in
    let global_decls =
      GlobalDeclId.Map.filter
        (fun id _ -> not (GlobalDeclId.TreeSet.mem id filtered_global_ids))
        crate.global_decls
    in
    let fun_decls =
      FunDeclId.Map.filter
        (fun id _ -> not (FunDeclId.TreeSet.mem id filtered_fun_ids))
        crate.fun_decls
    in
    let crate =
      {
        crate with
        declarations = Some declarations;
        trait_decls;
        trait_impls;
        global_decls;
        fun_decls;
      }
    in
    let visitor =
      object (self)
        inherit [_] map_crate as super

        method! visit_generic_args env (args : generic_args) =
          let args = super#visit_generic_args env args in
          {
            args with
            trait_refs =
              List.filter (fun tr -> not (is_filtered_ref tr)) args.trait_refs;
          }

        method! visit_generic_params env (params : generic_params) =
          let params = super#visit_generic_params env params in
          List.iter check_not_filtered_type_constraint
            params.trait_type_constraints;
          {
            params with
            trait_clauses =
              List.filter
                (fun c -> not (is_filtered_clause c))
                params.trait_clauses;
          }

        method! visit_trait_ref_kind env (kind : trait_ref_kind) =
          match kind with
          | BuiltinOrAuto (data, parent_refs, types, vtable) ->
              let parent_refs =
                List.filter (fun tr -> not (is_filtered_ref tr)) parent_refs
              in
              let parent_refs =
                List.map
                  (self#visit_region_binder self#visit_trait_ref env)
                  parent_refs
              in
              let types =
                AssocTypeId.Map.map
                  (fun t -> self#visit_trait_assoc_ty_impl env t)
                  types
              in
              let vtable = Option.map (self#visit_global_decl_ref env) vtable in
              BuiltinOrAuto (data, parent_refs, types, vtable)
          | _ -> super#visit_trait_ref_kind env kind

        method! visit_trait_decl env (decl : trait_decl) =
          let decl = super#visit_trait_decl env decl in
          {
            decl with
            implied_clauses =
              List.filter
                (fun c -> not (is_filtered_clause c))
                decl.implied_clauses;
          }

        method! visit_trait_impl env (impl_ : trait_impl) =
          let impl_ = super#visit_trait_impl env impl_ in
          {
            impl_ with
            implied_trait_refs =
              List.filter
                (fun tr -> not (is_filtered_ref tr))
                impl_.implied_trait_refs;
          }
      end
    in
    visitor#visit_crate () crate

(* Remove the type aliases from the type declarations and declaration groups *)
let filter_type_aliases (crate : crate) : crate =
  let type_decl_is_alias (ty : type_decl) =
    match ty.kind with
    | Alias _ -> true
    | _ -> false
  in
  (* Whether the declaration group has a single entry that is a type alias.
     Type aliases should not be in recursive groups so we also ensure this doesn't
     happen. *)
  let decl_group_is_single_alias = function
    | TypeGroup (NonRecGroup id) ->
        type_decl_is_alias (TypeDeclId.Map.find id crate.type_decls)
    | TypeGroup (RecGroup ids) ->
        List.iter
          (fun id ->
            let ty = TypeDeclId.Map.find id crate.type_decls in
            if type_decl_is_alias ty then
              [%craise] ty.item_meta.span
                "found a type alias within a recursive group; this is \
                 unexpected")
          ids;
        false
    | _ -> false
  in
  {
    crate with
    type_decls =
      TypeDeclId.Map.filter
        (fun _id ty -> not (type_decl_is_alias ty))
        crate.type_decls;
    declarations =
      Some
        (List.filter
           (fun decl -> not (decl_group_is_single_alias decl))
           (Option.get crate.declarations));
  }

(** Refresh the statement ids to make sure they are unique *)
let refresh_statement_ids (_ : crate) (f : fun_decl) : fun_decl =
  (* Map  *)
  let body =
    match f.body with
    | StructuredBody body ->
        let _, gen_id = StatementId.fresh_stateful_generator () in

        (* Visit the rvalue *)
        let visitor =
          object
            inherit [_] map_statement
            method! visit_statement_id _ _ = gen_id ()
          end
        in

        StructuredBody { body with body = visitor#visit_block () body.body }
    | other -> other
  in
  { f with body }

(** Panics are failures; their messages are not computed.

    A [panic!] (and every other way of panicking: [assert!], [unwrap],
    precondition checks, ...) ends with a call to an entry point of the panic
    runtime with a message, a [core::fmt::Arguments] which [format_args!] builds
    just before the call. Aeneas models a panic as a failure ([fail panic]) that
    does not look at the message. We make the translation follow that model, in
    two steps.

    - Entry points. A call to a function of [core::panicking] or
      [std::panicking] (or with the [begin_panic] or [panic_impl] lang item)
      which returns [!] becomes a [Panic] statement. A [Panic] keeps the
      function it calls, but not its arguments: the message is dropped. Charon
      already does this for the [panic], [panic_fmt] and [begin_panic] lang
      items and [assert_failed] (with [--reconstruct-panic-calls]); the other
      entry points ([panic_nounwind_fmt], [panic_bounds_check], the
      [panic_const] functions, ...) were plain calls, whose signatures mention
      [core::fmt]. What follows the call in its block is unreachable and is
      removed.

    - Messages. The statements before a [Panic] in its block which only compute
      values that nothing but the panic reads are removed, backwards from the
      panic: the panic reads nothing, and a statement is removed if it writes a
      local (or a field of one) that no later statement reads, and it can
      neither fail nor diverge: an assignment of a [Use], a borrow, a raw
      pointer, an aggregate, a discriminant read or a nullary operation, or a
      call to a function of [core::fmt] (the constructors of the arguments of
      [format_args!], which store references). So do the mentions
      ([PlaceMention]) and the borrow-checking statements (MIR's fake reads) of
      the locals which no later statement reads. The locals which nothing writes
      any more are never initialized: their storage statements are removed from
      the whole body, and their type becomes [()]. Any other statement stays,
      with everything it reads: the operations which may fail (arithmetic), the
      calls to other functions (they may diverge or panic first), the drops, and
      the nested control flow.

    This makes [panic!] a primitive: it is declared as such in the trust lists
    of the proofs, and tested by checking that rustc panics on exactly the
    inputs where the translation fails. *)
let panics_as_failures (crate : crate) (f : fun_decl) : fun_decl =
  let rec in_module (path : string list) (n : name) : bool =
    match (path, n) with
    | [], _ -> true
    | m :: path, PeIdent (m', _) :: n -> m = m' && in_module path n
    | _ -> false
  in
  let decl_of (fid : fun_decl_id) : fun_decl option =
    FunDeclId.Map.find_opt fid crate.fun_decls
  in
  let is_panic_entry_point (d : fun_decl) : bool =
    d.signature.output = TNever
    && (in_module [ "core"; "panicking" ] d.item_meta.name
       || in_module [ "std"; "panicking" ] d.item_meta.name
       ||
       match d.item_meta.lang_item with
       | Some (RustcLangItemBeginPanic | RustcLangItemPanicImpl) -> true
       | _ -> false)
  in
  let callee (call : call) : fun_decl option =
    match call.func with
    | FnOpRegular { kind = Fun fid; _ } -> decl_of fid
    | _ -> None
  in
  let calls_panic_entry_point (call : call) : bool =
    match callee call with
    | Some d -> is_panic_entry_point d
    | None -> false
  in
  let calls_fmt (call : call) : bool =
    match callee call with
    | Some d -> in_module [ "core"; "fmt" ] d.item_meta.name
    | None -> false
  in
  (* The local a place is part of, if writing the place writes that local only
     (no dereference) *)
  let rec root_local (p : place) : local_id option =
    match p.kind with
    | PlaceLocal l -> Some l
    | PlaceProjection (p, (Field _ | PtrMetadata)) -> root_local p
    | _ -> None
  in
  let mentioned (st : statement) : LocalId.Set.t =
    let s = ref LocalId.Set.empty in
    let visitor =
      object
        inherit [_] iter_statement
        method! visit_local_id _ l = s := LocalId.Set.add l !s
      end
    in
    visitor#visit_statement () st;
    !s
  in
  let total_rvalue (rv : rvalue) : bool =
    match rv with
    | Use _ | RvRef _ | RawPtr _ | Aggregate _ | Discriminant _ | NullaryOp _ ->
        true
    | _ -> false
  in
  (* Remove the message statements before the panic: [before] is the reversed
     list of the statements which precede it *)
  (* The locals whose writes were removed, in the whole body *)
  let removed = ref LocalId.Set.empty in
  let drop_message (before : statement list) : statement list =
    let live = ref LocalId.Set.empty in
    let dead_write (p : place) : local_id option =
      match root_local p with
      | Some l when not (LocalId.Set.mem l !live) -> Some l
      | _ -> None
    in
    let keep (st : statement) =
      live := LocalId.Set.union (mentioned st) !live;
      true
    in
    let remove (l : local_id) =
      removed := LocalId.Set.add l !removed;
      false
    in
    List.filter
      (fun (st : statement) ->
        match st.kind with
        | Assign (p, rv) when total_rvalue rv -> (
            match dead_write p with
            | Some l -> remove l
            | None -> keep st)
        | Call (call, p, _) when calls_fmt call -> (
            match dead_write p with
            | Some l -> remove l
            | None -> keep st)
        | PlaceMention p -> Option.is_none (dead_write p) && keep st
        | Borrowck _ ->
            (* Fake reads and the like: they only matter to the borrow checker
               and do not make a local live *)
            not (LocalId.Set.is_empty (LocalId.Set.inter (mentioned st) !live))
        | StorageLive _ | StorageDead _ -> true
        | _ -> keep st)
      before
  in
  let rec update (before : statement list) (stl : statement list) :
      statement list =
    match stl with
    | [] -> List.rev before
    | ({ kind = Call (call, _, on_unwind); _ } as st) :: _
      when calls_panic_entry_point call ->
        List.rev_append (drop_message before)
          [ { st with kind = Panic ({ call with args = [] }, on_unwind) } ]
    | ({ kind = Panic (call, on_unwind); _ } as st) :: _ ->
        List.rev_append (drop_message before)
          [ { st with kind = Panic ({ call with args = [] }, on_unwind) } ]
    | st :: stl -> update (st :: before) stl
  in
  let visitor =
    object
      inherit [_] map_statement_base as super

      method! visit_block env b =
        let b = super#visit_block env b in
        { b with statements = update [] b.statements }
    end
  in
  (* The locals written somewhere in a body *)
  let written (b : block) : LocalId.Set.t =
    let s = ref LocalId.Set.empty in
    let add (p : place) =
      Option.iter (fun l -> s := LocalId.Set.add l !s) (root_local p)
    in
    let visitor =
      object
        inherit [_] iter_statement as super

        method! visit_statement env st =
          (match st.kind with
          | Assign (p, _) | Call (_, p, _) | SetDiscriminant (p, _) -> add p
          | _ -> ());
          super#visit_statement env st
      end
    in
    visitor#visit_block () b;
    !s
  in
  (* The locals of the messages: nothing writes them any more (on the other
     paths neither), so they are never initialized. Their storage statements
     (the drops on a [return], for instance) are removed and their type becomes
     [()]: their type ([core::fmt::Arguments], ...) is not used any more. *)
  let erase_unwritten (body : expr_body) : expr_body =
    let unwritten = LocalId.Set.diff !removed (written body.body) in
    let visitor =
      object
        inherit [_] map_statement_base as super

        method! visit_block env b =
          let b = super#visit_block env b in
          let statements =
            List.filter
              (fun (st : statement) ->
                match st.kind with
                | StorageLive l | StorageDead l ->
                    not (LocalId.Set.mem l unwritten)
                | _ -> true)
              b.statements
          in
          { b with statements }
      end
    in
    let locals =
      List.map
        (fun (v : local) ->
          if LocalId.Set.mem v.index unwritten then
            { v with local_ty = mk_unit_ty }
          else v)
        body.locals.locals
    in
    {
      body with
      body = visitor#visit_block () body.body;
      locals = { body.locals with locals };
    }
  in
  match f.body with
  | StructuredBody body ->
      let body = { body with body = visitor#visit_block () body.body } in
      { f with body = StructuredBody (erase_unwritten body) }
  | _ -> f

(** This micro-pass introduces intermediate assignments to access the global
    values in order to simplify the semantics.

    Whenever we access a constant, we introduce a shared borrow and a
    dereference. Ex.:

    {[
      let x = copy C;

        ~~>

      let tmp = &C;
      let x = copy *C;
    ]}

    Remark: we use the crate to lookup the type of the globals.

    TODO: generalize the evaluation of globals in the symbolic interpreter. *)
let decompose_global_accesses (crate : crate) (f : fun_decl) : fun_decl =
  (* Map  *)
  let body =
    match f.body with
    | StructuredBody body -> (
        let new_locals = ref [] in
        let _, gen =
          LocalId.mk_stateful_generator_starting_at_id
            (LocalId.of_int (List.length body.locals.locals))
        in
        let fresh_local ty =
          let local =
            {
              index = gen ();
              (* The types of the locals must have erased regions (this
                 includes the static region) *)
              local_ty = TypesUtils.ty_erase_regions ty;
              name = None;
              span = f.item_meta.span;
              is_mutable = true;
              borrowck_constraints = [];
              drop_flag_for = None;
            }
          in
          new_locals := local :: !new_locals;
          local.index
        in

        (* Function to decompose the operands in a statement *)
        let decompose_in_statement (st : statement) : statement list =
          let span = st.span in
          let new_statements = ref [] in

          (* Visit the rvalue *)
          let visitor =
            object
              inherit [_] map_statement as super
              method! visit_place _ p = super#visit_place p.ty p

              method! visit_PlaceGlobal ty gref =
                (* Compute the type of the reference *)
                let ref_ty = TRef (RErased, ty, RShared) in

                (* Introduce the intermediate reference *)
                let local_id =
                  let local_id = fresh_local ref_ty in
                  let metadata = Constant mk_unit_const in
                  let st =
                    {
                      span;
                      statement_id = StatementId.zero;
                      kind =
                        Assign
                          ( { kind = PlaceLocal local_id; ty = ref_ty },
                            RvRef
                              ( { kind = PlaceGlobal gref; ty },
                                BShared,
                                metadata ) );
                      comments_before = [];
                    }
                  in
                  new_statements := st :: !new_statements;
                  local_id
                in

                (* Finally we can update the place *)
                PlaceProjection
                  ({ kind = PlaceLocal local_id; ty = ref_ty }, Deref)
            end
          in

          let kind =
            match st.kind with
            | Assign (lv, rv) -> Assign (lv, visitor#visit_rvalue mk_unit_ty rv)
            | Assert (({ cond; _ } as assertion), on_failure, on_unwind) ->
                let cond = visitor#visit_operand mk_unit_ty cond in
                Assert ({ assertion with cond }, on_failure, on_unwind)
            | Call (({ func; args; _ } as call), dest, on_unwind) ->
                let func = visitor#visit_fn_operand mk_unit_ty func in
                let args = List.map (visitor#visit_operand mk_unit_ty) args in
                Call ({ call with func; args }, dest, on_unwind)
            | SetDiscriminant _ | StorageLive _ | StorageDead _ | PlaceMention _
            | Drop (_, _, _, _)
            | Panic _
            | UnwindTerminate _
            | UndefinedBehavior
            | Return
            | UnwindResume
            | Break _
            | Continue _
            | Nop
            | Switch _
            | Loop _ -> st.kind
            | _ ->
                [%craise] st.span
                  ("unsupported statement: " ^ show_statement_kind st.kind)
          in
          let st = { st with kind } in

          List.rev (st :: !new_statements)
        in

        (* Visit all the statements and decompose the operands *)
        try
          let body_body = map_statement decompose_in_statement body.body in
          StructuredBody
            {
              body with
              body = body_body;
              locals =
                {
                  body.locals with
                  locals = body.locals.locals @ List.rev !new_locals;
                };
            }
        with CFailure error ->
          let mctx = Charon.NameMatcher.ctx_from_crate crate in
          let fmt_env = Print.crate_to_fmt_env crate in
          let name = Print.name_to_string fmt_env f.item_meta.name in
          let name_pattern =
            try
              let c : Charon.NameMatcher.to_pat_config =
                {
                  tgt = TkPattern;
                  use_trait_decl_refs = ExtractName.match_with_trait_decl_refs;
                }
              in
              let pat =
                LlbcAstUtils.name_to_pattern (Some f.item_meta.span) mctx c
                  f.item_meta.name
              in
              Charon.NameMatcher.pattern_to_string { tgt = TkPattern } pat
            with CFailure _ ->
              "(could not compute the name pattern due to a different error)"
          in
          [%save_error_opt_span] error.span
            ("Failure when pre- processing: " ^ name
           ^ "; ignoring its body.\nName pattern: '" ^ name_pattern ^ "'");
          OpaqueBody)
    | other -> other
  in
  { f with body }

(** Charon introduces vtables for the traits which support dyn. We do not want
    to translate the corresponding type and global declarations. Moreover, the
    presence of those declarations leads to mutually recursive groups of traits
    and types. This micro-pass filters these definitions. *)
let remove_vtables (crate : crate) : crate =
  let global_src_is_vtable (src : global_source) : bool =
    match src with
    | VTableInstanceGlobal _ -> true
    | _ -> false
  in
  let fun_src_is_vtable (src : fun_source) : bool =
    match src with
    | VTableShimFun -> true
    | GlobalInitializerFun global -> (
        match GlobalDeclId.Map.find_opt global.id crate.global_decls with
        | Some global -> global_src_is_vtable global.src
        | None -> false)
    | _ -> false
  in
  let type_src_is_vtable (src : type_source) : bool =
    match src with
    | VTableType _ -> true
    | _ -> false
  in

  (* Filter the groups.

     We detect mixed groups which combine trait declarations and their corresponding
     vtable types, and remove the vtable types (and convert the group to a homogeneous
     group if possible). We also filter the globals (and the functions corresponding
     to their implementation) introduced for the vtables.
  *)
  let declarations =
    List.filter_map
      (fun (g : declaration_group) ->
        match g with
        | GlobalGroup g -> (
            (* Filter the vtables *)
            let keep (id : global_decl_id) : bool =
              match GlobalDeclId.Map.find_opt id crate.global_decls with
              | None -> true
              | Some d -> not (global_src_is_vtable d.src)
            in
            match g with
            | RecGroup ids ->
                let ids = List.filter keep ids in
                if ids <> [] then Some (GlobalGroup (RecGroup ids)) else None
            | NonRecGroup id ->
                if keep id then Some (GlobalGroup (NonRecGroup id)) else None)
        | FunGroup g -> (
            (* Filter the vtables *)
            let keep (id : fun_decl_id) : bool =
              match FunDeclId.Map.find_opt id crate.fun_decls with
              | None -> true
              | Some d -> not (fun_src_is_vtable d.src)
            in
            match g with
            | RecGroup ids ->
                let ids = List.filter keep ids in
                if ids <> [] then Some (FunGroup (RecGroup ids)) else None
            | NonRecGroup id ->
                if keep id then Some (FunGroup (NonRecGroup id)) else None)
        | TypeGroup g -> (
            (* Filter the vtables *)
            let keep (id : type_decl_id) : bool =
              match TypeDeclId.Map.find_opt id crate.type_decls with
              | None -> true
              | Some d -> not (type_src_is_vtable d.src)
            in
            match g with
            | RecGroup ids ->
                let ids = List.filter keep ids in
                if ids <> [] then Some (TypeGroup (RecGroup ids)) else None
            | NonRecGroup id ->
                if keep id then Some (TypeGroup (NonRecGroup id)) else None)
        | MixedGroup g -> (
            (* If the group is a mutually recursive group, filter the vtable types
               and check if the resulting group is only made of trait declarations.

               TODO: we should check whether the resulting group is recursive or not.
            *)
            match g with
            | RecGroup ids ->
                let keep (id : type_decl_id) : bool =
                  match TypeDeclId.Map.find_opt id crate.type_decls with
                  | None -> true
                  | Some d -> not (type_src_is_vtable d.src)
                in
                let ids =
                  List.filter
                    (fun (id : item_id) ->
                      match id with
                      | IdType id -> keep id
                      | _ -> true)
                    ids
                in
                (* Note that the resulting group shouldn't be empty, but we can
                   still support this case *)
                if ids = [] then None
                else if
                  List.for_all
                    (fun (id : item_id) ->
                      match id with
                      | IdTraitDecl _ -> true
                      | _ -> false)
                    ids
                then
                  (* There only remains trait ids *)
                  let ids =
                    List.map
                      (fun (id : item_id) ->
                        match id with
                        | IdTraitDecl id -> id
                        | _ -> raise (Failure "Unreachable"))
                      ids
                  in
                  (* If the resulting group is a singleton, check whether
                     it is recursive *)
                  match ids with
                  | [ id ] ->
                      let is_rec =
                        match TraitDeclId.Map.find_opt id crate.trait_decls with
                        | None ->
                            (* don't know so by default we consider it to be recursive *)
                            true
                        | Some d ->
                            (* We count the number of occurrences of the id of the trait
                             decl itself - if it's > 1 then it means it is recursive
                             (there is one occurrence for the [def_id] field) *)
                            let found = ref 0 in
                            let visitor =
                              object (self)
                                inherit [_] iter_trait_decl

                                method! visit_trait_ref_contents _
                                    { kind; trait_decl_ref = _ } =
                                  (* We ignore the [trait_decl_ref] which refer
                                     to the trait declaration itself if this is
                                     an occurrence of [Self] *)
                                  self#visit_trait_ref_kind () kind

                                method! visit_trait_decl_id _ id' =
                                  if id' = id then found := !found + 1
                              end
                            in
                            visitor#visit_trait_decl () { d with vtable = None };
                            !found > 1
                      in
                      if is_rec then Some (TraitDeclGroup (RecGroup [ id ]))
                      else Some (TraitDeclGroup (NonRecGroup id))
                  | _ -> Some (TraitDeclGroup (RecGroup ids))
                else Some (MixedGroup (RecGroup ids))
            | _ -> Some (MixedGroup g))
        | _ -> Some g)
      (Option.get crate.declarations)
  in

  (* *)
  let type_decls =
    TypeDeclId.Map.filter
      (fun _ (d : type_decl) -> not (type_src_is_vtable d.src))
      crate.type_decls
  in

  let global_decls =
    GlobalDeclId.Map.filter
      (fun _ (d : global_decl) -> not (global_src_is_vtable d.src))
      crate.global_decls
  in

  let fun_decls =
    FunDeclId.Map.filter
      (fun _ (d : fun_decl) -> not (fun_src_is_vtable d.src))
      crate.fun_decls
  in

  let trait_decls =
    TraitDeclId.Map.map
      (fun (d : trait_decl) ->
        (* Remove the vtable *)
        { d with vtable = None })
      crate.trait_decls
  in

  {
    crate with
    declarations = Some declarations;
    type_decls;
    global_decls;
    fun_decls;
    trait_decls;
  }

let name_is_valid (n : string) : bool =
  let is_valid_char c =
    (c >= 'a' && c <= 'z')
    || (c >= 'A' && c <= 'Z')
    || (c >= '0' && c <= '9')
    || c = '_'
  in
  String.for_all is_valid_char n

(** The basename introduced by Charon for impl types (see
    https://github.com/AeneasVerif/charon/issues/1013) is an invalid name: we
    detect this case here and use a valid name instead. As it only happens for
    inputs of type `impl Trait` we use `Impl` as a basename. *)
let rename_type_vars (crate : crate) : crate =
  let visitor =
    object
      inherit [_] map_crate as super

      method! visit_generic_params env generics =
        (* Explore the types and rename them *)
        let num_renames =
          List.length
            (List.filter
               (fun (p : type_param) -> not (name_is_valid p.name))
               generics.types)
        in
        let rename =
          if num_renames > 1 then (
            let index = ref 0 in
            fun () ->
              let i = !index in
              index := !index + 1;
              "Impl" ^ string_of_int i)
          else fun () -> "Impl"
        in
        let types =
          List.map
            (fun (p : type_param) ->
              let name = if name_is_valid p.name then p.name else rename () in
              { p with name })
            generics.types
        in
        super#visit_generic_params env { generics with types }
    end
  in
  visitor#visit_crate () crate

(** Simplify calls to:
    - the blanket [IntoIterator::into_iter] implementation (we replace it with
      an assignment)
    - the blanket [TryInto::try_into] implementation (we replace it with a call
      to the [try_from] method of the required [TryFrom] clause)

    TODO: remove once we have partial monomorphization *)
let simplify_trait_calls (crate : crate) : crate =
  (* Create a map from pattern to method *)
  (* Blanket definition for [into_iter] *)
  let into_iter_pat =
    NameMatcher.parse_pattern
      "core::iter::traits::collect::{core::iter::traits::collect::IntoIterator<@I, \
       @Item, @I>}::into_iter"
  in
  (* Blanket definition for [try_into] *)
  let try_into_pat =
    NameMatcher.parse_pattern
      "core::convert::{core::convert::TryInto<@T, @U, @Error>}::try_into"
  in
  let match_pattern = ExtractName.match_name crate in
  let is_blanket_into_iter = match_pattern into_iter_pat in
  let is_blanket_try_into = match_pattern try_into_pat in

  let try_replace_call (super_visit : unit -> statement_kind) (span : Meta.span)
      (call : call) (dest : place) (on_unwind : block) : statement_kind =
    match call.func with
    | FnOpRegular { kind = Fun fid; generics } -> (
        match FunDeclId.Map.find_opt fid crate.fun_decls with
        | Some d
          when List.length generics.trait_refs > 0 && List.length call.args > 0
          ->
            if is_blanket_into_iter d.item_meta.name then (
              (* Replace the call by an assignment *)
              [%sanity_check] span (List.length call.args = 1);
              let arg = Use (List.hd call.args, NoRetag) in
              Assign (dest, arg))
            else if is_blanket_try_into d.item_meta.name then (
              [%ldebug
                "- call: " ^ call_to_string crate call ^ "\n- generics: "
                ^ generic_args_to_string crate generics];
              (* There should be a single trait ref implementing [TryFrom] *)
              match generics.trait_refs with
              | [ trait_ref ] -> (
                  [%sanity_check] span (trait_ref.binder_regions = []);
                  (* There are two cases depending on whether this is an impl or not *)
                  match trait_ref.binder_value.kind with
                  | TraitImpl { id = impl_id; generics = impl_generics } ->
                      (* Lookup the impl to retrieve the method id *)
                      let impl =
                        [%unwrap_with_span] span
                          (TraitImplId.Map.find_opt impl_id crate.trait_impls)
                          "Internal error"
                      in
                      (* The TryFrom trait has a single method (try_from) *)
                      let method_ref =
                        [%unwrap_with_span] span
                          (List.nth_opt
                             (TraitMethodId.Map.values impl.methods)
                             0)
                          "Internal error"
                      in

                      [%sanity_check] span
                        (method_ref.binder_params = empty_generic_params);

                      [%ldebug
                        "- call: " ^ call_to_string crate call
                        ^ "\n- generics: "
                        ^ generic_args_to_string crate generics
                        ^ "\n- impl.generic_params: "
                        ^ generic_params_to_string crate impl.generics
                        ^ "\n- impl_generics: "
                        ^ generic_args_to_string crate impl_generics
                        ^ "\n- method_ref.binder_params: "
                        ^ generic_params_to_string crate
                            method_ref.binder_params
                        ^ "\n- method_ref.binder_value: "
                        ^ fun_decl_ref_to_string crate method_ref.binder_value
                        ^ "\n "];

                      (* Instantiate *)
                      let subst =
                        [%add_loc] Substitute.make_subst_from_generics
                          (Some span) impl.generics impl_generics
                          (UnknownTrait "UNREACHABLE")
                      in
                      let generics =
                        Substitute.generic_args_substitute subst
                          method_ref.binder_value.generics
                      in

                      (* *)
                      let kind = Fun method_ref.binder_value.id in
                      let func = FnOpRegular { kind; generics } in
                      Call ({ call with func }, dest, on_unwind)
                  | _ ->
                      (* TODO: *)
                      super_visit ())
              | _ -> [%internal_error] span)
            else super_visit ()
        | _ -> super_visit ())
    | _ -> super_visit ()
  in

  (* The map visitor to simplify the calls *)
  let visitor =
    object
      inherit [_] map_crate as super

      (* Keep track of the last span *)
      method! visit_statement _ st = super#visit_statement (Some st.span) st

      method! visit_Call span call dest on_unwind =
        try_replace_call
          (fun _ -> super#visit_Call span call dest on_unwind)
          (Option.get span) call dest on_unwind
    end
  in
  let crate = visitor#visit_crate None crate in

  (* Re-compute the set of used trait impls and fun declarations: by simplifying
     the calls we may have filtered some annoying ones

     Remark: the way we explore the crate is slightly approximative below.
     We should improve it.
  *)
  let used_impls = ref TraitImplId.TreeSet.empty in
  let impls_to_explore = ref [] in
  let used_funs = ref FunDeclId.TreeSet.empty in

  (* First explore the transparent functions *)
  let visitor =
    object
      inherit [_] iter_statement

      method! visit_trait_impl_id _ id =
        if not (TraitImplId.TreeSet.mem id !used_impls) then (
          used_impls := TraitImplId.TreeSet.add id !used_impls;
          impls_to_explore := id :: !impls_to_explore)

      method! visit_fun_decl_id _ id =
        used_funs := FunDeclId.TreeSet.add id !used_funs
    end
  in
  FunDeclId.Map.iter
    (fun _ (f : fun_decl) ->
      if f.item_meta.is_local then visitor#visit_fun_decl_id () f.def_id;
      match f.body with
      | StructuredBody body -> visitor#visit_block () body.body
      | TargetDispatchBody targets ->
          List.iter
            (fun ((_ : string), (fdr : Types.fun_decl_ref)) ->
              visitor#visit_fun_decl_id () fdr.id)
            targets
      | _ -> ())
    crate.fun_decls;

  GlobalDeclId.Map.iter
    (fun _ (d : global_decl) -> visitor#visit_constant_expr () d.value)
    crate.global_decls;

  TraitDeclId.Map.iter
    (fun _ (d : trait_decl) ->
      TraitMethodId.Map.iter
        (fun _ (d : trait_method binder) ->
          Option.iter
            (fun (default : fun_decl_ref) ->
              visitor#visit_fun_decl_id () default.id)
            d.binder_value.default)
        d.methods)
    crate.trait_decls;

  (* Add the local trait impls *)
  TraitImplId.Map.iter
    (fun _ (d : trait_impl) ->
      if d.item_meta.is_local then visitor#visit_trait_impl_id () d.def_id)
    crate.trait_impls;

  (* Explore the impls *)
  while !impls_to_explore <> [] do
    let id = List.hd !impls_to_explore in
    impls_to_explore := List.tl !impls_to_explore;
    match TraitImplId.Map.find_opt id crate.trait_impls with
    | None -> ()
    | Some impl ->
        List.iter
          (visitor#visit_region_binder visitor#visit_trait_ref ())
          impl.implied_trait_refs;
        TraitMethodId.Map.iter
          (fun _ (x : fun_decl_ref binder) ->
            visitor#visit_fun_decl_id () x.binder_value.id)
          impl.methods
  done;

  (* Filter the declaration groups we want to extract *)
  let keep_group (gr : declaration_group) : bool =
    match gr with
    | TraitImplGroup (NonRecGroup id) ->
        if TraitImplId.TreeSet.mem id !used_impls then true else false
    | TraitImplGroup (RecGroup ids) ->
        if List.exists (fun id -> TraitImplId.TreeSet.mem id !used_impls) ids
        then true
        else false
    | FunGroup (NonRecGroup id) ->
        if FunDeclId.TreeSet.mem id !used_funs then true else false
    | FunGroup (RecGroup ids) ->
        if List.exists (fun id -> FunDeclId.TreeSet.mem id !used_funs) ids then
          true
        else false
    | _ -> true
  in
  let declarations =
    Some (List.filter keep_group (Option.get crate.declarations))
  in

  (* *)
  { crate with declarations }

(** Repair the return lifetime of closure trait implementations.

    Charon sometimes fails to retrieve the lifetime constraints between the
    captured state and the output of a closure. When the captured fields use
    exactly one lifetime ['a], this temporary (ad-hoc) fix changes:
    {[
      call_mut<'a, 'b, 'c>(v@1 : &'c mut closure<'a, 'b>) -> &'b T
    ]}
    to:
    {[
      call_mut<'a, 'b, 'c>(v@1 : &'c mut closure<'a, 'b>) -> &'a T
    ]}

    The same repair applies to [call] and [call_once].

    See https://github.com/AeneasVerif/aeneas/issues/804 and
    https://github.com/AeneasVerif/charon/issues/1040.

    TODO: remove once the Charon issue is fixed. *)
let fix_closure_lifetimes (crate : crate) (f : fun_decl) : fun_decl =
  (* Decompose the type of the first argument (it should be the state).
     Look at the captured fields and return the unique lifetime mentioned
     therein, if there is one. Note that the closure adt may have lifetimes
     params not used in its fields. *)
  let find_input_region (ty : ty) =
    match ty with
    | TAdt { id; generics; builtin = None }
    | TRef (_, TAdt { id; generics; builtin = None }, _) -> (
        match TypeDeclId.Map.find_opt id crate.type_decls with
        | Some ({ src = ClosureType _; _ } as decl) -> (
            let fields =
              Substitute.type_decl_get_instantiated_variants_fields_types
                f.item_meta.span crate decl generics
              |> List.concat_map snd
            in
            let regions = ref RegionSet.empty in
            let visitor =
              object
                inherit [_] iter_ty
                method! visit_region _ r = regions := RegionSet.add r !regions
              end
            in
            List.iter (visitor#visit_ty ()) fields;
            match RegionSet.elements !regions with
            | [ RVar (Free _ as rid) ] -> Some rid
            | _ -> None)
        | _ -> None)
    | _ -> None
  in
  match f.signature.inputs with
  | [] -> f
  | first_input :: _ -> (
      match (find_input_region first_input, f.signature.output) with
      | Some input_rid, TRef (RVar _, ref_ty, kind) ->
          (* TODO: support more cases for the output? *)
          let output = TRef (RVar input_rid, ref_ty, kind) in
          (* Remark: we don't have to remove the region we substitute from the region
             parameters *)
          let signature = { f.signature with output } in
          let f = { f with signature } in
          [%ltrace
            let env = Print.crate_to_fmt_env crate in
            "Updated: " ^ Print.fun_decl_to_string env "" " " f];
          f
      | _, _ -> f)

(** Fill in erased lifetime arguments on closure types in function signatures.

    For example, the user may write:
    {[
      fn f<'a>(x: &'a u8) -> impl Fn() -> u8 + 'a {
        move || *x
      }
    ]}
    Charon resolves the opaque [impl Fn()] return type to the generated closure
    type, but leaves its lifetime argument erased:
    {[
      struct f::closure<'a> {
        _0 : &'a u8,
      }

      fn f<'a>(x : &'a u8) -> make::closure<'_>
    ]}
    The return type should instead be [f::closure<'a>].

    We can repair the signature when it binds exactly one region parameter: in
    that case every erased region argument of a closure type must refer to that
    region. With several region parameters, we cannot determine which lifetime
    the closure captured and leave the signature unchanged. Also note that the
    closure type may be nested inside another type, such as
    [Map<Range<i32>, f::closure<'_>>], so we have to be quite general.

    This complements [fix_closure_lifetimes], which repairs the generated
    closure methods rather than the function creating the closure.

    See https://github.com/AeneasVerif/charon/issues/1040 and
    https://github.com/AeneasVerif/aeneas/issues/1207.

    TODO: remove once the Charon issue is fixed. *)
let fix_closure_signature_regions (crate : crate) (f : fun_decl) : fun_decl =
  match f.generics.regions with
  | [ rp ] ->
      (* Only one region parameter: we can eventually fix *)
      let region = RVar (Free rp.index) in
      let updated = ref false in
      let is_closure_ty (id : TypeDeclId.id) : bool =
        match TypeDeclId.Map.find_opt id crate.type_decls with
        | Some { src = ClosureType _; _ } -> true
        | _ -> false
      in
      let visitor =
        object
          inherit [_] map_ty as super

          method! visit_TAdt env tref =
            let tref =
              if is_closure_ty tref.id then
                let regions =
                  List.map
                    (fun region0 ->
                      match region0 with
                      | RErased ->
                          updated := true;
                          region
                      | _ -> region0)
                    tref.generics.regions
                in
                { tref with generics = { tref.generics with regions } }
              else tref
            in
            super#visit_TAdt env tref
        end
      in
      let inputs = List.map (visitor#visit_ty ()) f.signature.inputs in
      let output = visitor#visit_ty () f.signature.output in
      if !updated then begin
        let signature = { f.signature with inputs; output } in
        let f = { f with signature } in
        [%ltrace
          let env = Print.crate_to_fmt_env crate in
          "Updated: " ^ Print.fun_decl_to_string env "" " " f];
        f
      end
      else f
  | _ -> f

(** Replace the reads of anonymous constants (i.e., the promoted constants) with
    calls to their initializers. Ex.:

    {[
      // Before
      x := copy { promoted_const }

          ~~>

      // After
      tmp := promoted_const ();
      x := move tmp
    ]}

    We need to introduce an auxiliary variable (rather than directly
    transforming the above statement into [x := promoted_const ()]) because the
    anonymous constant may appear anywhere in the statement, and in particular
    inside an arbitrary place. For instance, we may have to read a field of the
    constant through a dereference, like in [x := copy (( *promoted_const).f)]:
    we then generate:
    {[
      tmp := promoted_const ();
      x := copy (( *tmp).f)
    ]}

    This transformation is valid because the initializers of the anonymous
    constants are not allowed to have side effects: evaluating the initializer
    at the place where the constant is read (possibly several times) is thus
    equivalent to reading a value which was computed once and for all.

    We preserve the global declarations of the anonymous constants: we simply
    ignore them at extraction time (the calls to their initializers are later
    inlined, see [PureMicroPassesGeneral.inline_anon_const_initializers]).

    Remark: the new statements all have the id 0: this pass requires to refresh
    the ids later. *)
let anon_consts_to_calls (crate : crate) : crate =
  (* Retrieve the anonymous constants and their initializers *)
  let anon_consts =
    GlobalDeclId.Map.filter_map
      (fun _ (g : global_decl) ->
        match g.global_kind with
        | AnonConst -> Charon.GAstUtils.init_fun_id_of_global g
        | _ -> None)
      crate.global_decls
  in
  let update_fun (f : fun_decl) : fun_decl =
    match f.body with
    | StructuredBody body ->
        let new_locals = ref [] in
        let _, gen =
          LocalId.mk_stateful_generator_starting_at_id
            (LocalId.of_int (List.length body.locals.locals))
        in
        let fresh_local ty =
          let local =
            {
              index = gen ();
              (* The types of the locals must have erased regions (this
                 includes the static region) *)
              local_ty = TypesUtils.ty_erase_regions ty;
              name = None;
              span = f.item_meta.span;
              is_mutable = true;
              borrowck_constraints = [];
              drop_flag_for = None;
            }
          in
          new_locals := local :: !new_locals;
          local.index
        in
        let update_statement (st : statement) : statement list =
          let span = st.span in
          let new_statements = ref [] in
          (* Introduce a call to the initializer of the anonymous constant, if
             the global is one *)
          let call_initializer (gref : global_decl_ref) (ty : ty) : place option
              =
            match GlobalDeclId.Map.find_opt gref.id anon_consts with
            | Some init_id ->
                let dest = { kind = PlaceLocal (fresh_local ty); ty } in
                let call =
                  {
                    func =
                      FnOpRegular
                        { kind = Fun init_id; generics = gref.generics };
                    args = [];
                    safety = Inherit;
                  }
                in
                let on_unwind =
                  { span; block_id = BlockId.zero; statements = [] }
                in
                new_statements :=
                  {
                    span;
                    statement_id = StatementId.zero;
                    kind = Call (call, dest, on_unwind);
                    comments_before = [];
                  }
                  :: !new_statements;
                Some dest
            | None -> None
          in
          let visitor =
            object
              inherit [_] map_statement as super

              (* The nested statements are handled by [map_statement] *)
              method! visit_block _ b = b

              method! visit_Constant env (cv : constant_expr) =
                match cv.kind with
                | CGlobal gref -> (
                    match call_initializer gref cv.ty with
                    | Some dest -> Move dest
                    | None -> super#visit_Constant env cv)
                | _ -> super#visit_Constant env cv

              method! visit_place env (p : place) =
                match p.kind with
                | PlaceGlobal gref -> (
                    match call_initializer gref p.ty with
                    | Some dest -> dest
                    | None -> super#visit_place env p)
                | _ -> super#visit_place env p
            end
          in
          let st = visitor#visit_statement () st in
          List.rev (st :: !new_statements)
        in
        let body_body = map_statement update_statement body.body in
        let body =
          StructuredBody
            {
              body with
              body = body_body;
              locals =
                {
                  body.locals with
                  locals = body.locals.locals @ List.rev !new_locals;
                };
            }
        in
        { f with body }
    | _ -> f
  in
  { crate with fun_decls = FunDeclId.Map.map update_fun crate.fun_decls }

(** The anonymous constants (i.e., the promoted constants) are replaced with
    calls to their initializers by [anon_consts_to_calls]. The output type of
    those initializers contains erased regions: we replace them with fresh
    region parameters (and update the call sites accordingly) so that we can
    treat them like normal function calls. *)
let fix_anon_const_initializers (crate : crate) (f : fun_decl) : fun_decl =
  let is_anon_const_initializer =
    fun_decl_is_anon_const_initializer crate.global_decls
  in
  (* Count the erased regions in the output of a function *)
  let count_erased (ty : ty) : int =
    let n = ref 0 in
    let visitor =
      object
        inherit [_] iter_ty
        method! visit_RErased _ = incr n
      end
    in
    visitor#visit_ty () ty;
    !n
  in
  (* Update the calls to the anonymous constant initializers *)
  let visitor =
    object
      inherit [_] map_statement as super

      method! visit_fn_ptr env (fn_ptr : fn_ptr) =
        match fn_ptr.kind with
        | Fun fid -> (
            match FunDeclId.Map.find_opt fid crate.fun_decls with
            | Some callee when is_anon_const_initializer callee ->
                let n = count_erased callee.signature.output in
                let regions =
                  fn_ptr.generics.regions @ List.init n (fun _ -> RErased)
                in
                { fn_ptr with generics = { fn_ptr.generics with regions } }
            | _ -> super#visit_fn_ptr env fn_ptr)
        | _ -> super#visit_fn_ptr env fn_ptr
    end
  in
  let body =
    match f.body with
    | StructuredBody body ->
        StructuredBody { body with body = visitor#visit_block () body.body }
    | body -> body
  in
  let f = { f with body } in
  (* Update the signature *)
  if is_anon_const_initializer f then
    let new_regions = ref [] in
    let next_index =
      ref
        (List.fold_left
           (fun n (rp : region_param) -> max n (RegionId.to_int rp.index + 1))
           0 f.generics.regions)
    in
    let visitor =
      object
        inherit [_] map_ty

        method! visit_RErased _ =
          let index = RegionId.of_int !next_index in
          incr next_index;
          new_regions :=
            {
              index;
              name = None;
              variance = VaUnknown;
              mutability = LtUnknown;
              late_bound = false;
            }
            :: !new_regions;
          RVar (Free index)
      end
    in
    let output = visitor#visit_ty () f.signature.output in
    let regions = f.generics.regions @ List.rev !new_regions in
    {
      f with
      signature = { f.signature with output };
      generics = { f.generics with regions };
    }
  else f

(** Remove the trait clauses of the compiler intrinsics.

    An intrinsic ([IntrinsicBody]) has no body: the compiler implements it for
    each type it is instantiated with, so its trait bounds ([T: Copy],
    [T: IntegerPrimitive], ...) only restrict these types and carry no
    information. Keeping them as arguments creates dependencies which do not
    exist in the semantics, and these dependencies can be cyclic: the method
    [<u8 as Ord>::min] calls [integer_min::<u8>] with the implementation
    [IntegerPrimitive for u8], whose parent clause is [Ord for u8] itself, so
    the trait implementation, its method and [IntegerPrimitive for u8] form a
    mutually recursive group that the backends can not express.

    We remove the trait clauses of every intrinsic which is not mapped to a
    builtin definition (the builtins have a fixed signature), and whose
    signature does not refer to them (through associated types, for instance),
    together with the corresponding trait references at the call sites. *)
let erase_intrinsic_trait_clauses (crate : crate) : crate =
  let ctx = Charon.NameMatcher.ctx_from_crate crate in
  let refers_to_clauses (f : fun_decl) : bool =
    let visitor =
      object
        inherit [_] iter_fun_sig
        method! visit_Clause _ _ _ = raise Found
        method! visit_ParentClause _ _ _ _ = raise Found
      end
    in
    try
      visitor#visit_fun_sig () f.signature;
      f.generics.trait_type_constraints <> []
    with Found -> true
  in
  let erased =
    FunDeclId.Map.filter
      (fun _ (f : fun_decl) ->
        match f.body with
        | IntrinsicBody _ ->
            f.generics.trait_clauses <> []
            && (not
                  (ExtractBuiltin.NameMatcherMap.mem ctx f.item_meta.name
                     (ExtractBuiltin.builtin_funs_map ())))
            && not (refers_to_clauses f)
        | _ -> false)
      crate.fun_decls
  in
  if FunDeclId.Map.is_empty erased then crate
  else
    let is_erased id = FunDeclId.Map.mem id erased in
    let erase_args (generics : generic_args) =
      { generics with trait_refs = [] }
    in
    let visitor =
      object
        inherit [_] map_crate as super

        method! visit_fn_ptr env (fn_ptr : fn_ptr) =
          let fn_ptr = super#visit_fn_ptr env fn_ptr in
          match fn_ptr.kind with
          | Fun id when is_erased id ->
              { fn_ptr with generics = erase_args fn_ptr.generics }
          | _ -> fn_ptr

        method! visit_fun_decl_ref env (r : fun_decl_ref) =
          let r = super#visit_fun_decl_ref env r in
          if is_erased r.id then { r with generics = erase_args r.generics }
          else r

        method! visit_fun_decl env (f : fun_decl) =
          let f = super#visit_fun_decl env f in
          if is_erased f.def_id then
            { f with generics = { f.generics with trait_clauses = [] } }
          else f
      end
    in
    [%ldebug
      Printf.sprintf "erase_intrinsic_trait_clauses: %d intrinsics"
        (FunDeclId.Map.cardinal erased)];
    visitor#visit_crate () crate

(** Split the mixed declaration groups into their strongly connected components.

    Charon computes the declaration groups before the pre-passes, which can
    remove dependencies ({!erase_intrinsic_trait_clauses}, for instance). A
    group which mixes several kinds of declarations (a type and a function, a
    function and a trait implementation, ...) is not supported by the backends,
    but it may be that its declarations are not actually mutually recursive any
    more. We recompute the dependencies between the declarations of each mixed
    group and replace the group by its strongly connected components, in
    dependency order. The components which are still mixed stay mixed groups
    (and are reported as before). *)
let split_mixed_groups (crate : crate) : crate =
  let deps_of (id : item_id) : Meta.AnyDeclIdSet.t * bool =
    (* The ids that the declaration refers to, and whether it refers to itself
       (its own id is visited once, as its [def_id]). *)
    let deps = ref Meta.AnyDeclIdSet.empty in
    let self_refs = ref 0 in
    let add (i : item_id) =
      if i = id then incr self_refs else deps := Meta.AnyDeclIdSet.add i !deps
    in
    let visitor =
      object
        inherit [_] iter_crate
        method! visit_type_decl_id _ i = add (IdType i)
        method! visit_fun_decl_id _ i = add (IdFun i)
        method! visit_global_decl_id _ i = add (IdGlobal i)
        method! visit_trait_decl_id _ i = add (IdTraitDecl i)
        method! visit_trait_impl_id _ i = add (IdTraitImpl i)

        (* The source of a function (the impl or trait it is a method of) is a
           back-reference, not a use: a method only depends on its impl if its
           signature or body does. Counting it would put every method in the
           group of its impl, and with it every function the impl's other
           methods call. *)
        method! visit_fun_source _ _ = ()
      end
    in
    (match id with
    | IdType i ->
        Option.iter
          (visitor#visit_type_decl ())
          (TypeDeclId.Map.find_opt i crate.type_decls)
    | IdFun i ->
        Option.iter
          (visitor#visit_fun_decl ())
          (FunDeclId.Map.find_opt i crate.fun_decls)
    | IdGlobal i ->
        Option.iter
          (visitor#visit_global_decl ())
          (GlobalDeclId.Map.find_opt i crate.global_decls)
    | IdTraitDecl i ->
        Option.iter
          (visitor#visit_trait_decl ())
          (TraitDeclId.Map.find_opt i crate.trait_decls)
    | IdTraitImpl i ->
        Option.iter
          (visitor#visit_trait_impl ())
          (TraitImplId.Map.find_opt i crate.trait_impls));
    (!deps, !self_refs > 1)
  in
  let group_of_component (ids : item_id list) (is_rec : bool) :
      declaration_group =
    let mk : type a. a list -> a g_declaration_group =
     fun ids ->
      match ids with
      | [ id ] when not is_rec -> NonRecGroup id
      | _ -> RecGroup ids
    in
    let all f = List.filter_map f ids in
    let n = List.length ids in
    let types =
      all (function
        | IdType i -> Some i
        | _ -> None)
    in
    let funs =
      all (function
        | IdFun i -> Some i
        | _ -> None)
    in
    let globals =
      all (function
        | IdGlobal i -> Some i
        | _ -> None)
    in
    let trait_decls =
      all (function
        | IdTraitDecl i -> Some i
        | _ -> None)
    in
    let trait_impls =
      all (function
        | IdTraitImpl i -> Some i
        | _ -> None)
    in
    if List.length types = n then TypeGroup (mk types)
    else if List.length funs = n then FunGroup (mk funs)
    else if List.length globals = n then GlobalGroup (mk globals)
    else if List.length trait_decls = n then TraitDeclGroup (mk trait_decls)
    else if List.length trait_impls = n then TraitImplGroup (mk trait_impls)
    else MixedGroup (RecGroup ids)
  in
  (* Earlier passes remove declarations (the vtables, for instance) without
     updating the groups: we only keep the declarations which still exist. *)
  let exists (id : item_id) : bool =
    match id with
    | IdType i -> TypeDeclId.Map.mem i crate.type_decls
    | IdFun i -> FunDeclId.Map.mem i crate.fun_decls
    | IdGlobal i -> GlobalDeclId.Map.mem i crate.global_decls
    | IdTraitDecl i -> TraitDeclId.Map.mem i crate.trait_decls
    | IdTraitImpl i -> TraitImplId.Map.mem i crate.trait_impls
  in
  let split (ids : item_id list) : declaration_group list =
    let ids = List.filter exists ids in
    let members = Meta.AnyDeclIdSet.of_list ids in
    let deps =
      List.map
        (fun id ->
          let deps, self = deps_of id in
          (id, (Meta.AnyDeclIdSet.inter deps members, self)))
        ids
    in
    let module Scc = SCC.Make (Meta.OrderedAnyDeclId) in
    let sccs =
      Scc.compute
        (List.map
           (fun (id, (deps, _)) ->
             (id, Scc.S.of_list (Meta.AnyDeclIdSet.elements deps)))
           deps)
    in
    List.map
      (fun (_, component) ->
        let is_rec =
          match component with
          | [ id ] -> snd (snd (List.find (fun (i, _) -> i = id) deps))
          | _ -> true
        in
        group_of_component component is_rec)
      (SCC.SccId.Map.bindings sccs.sccs)
  in
  match crate.declarations with
  | None -> crate
  | Some decls ->
      let decls =
        List.concat_map
          (fun (g : declaration_group) ->
            match g with
            | MixedGroup g -> split (g_declaration_group_to_list g)
            | _ -> [ g ])
          decls
      in
      { crate with declarations = Some decls }

(** Remove the allocator argument [Global] of the boxes: [Box<T, Global>]
    becomes [Box<T>].

    A crate translated without [--hide-allocator] (see {!Config.keep_allocator})
    keeps the allocator parameter of the standard containers, including the
    builtin box. The model of a box is its content, and the global allocator is
    a stateless, zero-sized value, so the model of [Box<T, Global>] is that of
    [Box<T>] (we also remove the trait reference [Global: Allocator] of the
    box's clause, in types and in the names of the impl blocks of [Box<T>]). A
    box with any other allocator is kept as it is: its allocator may have a
    state, which the model would lose, and its translation reports the box as
    unsupported. *)
let erase_box_global_allocator (crate : crate) : crate =
  let global = NameMatcher.parse_pattern "alloc::alloc::Global" in
  let match_name = ExtractName.match_name crate in
  let is_global (ty : ty) : bool =
    match ty with
    | TAdt { id; builtin = None; generics } when generics = empty_generic_args
      -> (
        match TypeDeclId.Map.find_opt id crate.type_decls with
        | Some d -> match_name global d.item_meta.name
        | None -> false)
    | _ -> false
  in
  let visitor =
    object (self)
      inherit [_] map_crate as super

      method! visit_ty env ty =
        match super#visit_ty env ty with
        | TAdt ({ builtin = Some TBox; generics; _ } as tref) -> (
            match generics.types with
            | [ t; a ] when is_global a ->
                (* The trait references are the [A: Allocator] clause *)
                TAdt
                  {
                    tref with
                    generics = { generics with types = [ t ]; trait_refs = [] };
                  }
            | _ -> TAdt tref)
        | ty -> ty

      (* The names are opaque to the visitors: the types in their impl blocks
         ([alloc::boxed::{Box<T, Global>}::new]) are rewritten here, so that
         they match the names of the builtin definitions. *)
      method! visit_item_meta env meta =
        let meta = super#visit_item_meta env meta in
        let visit_elem (e : path_elem) : path_elem =
          match e with
          | PeImpl (ImplElemTy b) ->
              PeImpl
                (ImplElemTy
                   { b with binder_value = self#visit_ty env b.binder_value })
          | e -> e
        in
        { meta with name = List.map visit_elem meta.name }
    end
  in
  visitor#visit_crate () crate

(** Replace every pattern type [T is pat] by its base type [T].

    A pattern type is representationally identical to its base type; the pattern
    only restricts its valid values (e.g. the niche types of [NonZero]). The
    model keeps the values and forgets the restriction: every behaviour of the
    program is still a behaviour of the model, which is what the translation of
    a type requires.

    A transmute between a pattern type and its base type becomes a transmute
    from a type to itself, which this pass also replaces by the identity. *)
let erase_pattern_types (crate : crate) : crate =
  let operand_ty (op : operand) : ty =
    match op with
    | Copy (p, _) | Read p | Move p -> p.ty
    | Constant c -> c.ty
  in
  let visitor =
    object
      inherit [_] map_crate as super

      method! visit_ty env ty =
        match super#visit_ty env ty with
        | TPattern (base, _) -> base
        | ty -> ty

      method! visit_rvalue env rv =
        match super#visit_rvalue env rv with
        | UnaryOp (Cast (CastTransmute tgt), op) when operand_ty op = tgt ->
            Use (op, NoRetag)
        | rv -> rv
    end
  in
  visitor#visit_crate () crate

(** The generic associated types of a trait which {!erase_lifetime_gats} turns
    into associated types without parameters, with the id of the parent clause
    which each of their clauses becomes. *)
type erased_gats = TraitClauseId.id TraitClauseId.Map.t AssocTypeId.Map.t

(** Turn the generic associated types whose parameters are all lifetimes into
    associated types without parameters.

    Charon lifts the associated types to parameters of their trait, but not the
    generic associated types, such as:
    {[
      trait Pattern {
        type Searcher<'a>: Searcher<'a>;
      }
    ]}

    The translation erases the lifetimes: [Self::Searcher<'a>] is translated to
    the same type for every lifetime ['a], a field [Searcher] of the trait, and
    the trait [Searcher<'a>] to the trait [Searcher]. When the parameters of a
    generic associated type are all lifetimes, we can thus erase them here,
    which turns it into an associated type without parameters:
    - its parameters are removed, and the lifetimes they bind are erased, in the
      trait declaration and in the trait implementations;
    - its clauses become parent clauses of the trait, as Charon does for the
      associated types without parameters (Charon keeps the clauses which
      mention the parameters of the type on the type): they are appended to the
      parent clauses of the trait, and the trait references which prove them to
      the parent trait references of the implementations, in the same order (the
      builtin implementations have no generic associated types, which Charon
      assumes as well);
    - its arguments are removed from the types which refer to it
      ([Self::Searcher<'a>] becomes [Self::Searcher]), and the references to its
      clauses ([ItemClause]) become references to the parent clauses
      ([ParentClause]).

    The lifetimes of the arguments are irrelevant to the borrow checking: like
    the values of the type parameters, the values of the associated types don't
    contain mutable borrows (see {!SymbolicToPure.translate_trait_impl}). The
    generic associated types with type or constant parameters are left
    unchanged: the translation rejects them. *)
let erase_lifetime_gats (crate : crate) : crate =
  let is_lifetime_gat (params : generic_params) : bool =
    params.regions <> [] && generic_params_has_lifetimes_only params
  in
  (* Removes the binder of an associated type, erasing the lifetimes it binds *)
  let erase_binder =
    Substitute.subst_remove_binder_zero
      { Substitute.error_sb_subst with r_sb_subst = (fun _ -> RErased) }
  in
  let subst = Substitute.st_substitute_visitor in
  let erase_trait_decl (decl : trait_decl) : trait_decl * erased_gats =
    let erase (parents, types, erased) (type_id, (ty : trait_assoc_ty binder)) =
      if not (is_lifetime_gat ty.binder_params) then (parents, types, erased)
      else
        let { name; attr_info; default; implied_clauses } : trait_assoc_ty =
          ty.binder_value
        in
        let num_parents = List.length parents in
        let ids =
          List.mapi
            (fun i (clause : trait_param) ->
              (clause.clause_id, TraitClauseId.of_int (num_parents + i)))
            implied_clauses
        in
        let clauses =
          List.map2
            (fun clause (_, clause_id) ->
              { (subst#visit_trait_param erase_binder clause) with clause_id })
            implied_clauses ids
        in
        let default =
          Option.map (subst#visit_trait_assoc_ty_impl erase_binder) default
        in
        let ty : trait_assoc_ty binder =
          {
            binder_params = empty_generic_params;
            binder_value = { name; attr_info; default; implied_clauses = [] };
          }
        in
        ( parents @ clauses,
          AssocTypeId.Map.add type_id ty types,
          AssocTypeId.Map.add type_id (TraitClauseId.Map.of_list ids) erased )
    in
    let implied_clauses, types, erased =
      List.fold_left erase
        (decl.implied_clauses, decl.types, AssocTypeId.Map.empty)
        (AssocTypeId.Map.bindings decl.types)
    in
    ({ decl with implied_clauses; types }, erased)
  in
  let erased_decls = TraitDeclId.Map.map erase_trait_decl crate.trait_decls in
  let trait_decls = TraitDeclId.Map.map fst erased_decls in
  let erased : erased_gats TraitDeclId.Map.t =
    TraitDeclId.Map.filter_map
      (fun _ (_, erased) ->
        if AssocTypeId.Map.is_empty erased then None else Some erased)
      erased_decls
  in
  (* Returns [None] if the implementation doesn't match its trait: we can't
     update it, and we remove it (with an error) *)
  let erase_trait_impl (impl : trait_impl) : trait_impl option =
    match TraitDeclId.Map.find_opt impl.impl_trait.id erased with
    | None -> Some impl
    | Some erased ->
        let span = impl.item_meta.span in
        let decl =
          [%silent_unwrap] span
            (TraitDeclId.Map.find_opt impl.impl_trait.id crate.trait_decls)
        in
        if
          List.length impl.implied_trait_refs
          <> List.length decl.implied_clauses
          || not
               (AssocTypeId.Map.for_all
                  (fun type_id _ -> AssocTypeId.Map.mem type_id impl.types)
                  erased)
        then (
          [%save_error] span
            "Ignoring this trait implementation: its parent trait references \
             or its associated types don't match its trait";
          None)
        else
          let erase (parent_refs, types) (type_id, _) =
            let ty : trait_assoc_ty_impl binder =
              [%silent_unwrap] span (AssocTypeId.Map.find_opt type_id types)
            in
            let { value; implied_trait_refs } : trait_assoc_ty_impl =
              subst#visit_trait_assoc_ty_impl erase_binder ty.binder_value
            in
            let ty : trait_assoc_ty_impl binder =
              {
                binder_params = empty_generic_params;
                binder_value = { value; implied_trait_refs = [] };
              }
            in
            ( parent_refs @ implied_trait_refs,
              AssocTypeId.Map.add type_id ty types )
          in
          let implied_trait_refs, types =
            List.fold_left erase
              (impl.implied_trait_refs, impl.types)
              (AssocTypeId.Map.bindings erased)
          in
          Some { impl with implied_trait_refs; types }
  in
  let crate =
    {
      crate with
      trait_decls;
      trait_impls =
        TraitImplId.Map.filter_map
          (fun _ impl -> erase_trait_impl impl)
          crate.trait_impls;
    }
  in
  (* Update the references to the types and to their clauses *)
  let find_erased (trait_id : TraitDeclId.id) (type_id : AssocTypeId.id) :
      TraitClauseId.id TraitClauseId.Map.t option =
    Option.bind
      (TraitDeclId.Map.find_opt trait_id erased)
      (AssocTypeId.Map.find_opt type_id)
  in
  let visitor =
    object
      inherit [_] map_crate as super

      method! visit_ty env ty =
        match super#visit_ty env ty with
        | TTraitType (tref, type_id, generics)
          when Option.is_some (find_erased tref.trait_decl_ref.id type_id) ->
            [%sanity_check_opt_span] None
              (generic_args_has_lifetimes_only generics);
            TTraitType (tref, type_id, empty_generic_args)
        | ty -> ty

      method! visit_trait_ref env tref =
        let tref = super#visit_trait_ref env tref in
        match tref.kind with
        | ItemClause (parent, type_id, _, clause_id, clause_args) -> (
            match
              Option.bind
                (find_erased parent.trait_decl_ref.id type_id)
                (TraitClauseId.Map.find_opt clause_id)
            with
            | Some id ->
                { tref with kind = ParentClause (parent, id, clause_args) }
            | None -> tref)
        | _ -> tref
    end
  in
  visitor#visit_crate () crate

(** Is a function replaced by a model of the backend library (see
    {!ExtractBuiltin})? The initializer of a global is if its global is. *)
let fun_is_replaced_by_model (crate : crate) (mctx : Charon.NameMatcher.ctx)
    (d : fun_decl) : bool =
  let open ExtractBuiltin in
  match fun_decl_global_initializer d with
  | Some global -> (
      match GlobalDeclId.Map.find_opt global.id crate.global_decls with
      | Some g ->
          NameMatcherMap.mem mctx g.item_meta.name (builtin_globals_map ())
      | None -> false)
  | None -> NameMatcherMap.mem mctx d.item_meta.name (builtin_funs_map ())

(** The items that the declaration of an item uses. *)
let item_uses (crate : crate) (id : item_id) : Meta.AnyDeclIdSet.t =
  let uses = ref Meta.AnyDeclIdSet.empty in
  let add id = uses := Meta.AnyDeclIdSet.add id !uses in
  let visitor =
    object
      inherit [_] iter_crate
      method! visit_type_decl_id _ id = add (IdType id)
      method! visit_fun_decl_id _ id = add (IdFun id)
      method! visit_global_decl_id _ id = add (IdGlobal id)
      method! visit_trait_decl_id _ id = add (IdTraitDecl id)
      method! visit_trait_impl_id _ id = add (IdTraitImpl id)

      (* The names are only printed *)
      method! visit_item_meta _ _ = ()
    end
  in
  (match id with
  | IdType id ->
      Option.iter
        (visitor#visit_type_decl ())
        (TypeDeclId.Map.find_opt id crate.type_decls)
  | IdFun id ->
      Option.iter
        (visitor#visit_fun_decl ())
        (FunDeclId.Map.find_opt id crate.fun_decls)
  | IdGlobal id ->
      Option.iter
        (visitor#visit_global_decl ())
        (GlobalDeclId.Map.find_opt id crate.global_decls)
  | IdTraitDecl id ->
      Option.iter
        (visitor#visit_trait_decl ())
        (TraitDeclId.Map.find_opt id crate.trait_decls)
  | IdTraitImpl id ->
      Option.iter
        (visitor#visit_trait_impl ())
        (TraitImplId.Map.find_opt id crate.trait_impls));
  !uses

(** Keep the items of a declaration group which satisfy [keep]; [None] if none
    does. *)
let filter_declaration_group (keep : item_id -> bool) (g : declaration_group) :
    declaration_group option =
  let filter :
      'a.
      ('a -> item_id) -> 'a g_declaration_group -> 'a g_declaration_group option
      =
   fun to_item g ->
    match g with
    | NonRecGroup id -> if keep (to_item id) then Some g else None
    | RecGroup ids -> (
        match List.filter (fun id -> keep (to_item id)) ids with
        | [] -> None
        | ids -> Some (RecGroup ids))
  in
  match g with
  | TypeGroup g ->
      Option.map (fun g -> TypeGroup g) (filter (fun id -> IdType id) g)
  | FunGroup g ->
      Option.map (fun g -> FunGroup g) (filter (fun id -> IdFun id) g)
  | GlobalGroup g ->
      Option.map (fun g -> GlobalGroup g) (filter (fun id -> IdGlobal id) g)
  | TraitDeclGroup g ->
      Option.map
        (fun g -> TraitDeclGroup g)
        (filter (fun id -> IdTraitDecl id) g)
  | TraitImplGroup g ->
      Option.map
        (fun g -> TraitImplGroup g)
        (filter (fun id -> IdTraitImpl id) g)
  | MixedGroup g -> Option.map (fun g -> MixedGroup g) (filter (fun id -> id) g)

(** Drop the bodies of the items that models replace, and the declarations that
    only these bodies use.

    Aeneas replaces the functions and globals whose names match a builtin entry
    by models of the backend library (see {!ExtractBuiltin}), and never extracts
    their translation. With Charon's [--extract-opaque-bodies], the crate still
    contains their bodies, and the items that these bodies use. This pass makes
    the replaced items opaque, and removes from the declarations to translate
    the items that the crate uses only through them:
    - the analysis of the functions ({!FunsAnalysis}) then takes the effects of
      a replaced function (can it fail, diverge, ...) from its model, not from a
      body that the translation does not use: the model of [f64::abs] cannot
      fail, while its body calls an intrinsic which can;
    - Aeneas does not translate what only the models make unused, which would
      otherwise be listed as missing external definitions, or fail to translate:
      the body of [f32::to_bits] is a [transmute], and the body of [f64::abs]
      reaches the default methods of [PartialOrd].

    Charon does not record the items it started from, so the items kept are
    those reachable, without going through a dropped body, from the crate's own
    items and from the declaration groups that no other group uses (the items
    Charon started from are among those). *)
let drop_bodies_replaced_by_models (crate : crate) : crate =
  let mctx = Charon.NameMatcher.ctx_from_crate crate in
  let replaced =
    FunDeclId.Map.filter
      (fun _ (d : fun_decl) ->
        has_body d.body && fun_is_replaced_by_model crate mctx d)
      crate.fun_decls
  in
  match crate.declarations with
  | None -> crate
  | Some _ when FunDeclId.Map.is_empty replaced -> crate
  | Some declarations ->
      let opaque_crate =
        {
          crate with
          fun_decls =
            FunDeclId.Map.map
              (fun (d : fun_decl) ->
                if FunDeclId.Map.mem d.def_id replaced then
                  { d with body = OpaqueBody }
                else d)
              crate.fun_decls;
        }
      in
      (* The groups which another group uses *)
      let group_of = Hashtbl.create 1024 in
      List.iteri
        (fun i g ->
          List.iter
            (fun id -> Hashtbl.replace group_of id i)
            (declaration_group_to_list g))
        declarations;
      let used_groups = Hashtbl.create 1024 in
      Hashtbl.iter
        (fun id i ->
          Meta.AnyDeclIdSet.iter
            (fun used ->
              match Hashtbl.find_opt group_of used with
              | Some j when j <> i -> Hashtbl.replace used_groups j ()
              | _ -> ())
            (item_uses crate id))
        group_of;
      (* The items reachable from the roots without going through a dropped
         body *)
      let is_local id =
        match crate_get_item_meta crate id with
        | Some meta -> meta.is_local
        | None -> false
      in
      let reachable = ref Meta.AnyDeclIdSet.empty in
      let rec reach id =
        if not (Meta.AnyDeclIdSet.mem id !reachable) then begin
          reachable := Meta.AnyDeclIdSet.add id !reachable;
          Meta.AnyDeclIdSet.iter reach (item_uses opaque_crate id)
        end
      in
      Hashtbl.iter
        (fun id i ->
          if is_local id || not (Hashtbl.mem used_groups i) then reach id)
        group_of;
      let keep id = Meta.AnyDeclIdSet.mem id !reachable in
      let dropped =
        List.filter
          (fun id -> not (keep id))
          (List.of_seq (Hashtbl.to_seq_keys group_of))
      in
      log#linfo
        (lazy
          (Printf.sprintf
             "%d items are replaced by models: their bodies are not \
              translated, nor the %d declarations that only these bodies use"
             (FunDeclId.Map.cardinal replaced)
             (List.length dropped)));
      [%ldebug
        let env = Print.crate_to_fmt_env crate in
        "The declarations that only the bodies of the items replaced by models \
         use:\n"
        ^ String.concat "\n"
            (List.map
               (fun id ->
                 match crate_get_item_meta crate id with
                 | Some meta -> Print.name_to_string env meta.name
                 | None -> show_item_id id)
               dropped)];
      {
        opaque_crate with
        declarations =
          Some (List.filter_map (filter_declaration_group keep) declarations);
      }

(** Is an item replaced by a model of the backend library? *)
let item_is_replaced_by_model (crate : crate) (mctx : Charon.NameMatcher.ctx)
    (id : item_id) : bool =
  let open ExtractBuiltin in
  let is_model map (meta : item_meta) = NameMatcherMap.mem mctx meta.name map in
  match id with
  | IdType id ->
      TypeDeclId.Map.find_opt id crate.type_decls
      |> Option.fold ~none:false ~some:(fun (d : type_decl) ->
             is_model (builtin_types_map ()) d.item_meta)
  | IdFun id ->
      FunDeclId.Map.find_opt id crate.fun_decls
      |> Option.fold ~none:false ~some:(fun_is_replaced_by_model crate mctx)
  | IdGlobal id ->
      GlobalDeclId.Map.find_opt id crate.global_decls
      |> Option.fold ~none:false ~some:(fun (d : global_decl) ->
             is_model (builtin_globals_map ()) d.item_meta)
  | IdTraitDecl id ->
      TraitDeclId.Map.find_opt id crate.trait_decls
      |> Option.fold ~none:false ~some:(fun (d : trait_decl) ->
             is_model (builtin_trait_decls_map ()) d.item_meta)
  | IdTraitImpl id ->
      let is_model (d : trait_impl) =
        match TraitDeclId.Map.find_opt d.impl_trait.id crate.trait_decls with
        | None -> false
        | Some decl ->
            Option.is_some
              (NameMatcherMap.find_with_generics_opt mctx decl.item_meta.name
                 d.impl_trait.generics
                 (builtin_trait_impls_map ()))
      in
      TraitImplId.Map.find_opt id crate.trait_impls
      |> Option.fold ~none:false ~some:is_model

let apply_passes (crate : crate) : crate =
  (* Passes that apply to the whole crate *)
  let crate = drop_bodies_replaced_by_models crate in
  let crate = erase_pattern_types crate in
  let crate =
    if !Config.keep_allocator then erase_box_global_allocator crate else crate
  in
  let crate = update_array_default crate in
  let crate = anon_consts_to_calls crate in
  let crate = erase_lifetime_gats crate in
  (* [core::option::Option], which [update_loops] may need *)
  let option_decl = mk_option_decl crate in
  (* Passes that apply to individual function bodies *)
  let function_passes =
    [
      ("fix_closure_lifetimes", fix_closure_lifetimes);
      ("fix_closure_signature_regions", fix_closure_signature_regions);
      ("fix_anon_const_initializers", fix_anon_const_initializers);
      ("erase_body_regions", erase_body_regions);
      ("remove_unreachable", remove_unreachable);
      ("panics_as_failures", panics_as_failures);
      ("expand_three_way_compare", expand_three_way_compare);
      ("fuse_discriminant_switches", fuse_discriminant_switches);
      ("restore_returns", restore_returns);
      ("eliminate_outer_jumps", eliminate_outer_jumps);
      ("update_loop", update_loops option_decl);
      ("remove_useless_joins", remove_useless_joins);
      ( "remove_shallow_borrows_storage_live_dead",
        remove_shallow_borrows_storage_live_dead );
      ("forward_raw_ptr_metadata", forward_raw_ptr_metadata);
      ("decompose_global_accesses", decompose_global_accesses);
      ("refresh_statement_ids", refresh_statement_ids);
    ]
  in
  (* Attempt to apply a pass: if it fails we replace the body by [None] *)
  let apply_function_pass (pass_name : string)
      (pass : crate -> fun_decl -> fun_decl) (f : fun_decl) =
    try
      let f = pass crate f in
      [%ltrace
        let env = Print.crate_to_fmt_env crate in
        "After applying [" ^ pass_name ^ "]:\n"
        ^ Print.fun_decl_to_string env "" " " f];
      f
    with CFailure e ->
      (* The error was already registered, we don't need to register it twice.
         However, we replace the body of the function, and save an error to
         report to the user the fact that we will ignore the function body *)
      let fmt = Print.crate_to_fmt_env crate in
      let name = Print.name_to_string fmt f.item_meta.name in
      [%save_error] f.item_meta.span
        ("Ignoring the body of '" ^ name ^ "' because of previous error");
      let msg =
        Errors.format_error_message_with_file_line e.file e.line e.span e.msg
      in
      { f with body = ErrorBody { span = f.item_meta.span; msg } }
  in
  let fun_decls : fun_decl FunDeclId.Map.t =
    let num_decls = FunDeclId.Map.cardinal crate.fun_decls in
    ProgressBar.with_reporter num_decls "Applied prepasses: " (fun report ->
        FunDeclId.Map.map
          (fun f ->
            [%ltrace
              let env = Print.crate_to_fmt_env crate in
              "Before applying the prepasses:\n"
              ^ Print.fun_decl_to_string env "" " " f];
            let f : fun_decl =
              List.fold_left
                (fun f (name, pass) -> apply_function_pass name pass f)
                f function_passes
            in
            report 1;
            f)
          crate.fun_decls)
  in
  let crate = { crate with fun_decls } in
  let crate = option_decl.add_to_crate crate in
  let crate = strip_unnecessary_target_suffixes crate in
  let crate = filter_marker_traits crate in
  let crate = filter_type_aliases crate in
  let crate = remove_vtables crate in
  let crate = rename_type_vars crate in
  let crate = simplify_trait_calls crate in
  let crate = erase_intrinsic_trait_clauses crate in
  let crate =
    let mctx = Charon.NameMatcher.ctx_from_crate crate in
    SizedClauses.add_sized_clauses (item_is_replaced_by_model crate mctx) crate
  in
  let crate = split_mixed_groups crate in
  [%ltrace "After pre-passes:\n" ^ Print.crate_to_string crate ^ "\n"];
  crate
