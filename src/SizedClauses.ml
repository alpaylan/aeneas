(** A pre-pass which gives the generic definitions the sizes of their type
    parameters, so that [size_of::<T>()] can be translated.

    # The problem

    The type parameters of a definition are translated to arbitrary types of the
    backend, and a type of the backend doesn't determine the size of the Rust
    type it models: [u8], [&u8] and [Box<u8>] are all translated to [U8]. So
    [size_of] can not be a function of the translated type.

    In Rust, the size comes with the bound [T: Sized], which every type
    parameter has by default. Charon hides these bounds ([--hide-marker-traits],
    which its preset for Aeneas sets), as nearly all of them carry nothing the
    translation needs. This pass puts back those which do:
    {@rust[
      fn size<T>() -> usize { size_of::<T>() }
      fn second<T, U>(x: T) -> usize { size::<U>() }
      fn main() { second::<bool, u16>(true); }

        ~~>

      fn size<T>() -> usize where T: Sized { size_of::<T>[T: Sized]() }
      fn second<T, U>(x: T) -> usize where U: Sized { size::<U>[U: Sized]() }
      fn main() { second::<bool, u16>[impl Sized for u16](true); }
    ]}
    The rest of the translation handles them like any other trait clause: the
    generic definitions take the size as an argument, and it is chosen where the
    Rust type is known.

    # The clauses

    We compute the type parameters whose size each definition needs, as the
    least solution of: a definition which refers to another one (it calls a
    function, uses a constant, a trait implementation, ...) and instantiates
    with its own parameter [T] a parameter whose size the other one needs, needs
    the size of [T]. The needs start from [size_of] itself and from the constant
    [size_of::<T>()].

    The methods of a trait have the same clauses in all its implementations, so
    the needs of an implementation on the type parameters *of the method* are
    needs of the method of the trait, and then of its callers. Its needs on the
    type parameters of the [impl] block stay with the block: the size is part of
    the implementation.

    # The sizes

    The backend library has a model of the trait [core::marker::Sized], which
    holds the size, and an implementation for each type whose size the Rust
    language fixes and which the library supports: these models decide which
    sizes are known, and this pass has no table of its own. The size of any
    other type (the layout of a struct or an enum is up to the compiler, for
    instance) is an error at the place which needs it.

    The pass does nothing if the backend library has no model of [Sized]. *)

open Types
open TypesUtils
open LlbcAst
open LlbcAstUtils

let log = Logging.pre_passes_log

(** What can take [Sized] clauses: an item, or the method of a trait (its
    clauses are in the binders of the method, in the trait and in its
    implementations). *)
type owner = Item of item_id | Method of trait_decl_id * trait_method_id

(** A binder which can take clauses, with its parameters before we add them. *)
type scope = { owner : owner; generics : generic_params }

(** The binders in scope; [None] for those which can not take clauses. *)
type env = {
  item : scope option;  (** The parameters of the item *)
  binders : scope option list;  (** The other binders, the innermost first *)
}

type state = {
  crate : crate;  (** The original crate *)
  mctx : Charon.NameMatcher.ctx;
  is_model : item_id -> bool;
      (** Is the item replaced by a model of the backend library? Its interface
          is then fixed. *)
  sized_id : trait_decl_id;
  fresh_impl_id : unit -> trait_impl_id;
  needs : (owner, TypeVarId.Set.t) Hashtbl.t;
      (** The parameters whose size each owner needs *)
  mutable changed : bool;  (** Did [needs] change? *)
  mutable impls : (ty * trait_impl_id) list;
      (** The implementations of [Sized] used so far *)
}

(** {1 The trait [Sized] and its models} *)

(** [Sized] has no constant in Rust, where the size is known to the compiler
    only: we declare the one that its model has. *)
let size_const_name = "SIZE"

let size_const_id = AssocConstId.zero
let mk_ident (id : string) : path_elem = PeIdent (id, Disambiguator.zero)
let marker_module : name = List.map mk_ident [ "core"; "marker" ]
let sized_name : name = marker_module @ [ mk_ident "Sized" ]

(** The functions which return the size of their type parameter. *)
let size_of_patterns =
  List.map NameMatcher.parse_pattern
    [ "core::mem::size_of"; "core::intrinsics::size_of" ]

let sized_is_modelled (mctx : Charon.NameMatcher.ctx) : bool =
  ExtractBuiltin.NameMatcherMap.mem mctx sized_name
    (ExtractBuiltin.builtin_trait_decls_map ())

(** Is a method absent from the model of its trait? The implementations of the
    trait then have no field for it, and don't use it. *)
let method_has_no_field (st : state) (trait_id : trait_decl_id)
    (method_id : trait_method_id) : bool =
  let find_model (d : trait_decl) =
    ExtractBuiltin.NameMatcherMap.find_opt st.mctx d.item_meta.name
      (ExtractBuiltin.builtin_trait_decls_map ())
  in
  let trait_decl = TraitDeclId.Map.find_opt trait_id st.crate.trait_decls in
  match Option.bind trait_decl find_model with
  | None -> false
  | Some model ->
      let name = Charon.GAstUtils.get_method_name st.crate trait_id method_id in
      not (List.mem_assoc name model.methods)

let generics_of_type (ty : ty) : generic_args =
  { empty_generic_args with types = [ ty ] }

(** The implementation of [Sized] that the backend library has for a type.

    We only look for the types which are not built from other types (the scalars
    and [()]): an implementation for [[T; N]], for instance, would itself need
    the size of [T]. *)
let find_sized_impl (st : state) (ty : ty) : trait_impl_id option =
  let is_primitive =
    match ty with
    | TScalar _ -> true
    | _ -> ty_is_unit ty
  in
  let is_modelled () =
    Option.is_some
      (ExtractBuiltin.NameMatcherMap.find_with_generics_opt st.mctx sized_name
         (generics_of_type ty)
         (ExtractBuiltin.builtin_trait_impls_map ()))
  in
  match List.assoc_opt ty st.impls with
  | Some id -> Some id
  | None when is_primitive && is_modelled () ->
      let id = st.fresh_impl_id () in
      st.impls <- (ty, id) :: st.impls;
      Some id
  | None -> None

(** {1 The clauses and their proofs} *)

let get_needs (st : state) (owner : owner) : TypeVarId.Set.t =
  Option.value (Hashtbl.find_opt st.needs owner) ~default:TypeVarId.Set.empty

let add_need (st : state) (owner : owner) (var : type_var_id) : unit =
  let needs = get_needs st owner in
  if not (TypeVarId.Set.mem var needs) then begin
    Hashtbl.replace st.needs owner (TypeVarId.Set.add var needs);
    st.changed <- true
  end

(** The clause which gives the size of [var]: the new clauses follow those that
    the owner already has, in the order of the type parameters. *)
let clause_id_of_var (st : state) (scope : scope) (var : type_var_id) :
    trait_clause_id =
  let next_id id (c : trait_param) =
    max id (TraitClauseId.to_int c.clause_id + 1)
  in
  let first_clause = List.fold_left next_id 0 scope.generics.trait_clauses in
  let before, _, _ = TypeVarId.Set.split var (get_needs st scope.owner) in
  TraitClauseId.of_int (first_clause + TypeVarId.Set.cardinal before)

(** The parameters of an owner, with the clauses it needs. [mk_var] refers to a
    parameter from the inside of a clause. *)
let add_clauses (st : state) (scope : scope)
    (mk_var : type_var_id -> type_var_id de_bruijn_var) : generic_params =
  let mk_clause (var : type_var_id) : trait_param =
    let trait : trait_decl_ref =
      { id = st.sized_id; generics = generics_of_type (TVar (mk_var var)) }
    in
    {
      clause_id = clause_id_of_var st scope var;
      span = None;
      origin = WhereClauseOnFn;
      trait = { binder_regions = []; outlives = []; binder_value = trait };
    }
  in
  let needs = TypeVarId.Set.elements (get_needs st scope.owner) in
  let trait_clauses = scope.generics.trait_clauses @ List.map mk_clause needs in
  { scope.generics with trait_clauses }

(** The proof that a type is [Sized]: the clause of a type parameter (we record
    that it is needed), or an implementation of the backend library. The other
    types have none: the translation fails where it finds the [UnknownTrait]. *)
let prove_sized (st : state) (env : env) (ty : ty) : trait_ref =
  let unknown (why : string) : trait_ref_kind =
    let generics_of =
      Option.fold ~none:empty_generic_params ~some:(fun scope -> scope.generics)
    in
    let fmt_env : Print.fmt_env =
      {
        crate = st.crate;
        generics = List.map generics_of (env.binders @ [ env.item ]);
        locals = [];
      }
    in
    UnknownTrait
      ("'"
      ^ Print.ty_to_string fmt_env ty
      ^ ": Sized'. This size is needed by 'size_of', here or in a definition \
         which is used here, but it is not known: " ^ why)
  in
  let clause (scope : scope option)
      (mk_var : trait_clause_id -> trait_clause_id de_bruijn_var)
      (var : type_var_id) : trait_ref_kind =
    match scope with
    | Some scope ->
        add_need st scope.owner var;
        Clause (mk_var (clause_id_of_var st scope var), { regions = [] })
    | None ->
        unknown
          "the definition can't take the size of this type parameter as an \
           argument (it is the declaration of a type or of a trait, or a \
           method of a trait which has a model in the backend library)"
  in
  let kind =
    match ty with
    | TVar (Free var) -> clause env.item (fun id -> Free id) var
    | TVar (Bound (depth, var)) ->
        let scope = Option.join (List.nth_opt env.binders depth) in
        clause scope (fun id -> Bound (depth, id)) var
    | _ -> (
        match find_sized_impl st ty with
        | Some id -> TraitImpl { id; generics = empty_generic_args }
        | None ->
            unknown
              "the backend library only gives the sizes of the scalars and of \
               '()' (the layout of a struct or of an enum, for instance, is up \
               to the Rust compiler)")
  in
  {
    kind;
    trait_decl_ref = { id = st.sized_id; generics = generics_of_type ty };
  }

let under_binder (scope : scope option) (env : env) : env =
  { env with binders = scope :: env.binders }

(** Add the proofs that an owner needs to the arguments which instantiate its
    parameters. *)
let add_proofs (st : state) (env : env) (owner : owner) (args : generic_args) :
    generic_args =
  let needs = get_needs st owner in
  let prove (ty : ty) : poly_trait_ref =
    let ty = Charon.Substitute.st_shift_visitor#visit_ty 1 ty in
    {
      binder_regions = [];
      outlives = [];
      binder_value = prove_sized st (under_binder None env) ty;
    }
  in
  let needed_args =
    List.filteri
      (fun i _ -> TypeVarId.Set.mem (TypeVarId.of_int i) needs)
      args.types
  in
  { args with trait_refs = args.trait_refs @ List.map prove needed_args }

(** {1 The items} *)

(** Add the clauses to the items, and their proofs to the references. *)
let mk_visitor (st : state) =
  object (self)
    inherit [_] map_crate as super

    (* {2 The references to other items} *)

    method! visit_fn_ptr env (f : fn_ptr) =
      let f = super#visit_fn_ptr env f in
      let owner =
        match f.kind with
        | Fun id -> Item (IdFun id)
        | TraitMethod (trait_ref, method_id) ->
            Method (trait_ref.trait_decl_ref.id, method_id)
      in
      { f with generics = add_proofs st env owner f.generics }

    method! visit_fun_decl_ref env (r : fun_decl_ref) =
      let r = super#visit_fun_decl_ref env r in
      { r with generics = add_proofs st env (Item (IdFun r.id)) r.generics }

    method! visit_global_decl_ref env (r : global_decl_ref) =
      let r = super#visit_global_decl_ref env r in
      { r with generics = add_proofs st env (Item (IdGlobal r.id)) r.generics }

    method! visit_trait_impl_ref env (r : trait_impl_ref) =
      let r = super#visit_trait_impl_ref env r in
      {
        r with
        generics = add_proofs st env (Item (IdTraitImpl r.id)) r.generics;
      }

    method! visit_CSizeOf env ty =
      CTraitConst (prove_sized st env ty, size_const_id)

    (* {2 The binders} *)

    method! visit_region_binder visit_value env b =
      super#visit_region_binder visit_value (under_binder None env) b

    method! visit_binder visit_value env b =
      super#visit_binder visit_value (under_binder None env) b

    (** The binder of a method, in a trait or in one of its implementations. *)
    method private visit_method_binder :
        'a.
        (env -> 'a -> 'a) ->
        env ->
        trait_decl_id ->
        trait_method_id ->
        'a binder ->
        'a binder =
      fun visit_value env trait_id method_id b ->
        let scope =
          { owner = Method (trait_id, method_id); generics = b.binder_params }
        in
        let can_take_clauses = not (st.is_model (IdTraitDecl trait_id)) in
        let env =
          under_binder (if can_take_clauses then Some scope else None) env
        in
        (* The order matters: we find the clauses that the value needs, then we
           add them *)
        let binder_value = visit_value env b.binder_value in
        let binder_params = add_clauses st scope (fun var -> Bound (1, var)) in
        { binder_params; binder_value }

    (* {2 The items}

       We don't visit the contents of those that a model replaces, as they are
       not translated. We still add the clauses to their parameters: [size_of]
       itself is such an item. *)

    method! visit_fun_decl env (f : fun_decl) =
      let id = IdFun f.def_id in
      let scope = { owner = Item id; generics = f.generics } in
      let f =
        if st.is_model id then f
        else super#visit_fun_decl { env with item = Some scope } f
      in
      { f with generics = add_clauses st scope (fun var -> Free var) }

    method! visit_global_decl env (g : global_decl) =
      let id = IdGlobal g.def_id in
      let scope = { owner = Item id; generics = g.generics } in
      let g =
        if st.is_model id then g
        else super#visit_global_decl { env with item = Some scope } g
      in
      { g with generics = add_clauses st scope (fun var -> Free var) }

    method! visit_trait_impl env (d : trait_impl) =
      let id = IdTraitImpl d.def_id in
      if st.is_model id then d
      else
        let scope = { owner = Item id; generics = d.generics } in
        let env = { env with item = Some scope } in
        let trait_id = d.impl_trait.id in
        let methods =
          TraitMethodId.Map.mapi
            (fun id m ->
              if method_has_no_field st trait_id id then m
              else
                self#visit_method_binder self#visit_fun_decl_ref env trait_id id
                  m)
            d.methods
        in
        let d =
          super#visit_trait_impl env
            { d with methods = TraitMethodId.Map.empty }
        in
        {
          d with
          methods;
          generics = add_clauses st scope (fun var -> Free var);
        }

    method! visit_trait_decl env (d : trait_decl) =
      let methods =
        TraitMethodId.Map.mapi
          (self#visit_method_binder self#visit_trait_method env d.def_id)
          d.methods
      in
      let d =
        super#visit_trait_decl env { d with methods = TraitMethodId.Map.empty }
      in
      { d with methods }

    (* {2 What we don't visit} *)

    (* The names are only printed *)
    method! visit_item_meta _ meta = meta

    (* The layouts are not translated *)
    method! visit_target_layouts _ layouts = layouts

    (* The origin of an item is a back-reference: the item doesn't use it *)
    method! visit_fun_source _ src = src
    method! visit_global_source _ src = src

    (* The declaration of a trait only records which definitions are the default
       ones: it is the implementations which instantiate them, and they know the
       size of [Self] *)
    method! visit_trait_method env (m : trait_method) =
      { m with signature = self#visit_fun_sig env m.signature }

    method! visit_trait_assoc_const env (c : trait_assoc_const) =
      { c with ty = self#visit_ty env c.ty }
  end

(** Compute the needs, and update the declared items for them.

    We update the original items until this doesn't change the needs any more:
    the last update was then made with the solution. This terminates, as we only
    add needs and there are finitely many type parameters. *)
let rec update_items (st : state) (is_declared : item_id -> bool) : crate =
  st.changed <- false;
  let visitor = mk_visitor st in
  let update to_id visit decl =
    if is_declared (to_id decl) then visit { item = None; binders = [] } decl
    else decl
  in
  let crate =
    {
      st.crate with
      type_decls =
        TypeDeclId.Map.map
          (update
             (fun (d : type_decl) -> IdType d.def_id)
             visitor#visit_type_decl)
          st.crate.type_decls;
      fun_decls =
        FunDeclId.Map.map
          (update (fun (f : fun_decl) -> IdFun f.def_id) visitor#visit_fun_decl)
          st.crate.fun_decls;
      global_decls =
        GlobalDeclId.Map.map
          (update
             (fun (g : global_decl) -> IdGlobal g.def_id)
             visitor#visit_global_decl)
          st.crate.global_decls;
      trait_decls =
        TraitDeclId.Map.map
          (update
             (fun (d : trait_decl) -> IdTraitDecl d.def_id)
             visitor#visit_trait_decl)
          st.crate.trait_decls;
      trait_impls =
        TraitImplId.Map.map
          (update
             (fun (d : trait_impl) -> IdTraitImpl d.def_id)
             visitor#visit_trait_impl)
          st.crate.trait_impls;
    }
  in
  if st.changed then update_items st is_declared else crate

(** {1 The declarations of [Sized] and of its implementations} *)

(** The metadata of the declarations we add: they have no source. *)
let mk_item_meta (name : name) : item_meta =
  let file : Meta.file =
    { name = NotReal "sized_clauses"; crate_name = "core"; contents = None }
  in
  let loc : Meta.loc = { line = 0; col = 0 } in
  {
    name;
    span =
      {
        data = { file; beg_loc = loc; end_loc = loc };
        generated_from_span = None;
      };
    source_text = None;
    attr_info =
      {
        attributes = [];
        inline = None;
        rename = None;
        public = true;
        exported = true;
      };
    is_local = false;
    started_from = false;
    is_extern = false;
    opacity = Transparent;
    lang_item = None;
    diagnostic_item = None;
    has_errors = false;
  }

(** [trait Sized { const SIZE: usize; }] *)
let mk_sized_decl (st : state) : trait_decl =
  let item_meta = mk_item_meta sized_name in
  let size_const : trait_assoc_const =
    {
      name = size_const_name;
      attr_info = item_meta.attr_info;
      ty = TScalar (TInteger (Unsigned Usize));
      default = None;
    }
  in
  {
    def_id = st.sized_id;
    item_meta;
    src = NormalTraitDecl;
    is_unsafe = false;
    is_auto = false;
    impl_restriction = Unrestricted;
    generics =
      {
        empty_generic_params with
        types =
          [ { index = TypeVarId.zero; name = "Self"; variance = Invariant } ];
      };
    implied_clauses = [];
    consts = AssocConstId.Map.singleton size_const_id size_const;
    types = AssocTypeId.Map.empty;
    methods = TraitMethodId.Map.empty;
    vtable = None;
  }

(** [impl Sized for ty]. The model gives the value of the constant. *)
let mk_sized_impl (st : state) (ty : ty) (def_id : trait_impl_id) : trait_impl =
  {
    def_id;
    item_meta = mk_item_meta (marker_module @ [ PeImpl (ImplElemTrait def_id) ]);
    src = BuiltinTraitImpl;
    impl_trait = { id = st.sized_id; generics = generics_of_type ty };
    is_negative = false;
    is_unsafe = false;
    generics = empty_generic_params;
    implied_trait_refs = [];
    consts = AssocConstId.Map.empty;
    types = AssocTypeId.Map.empty;
    methods = TraitMethodId.Map.empty;
    vtable = NotDynCompatible;
  }

let declare_sized (st : state) (crate : crate) : crate =
  let decl = mk_sized_decl st in
  let impls = List.rev_map (fun (ty, id) -> mk_sized_impl st ty id) st.impls in
  let groups =
    TraitDeclGroup (NonRecGroup decl.def_id)
    :: List.map
         (fun (d : trait_impl) -> TraitImplGroup (NonRecGroup d.def_id))
         impls
  in
  {
    crate with
    declarations = Option.map (fun decls -> groups @ decls) crate.declarations;
    trait_decls =
      TraitDeclId.Map.of_seq
        (Seq.cons (decl.def_id, decl)
           (TraitDeclId.Map.to_seq crate.trait_decls));
    trait_impls =
      TraitImplId.Map.of_seq
        (Seq.append
           (List.to_seq
              (List.map (fun (d : trait_impl) -> (d.def_id, d)) impls))
           (TraitImplId.Map.to_seq crate.trait_impls));
    assoc_item_names =
      TraitDeclId.Map.of_seq
        (Seq.cons
           ( decl.def_id,
             ({ types = []; methods = []; consts = [ size_const_name ] }
               : assoc_item_names) )
           (TraitDeclId.Map.to_seq crate.assoc_item_names));
  }

(** {1 The pass} *)

(** Add the [Sized] clauses which [size_of] needs to a crate; [is_model] tells
    which items are replaced by models of the backend library. *)
let add_sized_clauses (is_model : item_id -> bool) (crate : crate) : crate =
  let mctx = Charon.NameMatcher.ctx_from_crate crate in
  match crate.declarations with
  | Some declarations when sized_is_modelled mctx ->
      (* The first ids that the crate doesn't use *)
      let sized_id =
        TraitDeclId.Map.fold
          (fun id _ next -> TraitDeclId.max (TraitDeclId.incr id) next)
          crate.trait_decls TraitDeclId.zero
      in
      let _, fresh_impl_id =
        TraitImplId.mk_stateful_generator_starting_at_id
          (TraitImplId.Map.fold
             (fun id _ next -> TraitImplId.max (TraitImplId.incr id) next)
             crate.trait_impls TraitImplId.zero)
      in
      let st =
        {
          crate;
          mctx;
          is_model;
          sized_id;
          fresh_impl_id;
          needs = Hashtbl.create 64;
          changed = false;
          impls = [];
        }
      in
      let returns_size (f : fun_decl) =
        (not (has_body f.body))
        && List.exists
             (fun pat -> ExtractName.match_name crate pat f.item_meta.name)
             size_of_patterns
      in
      FunDeclId.Map.iter
        (fun id f ->
          if returns_size f then add_need st (Item (IdFun id)) TypeVarId.zero)
        crate.fun_decls;
      let declared =
        Meta.AnyDeclIdSet.of_list
          (List.concat_map Charon.GAstUtils.declaration_group_to_list
             declarations)
      in
      let crate =
        update_items st (fun id -> Meta.AnyDeclIdSet.mem id declared)
      in
      [%ldebug
        Printf.sprintf "%d definitions take the size of a type parameter"
          (Hashtbl.length st.needs)];
      declare_sized st crate
  | _ -> crate
