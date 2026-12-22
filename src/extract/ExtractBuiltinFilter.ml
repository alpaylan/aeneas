(** Disabling builtin definitions: the [-no-builtin] and [-builtin] options.

    By default, Aeneas maps every item whose name matches an entry of its
    builtin tables (types, functions, globals, trait declarations and trait
    implementations; see {!ExtractBuiltin}) to a hand-written model of the
    backend library, even when the crate contains the item's body. A
    [-no-builtin FILTER] option removes the entries that [FILTER] selects from
    every table, so the matching items are translated like any other item: from
    their body if they have one, and as opaque definitions otherwise. A
    [-builtin FILTER] option puts back the entries that [FILTER] selects among
    those removed by the filters before it: for each entry, the last filter
    which selects it decides. For instance
    [-no-builtin core::* -builtin core::mem::replace] translates [core] from its
    source except [core::mem::replace].

    A filter is a name pattern ({!Charon.NameMatcher}), optionally followed by
    [::*]:
    - [PATTERN] selects the entries whose pattern is [PATTERN];
    - [PATTERN::*] selects the entries whose pattern starts with [PATTERN]. For
      instance [core::*] selects every entry of the crate [core], and
      [core::num::*] the integer methods.

    Omitted generic arguments match any generic arguments: [core::clone::Clone]
    selects the trait declaration [core::clone::Clone] and the builtin
    implementations [core::clone::Clone<u32>], ... A wildcard [_] matches any
    path element.

    The models depend on each other: a model is written in terms of the models
    of the items its interface mentions. The model of [f32::classify] returns
    the model of [core::num::FpCategory]; once a filter removes that model, the
    crate's translation of [FpCategory] and the type the model of [classify]
    returns disagree. So the removed entries remove, in turn, the entries whose
    item mentions one of their items in its interface, until nothing changes:
    the filters are closed under the dependencies of the models (see
    {!ExtractBuiltin.close_filters_over_crate}, which computes the closure on
    the crate). An item whose entry is removed this way is translated like the
    items the filters select. A [-builtin] filter which selects the removed
    entry keeps it, and the entries which depend on it with it:
    [-no-builtin core::num::* -builtin core::num::FpCategory] keeps the models
    of [FpCategory] and [f32::classify].

    The trait [core::marker::Sized] always keeps its model, with its
    implementations: the compiler implements it, so there is no source to
    translate instead, and it is Aeneas which introduces the references to it
    (see {!SizedClauses}).

    The filters and their closure are applied when the tables are built, so all
    the places which consult a table see the same result. *)

open Charon.NameMatcher

let log = Logging.builtin_log

(** The builtin tables *)
type table = Globals | Types | TraitDecls | TraitImpls | Funs

let table_name (t : table) : string =
  match t with
  | Globals -> "globals"
  | Types -> "types"
  | TraitDecls -> "trait declarations"
  | TraitImpls -> "trait implementations"
  | Funs -> "functions"

type filter = {
  text : string;  (** The filter as the user wrote it *)
  disable : bool;  (** [true] for [-no-builtin], [false] for [-builtin] *)
  prefix : pattern;
  subtree : bool;  (** [true] if the filter ends with [::*] *)
}

let subtree_suffix = "::*"

let option_name (disable : bool) : string =
  if disable then "-no-builtin" else "-builtin"

let parse_filter ((text, disable) : string * bool) : filter =
  let s = String.trim text in
  let n = String.length s and k = String.length subtree_suffix in
  let subtree = n > k && String.sub s (n - k) k = subtree_suffix in
  let body = if subtree then String.sub s 0 (n - k) else s in
  let prefix =
    try parse_pattern body
    with _ ->
      raise (Failure (option_name disable ^ ": invalid name pattern: " ^ text))
  in
  { text; disable; prefix; subtree }

(** Does an element of a filter select an element of a builtin pattern? *)
let elem_selects (f : pattern_elem) (e : pattern_elem) : bool =
  match (f, e) with
  | PIdent (id, d, []), PIdent (id', d', _) -> id = id' && d = d'
  | _ -> pattern_elem_convertible { equiv = false } f e

let rec selects (subtree : bool) (f : pattern) (e : pattern) : bool =
  match (f, e) with
  | [], [] -> true
  | [], _ :: _ -> subtree
  | _ :: _, [] -> false
  | fe :: f, ee :: e -> elem_selects fe ee && selects subtree f e

let filter_selects (f : filter) (pat : pattern) : bool =
  selects f.subtree f.prefix pat

(** The filters given on the command line. Parsed on first use, that is after
    the command line has been read. *)
let filters : unit -> filter list =
  ExtractBuiltinCore.mk_memoized (fun () ->
      List.map parse_filter (List.rev !Config.builtin_filters))

(** The filters which selected at least one entry, by option and text, to warn
    about filters which select nothing (typically a typo). *)
let hits : (string * bool, unit) Hashtbl.t = Hashtbl.create 8

(** The entries that no filter selects: the trait [Sized] and its
    implementations (see the comments at the top of this file). *)
let is_always_kept : pattern -> bool =
  selects false (parse_pattern "core::marker::Sized")

(** Is a builtin entry removed? The last filter which selects it decides; an
    entry that no filter selects is kept. *)
let is_disabled (pat : pattern) : bool =
  let selecting =
    if is_always_kept pat then []
    else List.filter (fun f -> filter_selects f pat) (filters ())
  in
  List.iter (fun f -> Hashtbl.replace hits (f.text, f.disable) ()) selecting;
  match List.rev selecting with
  | [] -> false
  | last :: _ -> last.disable

(** The entries removed because they depend on a removed entry, by table (see
    the closure, at the top of this file). Filled by
    {!ExtractBuiltin.close_filters_over_crate} before the tables are built. *)
let dependents : (table * pattern, unit) Hashtbl.t = Hashtbl.create 8

(** Set when the first table is built: the closure must be complete by then *)
let tables_built = ref false

let is_dependent (t : table) (pat : pattern) : bool =
  Hashtbl.mem dependents (t, pat)

(** Record that the entry [pat] of [t] is removed because its item mentions
    [cause], the pattern of a removed entry. If a [-builtin] filter selects
    [pat], the user asked to keep it: warn that it is removed anyway. *)
let add_dependent (t : table) (pat : pattern) ~(cause : pattern) : unit =
  [%sanity_check_opt_span] None (not !tables_built);
  if not (is_dependent t pat) then begin
    Hashtbl.replace dependents (t, pat) ();
    let kept_by =
      List.filter
        (fun f -> (not f.disable) && filter_selects f pat)
        (filters ())
    in
    let c : print_config = { tgt = TkPattern } in
    let pat = pattern_to_string c pat and cause = pattern_to_string c cause in
    match List.rev kept_by with
    | [] ->
        log#linfo
          (lazy
            (Printf.sprintf
               "builtin filters: the builtin [%s] is removed too: it mentions \
                [%s], whose builtin is removed"
               pat cause))
    | f :: _ ->
        log#lwarning
          (lazy
            (Printf.sprintf
               "-builtin %s: the builtin [%s] is removed anyway: it mentions \
                [%s], whose builtin is removed (add -builtin %s to keep both)"
               f.text pat cause cause))
  end

(** Is a builtin entry removed, by a filter or because it depends on a removed
    entry? *)
let is_removed (t : table) (pat : pattern) : bool =
  is_disabled pat || is_dependent t pat

(** Remove from a builtin table the entries that the filters disable and the
    entries which depend on them. *)
let filter_table (t : table) (pattern_of : 'a -> pattern) (ls : 'a list) :
    'a list =
  tables_built := true;
  if filters () = [] then ls
  else
    let kept = List.filter (fun x -> not (is_removed t (pattern_of x))) ls in
    let num_dependents =
      List.length (List.filter (fun x -> is_dependent t (pattern_of x)) ls)
    in
    log#linfo
      (lazy
        (Printf.sprintf
           "builtin filters: removed %d of %d builtin %s (%d of them because \
            they depend on a removed builtin)"
           (List.length ls - List.length kept)
           (List.length ls) (table_name t) num_dependents));
    kept

(** Check that every filter parses. *)
let check_filters () : (unit, string) result =
  try
    ignore (filters ());
    Ok ()
  with Failure msg -> Error msg

(** Warn about the filters which removed no entry. Call after the builtin tables
    have been built. *)
let warn_unused_filters () : unit =
  List.iter
    (fun f ->
      if not (Hashtbl.mem hits (f.text, f.disable)) then
        log#lwarning
          (lazy
            (option_name f.disable ^ " " ^ f.text
           ^ ": this filter selects no builtin definition")))
    (filters ())
