(** Disabling builtin definitions: the [-no-builtin] option.

    By default, Aeneas maps every item whose name matches an entry of its
    builtin tables (types, functions, globals, trait declarations and trait
    implementations; see {!ExtractBuiltin}) to a hand-written model of the
    backend library, even when the crate contains the item's body. A
    [-no-builtin FILTER] option removes the entries that [FILTER] selects from
    every table, so the matching items are translated like any other item: from
    their body if they have one, and as opaque definitions otherwise.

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

    The filters are applied when the tables are built, so all the places which
    consult a table see the same result. *)

open Charon.NameMatcher

let log = Logging.builtin_log

type filter = {
  text : string;  (** The filter as the user wrote it *)
  prefix : pattern;
  subtree : bool;  (** [true] if the filter ends with [::*] *)
}

let subtree_suffix = "::*"

let parse_filter (text : string) : filter =
  let s = String.trim text in
  let n = String.length s and k = String.length subtree_suffix in
  let subtree = n > k && String.sub s (n - k) k = subtree_suffix in
  let body = if subtree then String.sub s 0 (n - k) else s in
  let prefix =
    try parse_pattern body
    with _ -> raise (Failure ("-no-builtin: invalid name pattern: " ^ text))
  in
  { text; prefix; subtree }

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
      List.map parse_filter (List.rev !Config.no_builtin_filters))

(** The number of entries that each filter removed, to warn about filters which
    select nothing (typically a typo). *)
let hits : (string, int) Hashtbl.t = Hashtbl.create 8

let is_disabled (pat : pattern) : bool =
  match List.filter (fun f -> filter_selects f pat) (filters ()) with
  | [] -> false
  | fl ->
      List.iter
        (fun f ->
          let n = Option.value ~default:0 (Hashtbl.find_opt hits f.text) in
          Hashtbl.replace hits f.text (n + 1))
        fl;
      true

(** Remove the entries selected by the [-no-builtin] filters from a builtin
    table. [kind] is used for logging. *)
let filter_table (kind : string) (pattern_of : 'a -> pattern) (ls : 'a list) :
    'a list =
  if filters () = [] then ls
  else
    let kept = List.filter (fun x -> not (is_disabled (pattern_of x))) ls in
    log#linfo
      (lazy
        (Printf.sprintf "-no-builtin: removed %d of %d builtin %s"
           (List.length ls - List.length kept)
           (List.length ls) kind));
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
      if not (Hashtbl.mem hits f.text) then
        log#lwarning
          (lazy
            ("-no-builtin " ^ f.text
           ^ ": this filter selects no builtin definition")))
    (filters ())
