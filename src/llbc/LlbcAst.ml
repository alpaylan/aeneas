open Types
open Values
include Charon.LlbcAst

module FunOrMethodId = struct
  type id = Fun of FunDeclId.id | Method of TraitDeclId.id * TraitMethodId.id
  [@@deriving show, ord]

  type t = id

  let compare = compare_id
  let to_string = show_id
  let pp_t = pp_id
  let show_t = show_id
  let of_regular_fun_decl_id (id : FunDeclId.id) : id = Fun id

  let of_trait_method (trait_ref : trait_ref) (method_id : TraitMethodId.id) :
      id =
    Method (trait_ref.trait_decl_ref.id, method_id)

  module Ord : Collections.OrderedType with type t = id = struct
    type t = id

    let compare = compare_id
    let to_string = show_id
    let pp_t = pp_id
    let show_t = show_id
  end

  module Map = Collections.MakeMap (Ord)
  module Set = Collections.MakeSet (Ord)
end

type bound_fun_sig = Charon.TypesUtils.bound_fun_sig
type abs_region_group = (region, AbsId.id) g_region_group [@@deriving show]
type abs_region_groups = abs_region_group list [@@deriving show]

(** A function signature, after instantiation *)
type inst_fun_sig = {
  regions_hierarchy : region_groups;
      (** **WARNING**: the region ids in those groups should have been
          substituted with fresh regions. *)
  abs_regions_hierarchy : abs_region_groups;
  trait_type_constraints : trait_type_constraint region_binder list;
  inputs : rty list;
  output : rty;
}
[@@deriving show]

(** The error a failed assertion raises in the translation.

    Rust's built-in checks panic through dedicated entry points
    ([panic_bounds_check], [panic_const_add_overflow], ...), and the translated
    code fails with the matching error, as the models of the operations that
    perform the same checks do (e.g., [Array.index_usize] fails with
    [arrayOutOfBounds], [UScalar.div] with [divisionByZero]). Asserts without a
    check kind come from [assert!] or a reconstructed [if c { panic!(..) }] and
    fail with [assertionFailure]. *)
type assert_error =
  | AssertionFailure
  | ArrayOutOfBounds
  | IntegerOverflow
  | DivisionByZero
  | AssertPanic
      (** A built-in check for which there is no dedicated error: a plain panic.
      *)
[@@deriving show, ord]

let all_assert_errors : assert_error list =
  (* The match makes the compiler flag a constructor missing from the list *)
  let _ = function
    | AssertionFailure
    | ArrayOutOfBounds
    | IntegerOverflow
    | DivisionByZero
    | AssertPanic -> ()
  in
  [
    AssertionFailure;
    ArrayOutOfBounds;
    IntegerOverflow;
    DivisionByZero;
    AssertPanic;
  ]

(** The error raised by an assert of the given Charon check kind. Every kind is
    listed: a new kind added to Charon must be mapped here. *)
let assert_error_of_check_kind (kind : builtin_assert_kind option) :
    assert_error =
  match kind with
  | None -> AssertionFailure
  | Some (BoundsCheck _) -> ArrayOutOfBounds
  | Some (Overflow _ | OverflowNeg _) -> IntegerOverflow
  (* Aeneas uses [divisionByZero] for the remainder too ([UScalar.rem]) *)
  | Some (DivisionByZero _ | RemainderByZero _) -> DivisionByZero
  (* No dedicated error: Rust panics through [panic_misaligned_pointer_dereference],
     [panic_null_pointer_dereference], [panic_invalid_enum_construction] or a
     coroutine-resumption panic. These checks guard raw pointers, transmutes and
     coroutines, which Aeneas does not translate today. *)
  | Some
      ( MisalignedPointerDereference _
      | NullPointerDereference
      | NullReferenceCreated
      | InvalidEnumConstruction _
      | ResumedAfterReturn
      | ResumedAfterPanic
      | ResumedAfterDrop ) -> AssertPanic
