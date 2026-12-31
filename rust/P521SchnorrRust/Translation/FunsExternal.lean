/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import Aeneas
public import P521SchnorrRust.Translation.TableBytes
public import P521SchnorrRust.Translation.Types
@[expose] public section
open Aeneas Aeneas.Std Result

/-!
# What the translation leaves out

Three functions of the Rust standard library, defined here from their documentation, and the bytes of the table
that the crate includes from a file. This is an assumption of the proofs, written in ASSUMPTIONS.md, and not a
fact that the machine checked.
-/

/-- `core::hint::black_box`: "an identity function that hints to the compiler to be maximally
pessimistic about what `black_box` could do". It returns its argument. -/
@[rust_fun "core::hint::black_box"]
def core.hint.black_box {T : Type _} (value : T) : Result T := ok value

/-- `u64::wrapping_neg`: the opposite modulo 2^64. -/
@[rust_fun "core::num::{u64}::wrapping_neg"]
def core.num.U64.wrapping_neg (value : Std.U64) : Result Std.U64 := ok ⟨-value.bv⟩

/-- `i16::unsigned_abs`: "computes the absolute value of `self` without any wrapping or panicking". -/
@[rust_fun "core::num::{i16}::unsigned_abs"]
def core.num.I16.unsigned_abs (value : Std.I16) : Result Std.U16 := ok ⟨BitVec.ofNat 16 value.val.natAbs⟩

namespace bitcoin2050_p521_schnorr

/-- The 66 bytes of a coordinate, the first one weighing the most. -/
def tables.coordinateBytes (coordinate : Nat) : List Std.U8 :=
  (List.range 66).reverse.map fun position => ⟨BitVec.ofNat 8 (coordinate / 256 ^ position)⟩

/-- The 132 bytes of a point: x, then y. -/
def tables.pointBytes (point : Nat × Nat) : List Std.U8 :=
  tables.coordinateBytes point.1 ++ tables.coordinateBytes point.2

theorem tables.pointBytes_length (points : List (Nat × Nat)) :
    (points.flatMap tables.pointBytes).length = 132 * points.length := by
  induction points with
  | nil => rfl
  | cons point others isInduction =>
    rw [List.flatMap_cons, List.length_append, isInduction, List.length_cons, tables.pointBytes, List.length_append,
      tables.coordinateBytes, tables.coordinateBytes, List.length_map, List.length_map, List.length_reverse,
      List.length_range]
    omega

theorem tables.verificationBytes_length :
    (tables.verificationPoints.flatMap tables.pointBytes).length = (68640#usize : Std.Usize).val := by
  have hasPoints : tables.verificationPoints.length = 520 := by decide +kernel
  rw [tables.pointBytes_length, hasPoints]
  rfl

/-- The bytes of `tables/verification_generator_tables.bin`, from the points that `tools/translate_tables.py` reads
in this file. -/
def tables.VERIFICATION_FILE : Result (Array Std.U8 68640#usize) :=
  ok (Std.Array.from (tables.verificationPoints.flatMap tables.pointBytes) tables.verificationBytes_length)

end bitcoin2050_p521_schnorr
