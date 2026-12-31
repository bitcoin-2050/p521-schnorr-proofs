/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.EncodingsPoint
public import P521SchnorrRust.TablesPoints

/-!
# The table of the verification in Rust

`read_points` and `VERIFICATION_TABLE` of src/tables.rs, as Aeneas translated them, on the bytes of the file of the
crate: the table holds the odd multiples of G, of `2^256 G` and of `2^512 G`.
-/

@[expose] public section

namespace P521Schnorr.Rust

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

/-! ## The bytes of a coordinate -/

theorem coordinateBytes_length (coordinate : Nat) : (tables.coordinateBytes coordinate).length = 66 := by
  simp [tables.coordinateBytes]

/-- The 66 bytes of a coordinate below p give the tight element of this coordinate. -/
theorem fromCoordinateBytes_spec (bytes : Slice U8) (coordinate : Nat)
    (areBytes : bytes.val = tables.coordinateBytes coordinate) (isBelow : coordinate < fieldPrime) :
    field.FieldElement.from_trusted_bytes bytes
      ⦃ element => IsTight (limbsOf element) ∧ limbsValue (limbsOf element) = coordinate ⦄ := by
  have hasLength : bytes.val.length = (66#usize : Usize).val := by rw [areBytes, coordinateBytes_length]; rfl
  have isSlice : bytes = Array.to_slice (Std.Array.from (n := 66#usize) bytes.val hasLength) := by
    apply Slice.ext
    rw [Array.val_to_slice, Array.from_val]
  rw [isSlice]
  refine publishedBytes_spec _ coordinate ?_ isBelow
  have isEncoding : numbersOf (Std.Array.from (n := 66#usize) bytes.val hasLength) = bigEndianBytes 66 coordinate := by
    rw [numbersOf, Array.from_val, areBytes, tables.coordinateBytes, List.map_map]
    rfl
  rw [isEncoding, bigEndianValue_bigEndianBytes]
  exact Nat.mod_eq_of_lt (Nat.lt_trans isBelow (by decide))

/-! ## The points, one after the other -/

theorem readPointsLoop_spec (points : List (Nat × Nat)) (hasLength : points.length = 520)
    (areOnCurve : ∀ point ∈ points, IsOnCurve (finitePoint point)) (start : Array point.AffinePoint 520#usize)
    (file : Slice U8) (isFile : file.val = points.flatMap tables.pointBytes) :
    tables.read_points_loop start file 0#usize ⦃ (table : Array point.AffinePoint 520#usize) =>
      ∀ place, (isPlace : place < points.length) → ∃ entry, table.val[place]? = some entry ∧
        IsPoint entry (finitePoint points[place]) ⦄ := by
  unfold tables.read_points_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, place) => 520 - place.val)
    (inv := fun ((table, remaining, place) : Array point.AffinePoint 520#usize × Slice U8 × Usize) =>
      place.val ≤ 520 ∧ remaining.val = (points.drop place.val).flatMap tables.pointBytes ∧
        ∀ below, (isBelow : below < points.length) → below < place.val → ∃ entry, table.val[below]? = some entry ∧
          IsPoint entry (finitePoint points[below]))
  · intro (table, remaining, place) invariant
    unfold tables.read_points_loop.body field.FIELD_BYTES limb_layout.NUMBER_BYTES
    simp only at *
    obtain ⟨isAtMostEnd, isRemaining, areRead⟩ := invariant
    split
    case isTrue isInside =>
      have isPlace : place.val < 520 := by scalar_tac
      have isPoint : place.val < points.length := by omega
      rw [List.drop_eq_getElem_cons isPoint, List.flatMap_cons, tables.pointBytes, List.append_assoc] at isRemaining
      have hasRemaining : 132 ≤ remaining.val.length := by
        rw [isRemaining, List.length_append, List.length_append, coordinateBytes_length, coordinateBytes_length]
        omega
      step as ⟨xBytes, afterX, _, hasAfterX, isXBytes, isAfterX⟩
      step as ⟨yBytes, afterY, _, _, isYBytes, isAfterY⟩
      have isOnCurve := areOnCurve points[place.val] (List.getElem_mem isPoint)
      rw [isRemaining, List.take_left' (coordinateBytes_length _)] at isXBytes
      rw [isRemaining, List.drop_left' (coordinateBytes_length _)] at isAfterX
      rw [isAfterX, List.take_left' (coordinateBytes_length _)] at isYBytes
      rw [isAfterX, List.drop_left' (coordinateBytes_length _)] at isAfterY
      step with fromCoordinateBytes_spec xBytes _ isXBytes isOnCurve.1 as ⟨x, xIsTight, isX⟩
      step with fromCoordinateBytes_spec yBytes _ isYBytes isOnCurve.2.1 as ⟨y, yIsTight, isY⟩
      step as ⟨written, isWritten⟩
      step as ⟨next, isNext⟩
      refine ⟨by omega, by rw [isAfterY, isNext], fun below isBelow isBelowNext => ?_, by omega⟩
      have hasTable : table.val.length = 520 := table.property
      by_cases isHere : below = place.val
      · subst isHere
        refine ⟨⟨x, y⟩, ?_, xIsTight, yIsTight, isOnCurve, congrArg (· % fieldPrime) isX, congrArg (· % fieldPrime) isY⟩
        rw [isWritten, Array.set_val_eq, List.getElem?_set_self (by omega)]
      · obtain ⟨entry, isEntry, isPointEntry⟩ := areRead below isBelow (by omega)
        refine ⟨entry, ?_, isPointEntry⟩
        rw [isWritten, Array.set_val_eq, List.getElem?_set_ne (by omega), isEntry]
    case isFalse isOutside =>
      have isEnd : place.val = 520 := by scalar_tac
      rw [WP.spec_ok]
      exact fun below isBelow => areRead below isBelow (by omega)
  · refine ⟨by decide, isFile, fun below _ isBelow => absurd isBelow (by scalar_tac)⟩

/-- `read_points` never panics on the bytes of 520 points of the curve, and gives these points. -/
theorem readPoints_spec (points : List (Nat × Nat)) (hasLength : points.length = 520)
    (areOnCurve : ∀ point ∈ points, IsOnCurve (finitePoint point)) (file : Slice U8)
    (isFile : file.val = points.flatMap tables.pointBytes) :
    tables.read_points 520#usize file ⦃ (table : Array point.AffinePoint 520#usize) =>
      ∀ place, (isPlace : place < points.length) → ∃ entry, table.val[place]? = some entry ∧
        IsPoint entry (finitePoint points[place]) ⦄ := by
  have hasFile : (Slice.len file).val = 68640 := by
    rw [Slice.len_val, Slice.length, isFile, tables.pointBytes_length, hasLength]
  unfold tables.read_points tables.STORED_POINT_BYTES field.FIELD_BYTES limb_layout.NUMBER_BYTES
  step as ⟨pointSize, isPointSize⟩
  step as ⟨tableSize, isTableSize⟩
  have isRightSize : Slice.len file = tableSize := by
    rw [UScalar.eq_equiv, hasFile, isTableSize, isPointSize]
  step
  step as ⟨generator, _⟩
  exact readPointsLoop_spec points hasLength areOnCurve _ file isFile

/-! ## The table of the crate -/

theorem verificationPoints_areOnCurve : ∀ point ∈ tables.verificationPoints, IsOnCurve (finitePoint point) := by
  have isTable := verificationPoints_areMultiples
  have hasLength : tables.verificationPoints.length = 520 := isTable.2.2.2
  generalize tables.verificationPoints = points at *
  intro point isPoint
  obtain ⟨place, isPlace, rfl⟩ := List.getElem_of_mem isPoint
  have isSplit : 256 * (place / 256) + place % 256 = place := Nat.div_add_mod place 256
  have isMultiple := multiplesTable_point isTable (place / 256) (place % 256) (by omega) (by omega) (by omega)
  simp only [isSplit] at isMultiple
  rw [isMultiple]
  exact pointMultiple_isOnCurve _ basePoint_isOnCurve

/-- The table of the verification: entry `place` of chunk `chunk` is `(2 place + 1) 2^(256 chunk) G`. It is read in the
file of the crate, at compile time: the reading does not panic. -/
@[step]
theorem verificationTable_spec : tables.VERIFICATION_TABLE ⦃ (table : Array point.AffinePoint 520#usize) =>
    ∀ chunk place : Nat, chunk < 3 → place < 256 → 256 * chunk + place < 520 →
      ∃ entry, table.val[256 * chunk + place]? = some entry ∧
        IsPoint entry (pointMultiple ((2 * place + 1) * 2 ^ (256 * chunk)) basePoint) ⦄ := by
  have isTable := verificationPoints_areMultiples
  have areOnCurve := verificationPoints_areOnCurve
  unfold tables.VERIFICATION_TABLE tables.VERIFICATION_FILE
  generalize tables.verificationBytes_length = hasBytes
  generalize tables.verificationPoints = points at *
  simp only [bind_ok, lift]
  apply WP.spec_mono (readPoints_spec points isTable.2.2.2 areOnCurve _ (by rw [Array.val_to_slice, Array.from_val]))
  intro table areRead chunk place isChunk isPlace isInside
  have isInPoints : 256 * chunk + place < points.length := by
    rw [isTable.2.2.2]
    exact isInside
  obtain ⟨entry, isEntry, isPoint⟩ := areRead _ isInPoints
  rw [multiplesTable_point isTable chunk place isChunk isPlace isInPoints] at isPoint
  exact ⟨entry, isEntry, isPoint⟩

end P521Schnorr.Rust
