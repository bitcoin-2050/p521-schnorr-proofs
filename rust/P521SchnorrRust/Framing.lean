/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521Schnorr.Draft
public import P521SchnorrRust.Sponge

/-!
# The hashes of the draft in Rust

`absorb_length`, `absorb_field`, `start_hash` and `hash_three_fields` of src/transcript.rs, and `challenge`
of src/verify.rs, as Aeneas translated them, against `D(L, tag, …)` of specification/P521Schnorr/Draft.lean.
-/

@[expose] public section

namespace P521Schnorr.Rust

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

/-- The eight bytes of a word, the most significant first. -/
theorem toBEBytes_values (word : U64) :
    word.bv.toBEBytes.map (fun byte => byte.toNat) = u64Bytes word.val := by
  have hasLength : word.bv.toLEBytes.length = 8 := by simp
  apply List.ext_getElem (by simp [u64Bytes, BitVec.toBEBytes_length])
  intro place isInLeft isInRight
  have isPlace : place < 8 := by simpa [BitVec.toBEBytes_length] using isInLeft
  simp only [List.getElem_map, BitVec.toBEBytes, List.getElem_reverse, u64Bytes, List.getElem_range,
    List.length_range, hasLength]
  apply Nat.eq_of_testBit_eq
  intro bit
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases isInByte : bit < 8
  · have byteBit := BitVec.toLEBytes_getElem_testBit word.bv (8 - 1 - place) bit (by omega) ⟨isInByte, by omega⟩
    rw [Byte.testBit] at byteBit
    rw [byteBit, BitVec.getElem_eq_testBit_toNat, decide_eq_true isInByte, Bool.true_and]
    congr 1
    omega
  · rw [decide_eq_false isInByte, Bool.false_and]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by decide) (by omega)))

/-- The bytes of the profile of the crate are those of draft 6. -/
theorem profileId_bytes : bytesOf draft.PROFILE_ID = profileName := by
  unfold draft.PROFILE_ID
  decide

/-- The name of the hash in the crate is the one of the draft. -/
theorem hashId_bytes : bytesOf draft.HASH_ID = hashName := by
  unfold draft.HASH_ID
  decide

/-- The tag of the challenge in the crate is the one of the draft. -/
theorem challengeTag_bytes : bytesOf draft.CHALLENGE_TAG = challengeTag := by
  unfold draft.CHALLENGE_TAG
  decide

@[step]
theorem absorbLength_spec (sponge : keccak.Shake256) (message : List Nat) (value : Usize)
    (hasAbsorbed : HasAbsorbed sponge message) :
    transcript.absorb_length sponge value ⦃ (result : keccak.Shake256) =>
      HasAbsorbed result (message ++ u64Bytes value.val) ⦄ := by
  unfold transcript.absorb_length
  step as ⟨word, isWord⟩
  step as ⟨bytes, isBytes⟩
  step as ⟨slice, isSlice⟩
  have isBelow : value.val < 2 ^ UScalarTy.U64.numBits := by
    have isNarrower : UScalarTy.Usize.numBits ≤ UScalarTy.U64.numBits := by
      cases System.Platform.numBits_eq <;> simp [*]
    exact Nat.lt_of_lt_of_le value.hBounds (Nat.pow_le_pow_right (by decide) isNarrower)
  have wordValue : word.val = value.val := by
    rw [isWord, UScalar.cast_val_eq, Nat.mod_eq_of_lt isBelow]
  have sliceBytes : slice.val = bytes.val := by
    rw [isSlice, Array.to_slice, Slice.from_val]
  have areBytes : bytesOf slice = u64Bytes value.val := by
    rw [bytesOf, sliceBytes, isBytes, List.map_map, ← wordValue, ← toBEBytes_values]
    rfl
  apply WP.spec_mono (absorb_spec sponge message slice hasAbsorbed)
  intro result hasAbsorbedAll
  rwa [areBytes] at hasAbsorbedAll

@[step]
theorem absorbField_spec (sponge : keccak.Shake256) (message : List Nat) (field : Slice U8)
    (hasAbsorbed : HasAbsorbed sponge message) :
    transcript.absorb_field sponge field ⦃ (result : keccak.Shake256) =>
      HasAbsorbed result (message ++ framedField (bytesOf field)) ⦄ := by
  unfold transcript.absorb_field
  step as ⟨framed, hasAbsorbedLength⟩
  step as ⟨result, hasAbsorbedField⟩
  have lengthValue : (Slice.len field).val = (bytesOf field).length := by
    rw [bytesOf_length, Slice.len_val]
  rwa [lengthValue, List.append_assoc, ← framedField] at hasAbsorbedField

@[step]
theorem startHash_spec (profile tag : Slice U8) (outputLength : Usize) :
    transcript.start_hash profile tag outputLength ⦃ (sponge : keccak.Shake256) =>
      HasAbsorbed sponge (framedField (bytesOf profile) ++ framedField hashName ++ framedField (bytesOf tag) ++
        u64Bytes outputLength.val) ⦄ := by
  unfold transcript.start_hash
  step as ⟨empty, isEmpty⟩
  step as ⟨withProfile, hasProfile⟩
  step as ⟨withName, hasName⟩
  step as ⟨withTag, hasTag⟩
  step as ⟨started, hasStarted⟩
  rwa [hashId_bytes, List.nil_append] at hasStarted

theorem hashThreeFields_spec (outputLength : Usize) (tag first second third : Slice U8) :
    transcript.hash_three_fields outputLength tag first second third ⦃ (output : Array U8 outputLength) =>
      numbersOf output = draftHash outputLength.val (bytesOf tag) [bytesOf first, bytesOf second, bytesOf third] ⦄ := by
  unfold transcript.hash_three_fields
  step as ⟨started, hasStarted⟩
  step as ⟨withFirst, hasFirst⟩
  step as ⟨withSecond, hasSecond⟩
  step as ⟨withThird, hasThird⟩
  step as ⟨slice, back, isSlice, isBack⟩
  step as ⟨squeezed, isSqueezed⟩
  have sliceLength : slice.val.length = outputLength.val := by
    rw [isSlice]
    simp
  have squeezedLength : squeezed.val.length = outputLength.val := by
    rw [← bytesOf_length, isSqueezed, shake256_length, sliceLength]
  rw [isBack, numbersOf, Array.from_slice_val _ _ squeezedLength, ← bytesOf, isSqueezed, sliceLength,
    profileId_bytes, draftHash]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc]

@[step]
theorem challenge_spec (noncePoint publicKey : Array U8 66#usize) (message : Slice U8) :
    verify.challenge noncePoint publicKey message ⦃ (challenge : Array U8 32#usize) =>
      numbersOf challenge = challengeBytes (numbersOf noncePoint) (numbersOf publicKey) (bytesOf message) ⦄ := by
  unfold verify.challenge
  step as ⟨nonceSlice, isNonceSlice⟩
  step as ⟨keySlice, isKeySlice⟩
  apply WP.spec_mono (hashThreeFields_spec 32#usize draft.CHALLENGE_TAG nonceSlice keySlice message)
  intro challenge isChallenge
  rw [isChallenge, challengeTag_bytes, challengeBytes]
  congr
  · rw [bytesOf, isNonceSlice, numbersOf]
    simp [Array.to_slice]
  · rw [bytesOf, isKeySlice, numbersOf]
    simp [Array.to_slice]

end P521Schnorr.Rust
