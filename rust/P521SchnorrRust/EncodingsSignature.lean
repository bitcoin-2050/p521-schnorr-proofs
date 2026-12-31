/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521SchnorrRust.EncodingsPoint
public import P521SchnorrRust.ScalarReading

/-!
# The bytes of a signature in Rust

`SignatureParts::split` and `SignatureParts::join` of src/encoding.rs, and `read_wire` and `decode_parts` of
src/verify.rs, as Aeneas translated them, against specification/P521Schnorr/Encoding.lean.
-/

@[expose] public section

namespace P521Schnorr.Rust

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

open Aeneas Aeneas.Std Result
open bitcoin2050_p521_schnorr

/-! ## Arrays of bytes, place by place -/

/-- An array and a list of numbers that agree at every place are the same. -/
theorem numbersOf_eq_of_places {length : Usize} (bytes : Array U8 length) (numbers : List Nat)
    (hasLength : numbers.length = length.val)
    (areSame : ∀ place : Nat, place < length.val → (bytes.val[place]!).val = numbers[place]!) :
    numbersOf bytes = numbers := by
  have hasBytes : bytes.val.length = length.val := bytes.property
  apply List.ext_getElem (by rw [bytes_length, hasLength])
  intro place isInBytes isInNumbers
  have isPlace : place < length.val := hasLength ▸ isInNumbers
  have isSame := areSame place isPlace
  rw [getElem!_pos numbers place isInNumbers, getElem!_pos bytes.val place (by omega)] at isSame
  rw [← isSame]
  simp [numbersOf]

/-- The number at a place of an array of bytes. -/
theorem byte_getElem! {length : Usize} (bytes : Array U8 length) (place : Nat) (isPlace : place < length.val) :
    (numbersOf bytes)[place]! = (bytes.val[place]!).val := by
  have hasBytes : bytes.val.length = length.val := bytes.property
  rw [getElem!_pos (numbersOf bytes) place (by rwa [bytes_length]), getElem!_pos bytes.val place (by omega)]
  simp [numbersOf]

/-! ## The parts of a signature, place by place -/

theorem noncePointBytes_getElem! {wire : List Nat} (hasLength : wire.length = signatureByteCount) (place : Nat)
    (isPlace : place < 66) :
    (noncePointBytes wire)[place]! = if place = 0 then wire.headD 0 &&& 0x81 else wire[place]! := by
  match place with
  | 0 => rfl
  | below + 1 =>
    have isBelow : below < 65 := by omega
    have isInWire : below + 1 < wire.length := by rw [hasLength, signatureByteCount]; omega
    rw [ite_eq_right (by omega), noncePointBytes, List.getElem!_cons_succ, getElem!_pos wire _ isInWire,
      getElem!_pos _ below (by rw [List.length_take, List.length_drop]; omega), List.getElem_take, List.getElem_drop]
    congr 1
    omega

theorem responseBytes_getElem! {wire : List Nat} (hasLength : wire.length = signatureByteCount) (place : Nat)
    (isPlace : place < 66) :
    (responseBytes wire)[place]! = if place = 0 then wire.headD 0 >>> 1 &&& 1 else wire[65 + place]! := by
  match place with
  | 0 => rfl
  | below + 1 =>
    have isBelow : below < 65 := by omega
    have isInWire : 65 + (below + 1) < wire.length := by rw [hasLength, signatureByteCount]; omega
    rw [ite_eq_right (by omega), responseBytes, List.getElem!_cons_succ, getElem!_pos wire _ isInWire,
      getElem!_pos _ below (by rw [List.length_take, List.length_drop]; omega), List.getElem_take, List.getElem_drop]
    congr 1
    omega

theorem joinedEncoding_getElem! {pointBytes scalarBytes : List Nat} (hasPoint : pointBytes.length = pointByteCount)
    (hasScalar : scalarBytes.length = pointByteCount) (place : Nat) (isPlace : place < 131) :
    (joinedEncoding pointBytes scalarBytes)[place]! =
      if place = 0 then pointBytes.headD 0 ||| (scalarBytes.headD 0 <<< 1)
      else if place < 66 then pointBytes[place]! else scalarBytes[place - 65]! := by
  match pointBytes, scalarBytes with
  | [], _ => exact absurd hasPoint (by decide)
  | _ :: _, [] => exact absurd hasScalar (by decide)
  | pointFirst :: pointLower, scalarFirst :: scalarLower =>
    have hasPointLower : pointLower.length = 65 := Nat.succ.inj hasPoint
    have hasScalarLower : scalarLower.length = 65 := Nat.succ.inj hasScalar
    match place with
    | 0 => rfl
    | below + 1 =>
      rw [ite_eq_right (by omega), joinedEncoding, List.getElem!_cons_succ, List.tail_cons, List.tail_cons,
        getElem!_pos _ below (by rw [List.length_append]; omega)]
      split
      case isTrue isPoint =>
        rw [List.getElem!_cons_succ, getElem!_pos pointLower below (by omega),
          List.getElem_append_left (by omega)]
      case isFalse isScalar =>
        obtain ⟨distance, isDistance⟩ : ∃ distance, below = 65 + distance := ⟨below - 65, by omega⟩
        subst isDistance
        have samePlace : 65 + distance + 1 - 65 = distance + 1 := by omega
        rw [samePlace, List.getElem!_cons_succ, getElem!_pos scalarLower distance (by omega),
          List.getElem_append_right (by omega)]
        congr 1
        omega

/-! ## Splitting -/

theorem splitLoop_spec (wire : Array U8 131#usize) (nonceStart responseStart : Array U8 66#usize) :
    encoding.SignatureParts.split_loop wire nonceStart responseStart 1#usize
      ⦃ (nonce, response) => ∀ place : Nat, place < 66 →
        nonce.val[place]! = (if place = 0 then nonceStart.val[0]! else wire.val[place]!) ∧
        response.val[place]! = (if place = 0 then responseStart.val[0]! else wire.val[65 + place]!) ⦄ := by
  unfold encoding.SignatureParts.split_loop
  apply loop.spec_decr_nat
    (measure := fun (_, _, place) => 66 - place.val)
    (inv := fun ((nonce, response, place) : Array U8 66#usize × Array U8 66#usize × Usize) =>
      1 ≤ place.val ∧ place.val ≤ 66 ∧ ∀ below : Nat, below < place.val →
        nonce.val[below]! = (if below = 0 then nonceStart.val[0]! else wire.val[below]!) ∧
        response.val[below]! = (if below = 0 then responseStart.val[0]! else wire.val[65 + below]!))
  · intro (nonce, response, place) invariant
    unfold encoding.SignatureParts.split_loop.body encoding.PUBLIC_KEY_BYTES field.FIELD_BYTES limb_layout.NUMBER_BYTES
    simp only at *
    obtain ⟨isAfterFirst, isAtMostEnd, areCopied⟩ := invariant
    split
    case isTrue isInside =>
      have isPlace : place.val < 66 := by scalar_tac
      step as ⟨nonceByte, isNonceByte⟩
      step as ⟨nonce1, isNonce1⟩
      step as ⟨offset, isOffset⟩
      step as ⟨wirePlace, isWirePlace⟩
      step as ⟨responseByte, isResponseByte⟩
      step as ⟨response1, isResponse1⟩
      step as ⟨next, isNext⟩
      have hasWire : wire.val.length = 131 := by scalar_tac
      have wirePlaceValue : wirePlace.val = 65 + place.val := by scalar_tac
      refine ⟨by scalar_tac, by scalar_tac, fun below isBelow => ?_, by scalar_tac⟩
      rw [isNonce1, isResponse1, setWord_getElem! _ _ _ _ isPlace, setWord_getElem! _ _ _ _ isPlace]
      by_cases isHere : below = place.val
      · rw [ite_eq_left isHere, ite_eq_left isHere, ite_eq_right (by omega), ite_eq_right (by omega), isNonceByte,
          isResponseByte, isHere, getElem!_pos wire.val place.val (by omega),
          getElem!_pos wire.val (65 + place.val) (by omega)]
        simp only [wirePlaceValue, and_self]
      · rw [ite_eq_right isHere, ite_eq_right isHere]
        exact areCopied below (by omega)
    case isFalse isOutside =>
      rw [WP.spec_ok]
      exact fun below isBelow => areCopied below (by scalar_tac)
  · refine ⟨by decide, by decide, fun below isBelow => ?_⟩
    have isFirst : below = 0 := by scalar_tac
    simp [isFirst]

/-- `split` never panics, for any 131 bytes, and gives the bytes that the draft reads for `C(R)` and `S(s)`. -/
@[step]
theorem split_spec (wire : Array U8 131#usize) :
    encoding.SignatureParts.split wire ⦃ parts =>
      numbersOf parts.nonce_point = noncePointBytes (numbersOf wire) ∧
      numbersOf parts.response = responseBytes (numbersOf wire) ⦄ := by
  unfold encoding.SignatureParts.split encoding.SIGNATURE_POINT_BITS encoding.SIGNATURE_RESPONSE_HIGH_BIT
  have hasWire : (numbersOf wire).length = signatureByteCount := bytes_length wire
  obtain ⟨rest, isWhole, _, _⟩ := numbersOf_eq_cons wire (by decide)
  step as ⟨first, isFirst⟩
  simp only [lift, bind_ok]
  step as ⟨nonceStart, isNonceStart⟩
  step as ⟨responseFirst, isResponseFirst⟩
  step as ⟨responseStart, isResponseStart⟩
  step with splitLoop_spec wire nonceStart responseStart as ⟨nonce, response, areCopied⟩
  have firstValue : (numbersOf wire).headD 0 = first.val := by
    rw [isWhole, List.headD_cons, isFirst, getElem!_pos wire.val 0 (by scalar_tac)]
  have hasResponseBit : responseFirst.val = first.val >>> 1 &&& 1 := by
    have areSame : ∀ byte : Fin 256, (byte.val &&& 2) >>> 1 = byte.val >>> 1 &&& 1 := by decide +kernel
    rw [isResponseFirst, byteAnd_val]
    exact areSame ⟨first.val, by scalar_tac⟩
  constructor
  · refine numbersOf_eq_of_places nonce _ (noncePointBytes_length hasWire) fun place isPlace => ?_
    rw [noncePointBytes_getElem! hasWire place isPlace, (areCopied place isPlace).1, firstValue,
      byte_getElem! wire place (Nat.lt_trans isPlace (by decide))]
    split
    · rw [isNonceStart, setWord_getElem! _ _ _ _ (by decide), ite_eq_left (by rfl), byteAnd_val]
      rfl
    · rfl
  · refine numbersOf_eq_of_places response _ (responseBytes_length hasWire) fun place isPlace => ?_
    have isPlaceBelow : place < 66 := isPlace
    rw [responseBytes_getElem! hasWire place isPlace, (areCopied place isPlace).2, firstValue]
    split
    · rw [isResponseStart, setWord_getElem! _ _ _ _ (by decide), ite_eq_left (by rfl), hasResponseBit]
    · rw [byte_getElem! wire (65 + place) (by have : (131#usize : Usize).val = 131 := rfl; omega)]

/-! ## Joining -/

theorem joinLoop_spec (nonce response : Array U8 66#usize) (start : Array U8 131#usize) :
    encoding.SignatureParts.join_loop nonce response start 1#usize
      ⦃ (wire : Array U8 131#usize) => ∀ place : Nat, place < 131 →
        wire.val[place]! = if place = 0 then start.val[0]!
          else if place < 66 then nonce.val[place]! else response.val[place - 65]! ⦄ := by
  unfold encoding.SignatureParts.join_loop
  apply loop.spec_decr_nat
    (measure := fun (_, place) => 66 - place.val)
    (inv := fun ((wire, place) : Array U8 131#usize × Usize) =>
      1 ≤ place.val ∧ place.val ≤ 66 ∧ wire.val[0]! = start.val[0]! ∧ ∀ below : Nat, 1 ≤ below → below < place.val →
        wire.val[below]! = nonce.val[below]! ∧ wire.val[65 + below]! = response.val[below]!)
  · intro (wire, place) invariant
    unfold encoding.SignatureParts.join_loop.body encoding.PUBLIC_KEY_BYTES field.FIELD_BYTES limb_layout.NUMBER_BYTES
    simp only at *
    obtain ⟨isAfterFirst, isAtMostEnd, firstIsKept, areCopied⟩ := invariant
    split
    case isTrue isInside =>
      have isPlace : place.val < 66 := by scalar_tac
      step as ⟨nonceByte, isNonceByte⟩
      step as ⟨wire1, isWire1⟩
      step as ⟨responseByte, isResponseByte⟩
      step as ⟨offset, isOffset⟩
      step as ⟨wirePlace, isWirePlace⟩
      step as ⟨wire2, isWire2⟩
      step as ⟨next, isNext⟩
      have wirePlaceValue : wirePlace.val = 65 + place.val := by scalar_tac
      have firstWritten : place.val < (131#usize : Usize).val := by scalar_tac
      have secondWritten : wirePlace.val < (131#usize : Usize).val := by scalar_tac
      refine ⟨by scalar_tac, by scalar_tac, ?_, fun below isAbove isBelow => ?_, by scalar_tac⟩
      · rw [isWire2, setWord_getElem! _ _ _ _ secondWritten, ite_eq_right (by omega), isWire1,
          setWord_getElem! _ _ _ _ firstWritten, ite_eq_right (by omega), firstIsKept]
      · rw [isWire2, setWord_getElem! _ _ _ _ secondWritten, setWord_getElem! _ _ _ _ secondWritten,
          ite_eq_right (by omega), isWire1, setWord_getElem! _ _ _ _ firstWritten,
          setWord_getElem! _ _ _ _ firstWritten, wirePlaceValue]
        by_cases isHere : below = place.val
        · rw [ite_eq_left isHere, ite_eq_left (by omega), isNonceByte, isResponseByte, isHere,
            getElem!_pos nonce.val place.val (by scalar_tac), getElem!_pos response.val place.val (by scalar_tac)]
          exact ⟨rfl, rfl⟩
        · rw [ite_eq_right isHere, ite_eq_right (by omega), ite_eq_right (by omega)]
          exact areCopied below isAbove (by omega)
    case isFalse isOutside =>
      rw [WP.spec_ok]
      intro other isOther
      have isEnd : place.val = 66 := by scalar_tac
      split
      case isTrue isFirst => rw [isFirst, firstIsKept]
      case isFalse isNotFirst =>
        split
        case isTrue isNonce => exact (areCopied other (by omega) (by omega)).1
        case isFalse isResponse =>
          have isCopied := (areCopied (other - 65) (by omega) (by omega)).2
          rwa [(by omega : 65 + (other - 65) = other)] at isCopied
  · refine ⟨by decide, by decide, rfl, fun below isAbove isBelow => ?_⟩
    have isFirst : below = 0 := by scalar_tac
    omega

/-- `join` never panics. It gives the bytes that the draft writes for `C(R)` and `S(s)`, when the first byte of the
second is below 128: the one of `S(s)` is 0 or 1. -/
theorem join_spec (parts : encoding.SignatureParts) (fits : (numbersOf parts.response).headD 0 < 128) :
    encoding.SignatureParts.join parts ⦃ wire =>
      numbersOf wire = joinedEncoding (numbersOf parts.nonce_point) (numbersOf parts.response) ⦄ := by
  have hasNonce : (numbersOf parts.nonce_point).length = pointByteCount := bytes_length parts.nonce_point
  have hasResponse : (numbersOf parts.response).length = pointByteCount := bytes_length parts.response
  obtain ⟨_, isNonce, _, _⟩ := numbersOf_eq_cons parts.nonce_point (by decide)
  obtain ⟨_, isResponse, _, _⟩ := numbersOf_eq_cons parts.response (by decide)
  unfold encoding.SignatureParts.join
  step as ⟨nonceFirst, isNonceFirst⟩
  step as ⟨responseFirst, isResponseFirst⟩
  have nonceFirstValue : (numbersOf parts.nonce_point).headD 0 = nonceFirst.val := by
    rw [isNonce, List.headD_cons, isNonceFirst, getElem!_pos parts.nonce_point.val 0 (by scalar_tac)]
  have responseFirstValue : (numbersOf parts.response).headD 0 = responseFirst.val := by
    rw [isResponse, List.headD_cons, isResponseFirst, getElem!_pos parts.response.val 0 (by scalar_tac)]
  rw [responseFirstValue] at fits
  step as ⟨moved, isMoved⟩
  simp only [lift, bind_ok]
  step as ⟨start, isStart⟩
  apply WP.spec_mono (joinLoop_spec parts.nonce_point parts.response start)
  intro wire areCopied
  have hasLength : (joinedEncoding (numbersOf parts.nonce_point) (numbersOf parts.response)).length = 131 := by
    rw [joinedEncoding, List.length_cons, List.length_append, List.length_tail, List.length_tail, hasNonce, hasResponse]
    decide
  have movedValue : moved.val = responseFirst.val <<< 1 := by
    have byteSize : U8.size = 256 := by simp [U8.size, U8.numBits]
    rw [isMoved, byteSize, Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  refine numbersOf_eq_of_places wire _ hasLength fun place isPlace => ?_
  have isPlaceBelow : place < 131 := isPlace
  rw [joinedEncoding_getElem! hasNonce hasResponse place isPlace, areCopied place isPlace, nonceFirstValue,
    responseFirstValue]
  split
  · rw [isStart, setWord_getElem! _ _ _ _ (by decide), ite_eq_left (by rfl), byteOr_val, movedValue]
  · split
    · rw [byte_getElem! parts.nonce_point place (by assumption)]
    · rw [byte_getElem! parts.response (place - 65) (by have : (66#usize : Usize).val = 66 := rfl; omega)]

end P521Schnorr.Rust
