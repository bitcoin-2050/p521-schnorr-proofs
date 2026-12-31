/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import P521Schnorr.ExportProduct
public import P521SchnorrRust.SignedDigits

/-!
# The signed digits that Rocq reads stand for the number

`digitsOf` of `specification/P521Schnorr/ExportProduct.lean` writes a number of 256 bits with 257 signed digits. Here is
what they are worth, and which places of a table they ask for.
-/

@[expose] public section

namespace P521Schnorr.Exported

-- The powers of two of a number of 256 bits are computed, not left as they are written.
set_option exponentiation.threshold 600

open Export (Digit)

/-- The number that a digit is. -/
def digitValue : Digit → Int
  | .zero => 0
  | .positive index => 2 * index + 1
  | .negative index => -(2 * index + 1)

/-- The multiple that a digit asks for is in a table of `limit` points. -/
def IsInTable (limit : Nat) : Digit → Prop
  | .zero => True
  | .positive index => index < limit
  | .negative index => index < limit

/-- The number that some digits are, the first one weighing 1. -/
def digitsSum : List Digit → Int
  | [] => 0
  | digit :: others => digitValue digit + 2 * digitsSum others

/-- What is left of the number when the digits start at `place`, after the places that the last digit covers. The last
carry has a place to go to, since the number has 256 bits. -/
theorem digitsSum_digitsFrom {window number : Nat} (isWindow : 2 ≤ window) (isShort : number < 2 ^ 256) :
    ∀ count place skipped carry : Nat, place + count = 257 → carry ≤ 1 → (carry = 1 → place + skipped ≤ 256) →
      digitsSum (Export.digitsFrom window number count place skipped carry) =
        2 ^ skipped * ((number / 2 ^ (place + skipped) + carry : Nat) : Int) := by
  intro count
  induction count with
  | zero =>
    intro place skipped carry isEnd isBit hasPlace
    have isNothing : number / 2 ^ (place + skipped) = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le isShort (Nat.pow_le_pow_right (by decide) (by omega)))
    have isZero : carry = 0 := by omega
    rw [Export.digitsFrom, digitsSum, isNothing, isZero]
    simp
  | succ count isInduction =>
    intro place skipped carry isEnd isBit hasPlace
    match skipped with
    | skipped + 1 =>
      have isNext : place + 1 + skipped = place + (skipped + 1) := by omega
      rw [Export.digitsFrom, digitsSum, isInduction (place + 1) skipped carry (by omega) isBit (by omega), isNext,
        digitValue, pow_succ]
      ring
    | 0 =>
      rw [Export.digitsFrom, cond_eq_ite, cond_eq_ite, pow_zero, one_mul]
      change _ = ((number / 2 ^ place + carry : Nat) : Int)
      split
      case isTrue isCarry =>
        have isSame := Nat.eq_of_beq_eq_true isCarry
        have hasNext : carry = 1 → place + 1 + 0 ≤ 256 := by
          intro isOne
          by_contra isLast
          have isNothing : number / 2 ^ place = 0 :=
            Nat.div_eq_of_lt (Nat.lt_of_lt_of_le isShort (Nat.pow_le_pow_right (by decide) (by omega)))
          rw [isNothing] at isSame
          omega
        rw [digitsSum, isInduction (place + 1) 0 carry (by omega) isBit hasNext, digitValue,
          Rust.step_without_digit number place carry isSame]
        push_cast
        ring
      case isFalse isOther =>
        have isNotCarry : number / 2 ^ place % 2 ≠ carry := fun isSame => isOther (by rw [isSame]; exact Nat.beq_refl _)
        obtain ⟨isOdd, isBelow⟩ := Rust.digit_of_window isWindow isBit isNotCarry
        have isSplit := Rust.step_with_digit number place window
        have isEven : 2 ^ window = 2 * 2 ^ (window - 1) := by rw [← Nat.pow_succ']; congr 1; omega
        have isEvenToo : 2 ^ (window - 1) = 2 * 2 ^ (window - 2) := by rw [← Nat.pow_succ']; congr 1; omega
        have isPast : place + 1 + (window - 1) = place + window := by omega
        have isTwice : (2 : Int) * 2 ^ (window - 1) = ((2 ^ window : Nat) : Int) := by rw [isEven]; push_cast; ring
        split
        case isTrue isLarge =>
          have isAbove := Nat.le_of_ble_eq_true isLarge
          have hasNext : 1 = 1 → place + 1 + (window - 1) ≤ 256 := by
            intro _
            by_contra isLast
            have isSmall : number / 2 ^ place < 2 ^ (window - 1) :=
              Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le isShort (by
                rw [← Nat.pow_add]
                exact Nat.pow_le_pow_right (by decide) (by omega)))
            have isLess := Nat.mod_le (number / 2 ^ place) (2 ^ window)
            rw [Export.windowAt] at isAbove
            omega
          rw [digitsSum, isInduction (place + 1) (window - 1) 1 (by omega) (by omega) hasNext, isPast, ← mul_assoc,
            isTwice, digitValue]
          rw [Export.windowAt] at *
          generalize number / 2 ^ (place + window) = above at *
          generalize 2 ^ window = size at *
          generalize number / 2 ^ place % size = bits at *
          have isIndex : 2 * ((size - (bits + carry)) / 2) + 1 + (bits + carry) = size := by omega
          generalize (size - (bits + carry)) / 2 = index at *
          rw [isSplit, ← isIndex]
          push_cast
          ring
        case isFalse isSmall =>
          rw [digitsSum, isInduction (place + 1) (window - 1) 0 (by omega) (by omega) (by omega), isPast, ← mul_assoc,
            isTwice, digitValue]
          rw [Export.windowAt] at *
          generalize number / 2 ^ (place + window) = above at *
          generalize 2 ^ window = size at *
          generalize number / 2 ^ place % size = bits at *
          have isIndex : 2 * ((bits + carry) / 2) + 1 = bits + carry := by omega
          generalize (bits + carry) / 2 = index at *
          rw [isSplit, Nat.add_right_comm, ← isIndex]
          push_cast
          ring

/-- The digits of a number of 256 bits stand for it. -/
theorem digitsSum_digitsOf {window number : Nat} (isWindow : 2 ≤ window) (isShort : number < 2 ^ 256) :
    digitsSum (Export.digitsOf window number) = number := by
  rw [Export.digitsOf, digitsSum_digitsFrom isWindow isShort 257 0 0 0 (by decide) (by decide) (by decide)]
  simp

/-- Every digit asks for a multiple that the table of its window has. -/
theorem digitsFrom_areInTable {window number : Nat} (isWindow : 2 ≤ window) :
    ∀ count place skipped carry : Nat, carry ≤ 1 →
      ∀ digit ∈ Export.digitsFrom window number count place skipped carry, IsInTable (2 ^ (window - 2)) digit := by
  intro count
  induction count with
  | zero =>
    intro place skipped carry _ digit isDigit
    rw [Export.digitsFrom] at isDigit
    exact absurd isDigit (List.not_mem_nil)
  | succ count isInduction =>
    intro place skipped carry isBit digit isDigit
    match skipped with
    | skipped + 1 =>
      rw [Export.digitsFrom, List.mem_cons] at isDigit
      rcases isDigit with rfl | isLater
      · trivial
      · exact isInduction _ _ _ isBit digit isLater
    | 0 =>
      rw [Export.digitsFrom, cond_eq_ite, cond_eq_ite] at isDigit
      split at isDigit
      case isTrue _ =>
        rcases List.mem_cons.mp isDigit with rfl | isLater
        · trivial
        · exact isInduction _ _ _ isBit digit isLater
      case isFalse isOther =>
        have isNotCarry : number / 2 ^ place % 2 ≠ carry := fun isSame => isOther (by rw [isSame]; exact Nat.beq_refl _)
        obtain ⟨isOdd, isBelow⟩ := Rust.digit_of_window isWindow isBit isNotCarry
        have isEven : 2 ^ window = 2 * 2 ^ (window - 1) := by rw [← Nat.pow_succ']; congr 1; omega
        have isEvenToo : 2 ^ (window - 1) = 2 * 2 ^ (window - 2) := by rw [← Nat.pow_succ']; congr 1; omega
        split at isDigit
        case isTrue isLarge =>
          have isAbove := Nat.le_of_ble_eq_true isLarge
          rcases List.mem_cons.mp isDigit with rfl | isLater
          · rw [Export.windowAt] at isAbove
            simp only [IsInTable, Export.windowAt]
            omega
          · exact isInduction _ _ _ (by decide) digit isLater
        case isFalse isSmall =>
          have isUnder : Export.windowAt window number place carry < 2 ^ (window - 1) :=
            Nat.lt_of_not_le fun isAbove => isSmall (Nat.ble_eq_true_of_le isAbove)
          rcases List.mem_cons.mp isDigit with rfl | isLater
          · rw [Export.windowAt] at isUnder
            simp only [IsInTable, Export.windowAt]
            omega
          · exact isInduction _ _ _ (by decide) digit isLater

theorem length_digitsFrom (window number : Nat) :
    ∀ count place skipped carry : Nat, (Export.digitsFrom window number count place skipped carry).length = count := by
  intro count
  induction count with
  | zero => intros; rw [Export.digitsFrom]; rfl
  | succ count isInduction =>
    intro place skipped carry
    match skipped with
    | skipped + 1 => rw [Export.digitsFrom, List.length_cons, isInduction]
    | 0 =>
      rw [Export.digitsFrom, cond_eq_ite, cond_eq_ite]
      split
      · rw [List.length_cons, isInduction]
      · split <;> rw [List.length_cons, isInduction]

/-- The digit at a place, past the last one too. -/
theorem digitAt_isInTable {limit : Nat} : ∀ (digits : List Digit) (place : Nat),
    (∀ digit ∈ digits, IsInTable limit digit) → IsInTable limit (Export.digitAt digits place)
  | [], _, _ => by rw [Export.digitAt]; trivial
  | digit :: _, 0, areInTable => by rw [Export.digitAt]; exact areInTable digit List.mem_cons_self
  | _ :: others, place + 1, areInTable => by
    rw [Export.digitAt]
    exact digitAt_isInTable others place fun digit isLater => areInTable digit (List.mem_cons_of_mem _ isLater)

/-- The digits one place after the other, as the proof of the Rust counts them. -/
theorem digitsValue_digitAt : ∀ (digits : List Digit) (start : Nat) (digitOf : Nat → Int),
    (∀ place < digits.length, digitOf (start + place) = digitValue (Export.digitAt digits place)) →
      Rust.digitsValue digitOf start digits.length = digitsSum digits
  | [], _, _, _ => rfl
  | digit :: others, start, digitOf, areDigits => by
    have isFirst := areDigits 0 (by simp)
    rw [Nat.add_zero, Export.digitAt] at isFirst
    rw [List.length_cons, Rust.digitsValue, digitsSum, isFirst,
      digitsValue_digitAt others (start + 1) digitOf fun place isPlace => ?_]
    have isNext := areDigits (place + 1) (by rw [List.length_cons]; omega)
    rw [Export.digitAt] at isNext
    rw [← isNext]
    congr 1
    omega

/-- The digits of a number of 256 bits: they stand for it, and the table has all the multiples that they ask for. -/
theorem digitsOf_areDigits {window number : Nat} (isWindow : 2 ≤ window) (isShort : number < 2 ^ 256) :
    Rust.digitsValue (fun place => digitValue (Export.digitAt (Export.digitsOf window number) place)) 0 257 = number ∧
      ∀ place, IsInTable (2 ^ (window - 2)) (Export.digitAt (Export.digitsOf window number) place) := by
  have hasLength : (Export.digitsOf window number).length = 257 := length_digitsFrom window number 257 0 0 0
  refine ⟨?_, fun place => digitAt_isInTable _ _ (digitsFrom_areInTable isWindow 257 0 0 0 (by decide))⟩
  have isValue := digitsValue_digitAt (Export.digitsOf window number) 0
    (fun place => digitValue (Export.digitAt (Export.digitsOf window number) place)) fun place _ => by rw [Nat.zero_add]
  rw [hasLength] at isValue
  rw [isValue, digitsSum_digitsOf isWindow isShort]

end P521Schnorr.Exported
