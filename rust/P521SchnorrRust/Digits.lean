/-
Copyright (c) 2026 Mounir R'Quiba. MIT license, see LICENSE. https://bitcoin2050.org
-/
module
public import Aeneas
public import P521Schnorr.Arithmetic

/-!
# The limbs of a number, 58 bits each

What a carry that goes through all the limbs computes: the digits of the number that they stand for, in
base 2^58. Nothing here speaks of the code.
-/

@[expose] public section

namespace P521Schnorr

-- The powers of two of this curve are computed, not left as they are written.
set_option exponentiation.threshold 600

/-- The digit of a number at a place, in base 2^58. -/
def digitOf (number place : Nat) : Nat := number / 2 ^ (limbBits * place) % 2 ^ limbBits

/-- The nine digits of a number below 2^522. -/
def digitsOf (number : Nat) : List Nat := (List.range 9).map (digitOf number)

/-- The number that the limbs below a place stand for. -/
def valueBelow (limbs : List Nat) (place : Nat) : Nat := limbsValue (limbs.take place)

theorem valueBelow_succ (limbs : List Nat) (place : Nat) (isPlace : place < limbs.length) :
    valueBelow limbs (place + 1) = valueBelow limbs place + limbs[place]! * 2 ^ (limbBits * place) := by
  induction limbs generalizing place with
  | nil => simp at isPlace
  | cons lowest higherLimbs recursion =>
    match place with
    | 0 => simp [valueBelow, limbsValue]
    | below + 1 =>
      have isBelow : below < higherLimbs.length := by simpa using isPlace
      have higherValue := recursion below isBelow
      simp only [valueBelow, List.take_succ_cons, limbsValue, List.getElem!_cons_succ] at higherValue ⊢
      rw [higherValue, Nat.mul_add limbBits below 1, Nat.pow_add]
      ring

/-- Digits below a place do not see what is added at this place. -/
theorem digitOf_add_above (number added : Nat) {place above : Nat} (isBelow : place < above) :
    digitOf (number + added * 2 ^ (limbBits * above)) place = digitOf number place := by
  obtain ⟨distance, rfl⟩ : ∃ distance, above = place + 1 + distance :=
    Nat.exists_eq_add_of_le (Nat.succ_le_of_lt isBelow)
  have isMultiple : added * 2 ^ (limbBits * (place + 1 + distance))
      = 2 ^ limbBits * (added * 2 ^ (limbBits * distance)) * 2 ^ (limbBits * place) := by
    rw [Nat.mul_add, Nat.mul_add, Nat.pow_add, Nat.pow_add, Nat.mul_one]
    ring
  rw [digitOf, digitOf, isMultiple, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]

/-- The next carry, from the carry and the limb. -/
theorem carry_succ (number limb place : Nat) :
    (limb + number / 2 ^ (limbBits * place)) / 2 ^ limbBits
      = (number + limb * 2 ^ (limbBits * place)) / 2 ^ (limbBits * (place + 1)) := by
  rw [Nat.mul_add limbBits place 1, Nat.pow_add, Nat.mul_one, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_comm]

/-- What a limb keeps, from the carry and the limb. -/
theorem kept_eq_digit (number limb place : Nat) :
    (limb + number / 2 ^ (limbBits * place)) % 2 ^ limbBits
      = digitOf (number + limb * 2 ^ (limbBits * place)) place := by
  rw [digitOf, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.add_comm]

/-- The value of nine limbs, the top one apart. -/
theorem valueBelow_top {limbs : List Nat} (hasNine : limbs.length = limbCount) :
    valueBelow limbs 8 + limbs[8]! * 2 ^ (limbBits * 8) = limbsValue limbs := by
  rw [← valueBelow_succ limbs 8 (hasNine ▸ by decide), valueBelow,
    List.take_of_length_le (hasNine ▸ by decide)]

/-! ## The digits of a number of 521 bits -/

/-- The weight of the top limb, and what is left above it. -/
theorem fieldBits_split : 2 ^ (limbBits * 8) * 2 ^ 57 = 2 ^ 521 := by
  rw [← Nat.pow_add, limbBits]

/-- The digits below the top one do not see the bits above bit 520. -/
theorem digitOf_mod (number : Nat) {place : Nat} (isBelowTop : place < 8) :
    digitOf (number % 2 ^ 521) place = digitOf number place := by
  have isSplit : number = number % 2 ^ 521 + number / 2 ^ 521 * 2 ^ 57 * 2 ^ (limbBits * 8) := by
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ 57), fieldBits_split, Nat.mul_comm, Nat.mod_add_div]
  conv => rhs; rw [isSplit]
  exact (digitOf_add_above _ _ isBelowTop).symm

/-- The top digit of a number of 521 bits. -/
theorem digitOf_top {number : Nat} (isBelow : number < 2 ^ 521) :
    digitOf number 8 = number / 2 ^ (limbBits * 8) ∧ digitOf number 8 < 2 ^ 57 := by
  have isShort : number / 2 ^ (limbBits * 8) < 2 ^ 57 :=
    Nat.div_lt_of_lt_mul (by rwa [fieldBits_split])
  have isKept : digitOf number 8 = number / 2 ^ (limbBits * 8) :=
    Nat.mod_eq_of_lt (Nat.lt_trans isShort (by decide))
  exact ⟨isKept, isKept ▸ isShort⟩

/-- The digits below a place stand for the rest at this place. -/
theorem valueBelow_digitsOf (number : Nat) {place : Nat} (isPlace : place ≤ 9) :
    valueBelow (digitsOf number) place = number % 2 ^ (limbBits * place) := by
  induction place with
  | zero => simp [valueBelow, limbsValue, Nat.mod_one]
  | succ below recursion =>
    have isInList : below < (digitsOf number).length := by simp [digitsOf]; omega
    have isDigit : (digitsOf number)[below]! = digitOf number below := by
      rw [getElem!_pos (digitsOf number) below isInList]
      simp [digitsOf]
    rw [valueBelow_succ _ _ isInList, recursion (by omega), isDigit, digitOf, Nat.mul_add limbBits below 1,
      Nat.pow_add, Nat.mul_one, Nat.mod_mul, Nat.mul_comm (2 ^ (limbBits * below))]

/-- The digits of a number stand for it. -/
theorem limbsValue_digitsOf {number : Nat} (isBelow : number < 2 ^ 521) :
    limbsValue (digitsOf number) = number := by
  have hasNine : (digitsOf number).length = limbCount := by simp [digitsOf, limbCount]
  have isWhole : valueBelow (digitsOf number) 9 = limbsValue (digitsOf number) := by
    rw [valueBelow, List.take_of_length_le (hasNine ▸ by decide)]
  rw [← isWhole, valueBelow_digitsOf number (Nat.le_refl 9)]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le isBelow (Nat.pow_le_pow_right (by decide) (by decide)))

/-- The digits below the top one, known before the top limb is read. -/
theorem digitOf_valueBelow {limbs : List Nat} (hasNine : limbs.length = limbCount) (firstCarry : Nat)
    {place : Nat} (isBelowTop : place < 8) :
    digitOf (firstCarry + valueBelow limbs 8) place
      = digitOf ((firstCarry + limbsValue limbs) % 2 ^ 521) place := by
  rw [digitOf_mod _ isBelowTop, ← valueBelow_top hasNine, ← Nat.add_assoc, digitOf_add_above _ _ isBelowTop]

/-- What the top limb keeps and gives, from the last carry. -/
theorem top_split {limbs : List Nat} (hasNine : limbs.length = limbCount) (firstCarry : Nat) :
    let topSum := limbs[8]! + (firstCarry + valueBelow limbs 8) / 2 ^ (limbBits * 8)
    topSum % 2 ^ 57 = digitOf ((firstCarry + limbsValue limbs) % 2 ^ 521) 8 ∧
      topSum / 2 ^ 57 = (firstCarry + limbsValue limbs) / 2 ^ 521 := by
  intro topSum
  have isTopSum : topSum = (firstCarry + limbsValue limbs) / 2 ^ (limbBits * 8) := by
    rw [← valueBelow_top hasNine, ← Nat.add_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
      Nat.add_comm]
  constructor
  · rw [(digitOf_top (Nat.mod_lt _ (Nat.two_pow_pos _))).1, ← fieldBits_split,
      Nat.mod_mul_right_div_self, isTopSum]
  · rw [isTopSum, Nat.div_div_eq_div_mul, fieldBits_split]

end P521Schnorr
