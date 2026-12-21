import Four.ThreeRoundTable

/-! Eighth-turn rounding for four phase factors. The finite table gives
a signed score at least 128 over 512 choices of the common shifts. -/
noncomputable section
namespace Four.BinaryQuantum.Round
open Three.Round (quarter quarter_spec half_turn)

def eighth (x : Ang) : ℝ := 2 * quarter x

theorem eighth_spec (x : Ang) : ((eighth x / 8 : ℝ) : Ang) = x := by
  rw [eighth, show 2 * quarter x / 8 = quarter x / 4 by ring, quarter_spec]

theorem sum_eighth (w x y z : Ang) (r : ℝ)
    (h : Four.e (w + x + y + z) = Four.e ((r / 8 : ℝ) : Ang)) :
    ∃ n : ℤ, eighth w + eighth x + eighth y + eighth z = 8 * n + r := by
  have he : ((eighth w / 8 + eighth x / 8 + eighth y / 8 + eighth z / 8 - r / 8 : ℝ) : Ang) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_add, AddCircle.coe_add, AddCircle.coe_add,
        eighth_spec, eighth_spec, eighth_spec, eighth_spec, e_injective h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp he
  rw [zsmul_eq_mul, mul_one] at hn
  exact ⟨n, by linarith⟩

/-- Rounding three coordinates down and the last one strictly down gives
three possible total remainders, including boundary cases. -/
theorem round_sum (w x y z : ℝ) (N : ℤ) (h : w + x + y + z = N) :
    ⌊w⌋ + ⌊x⌋ + ⌊y⌋ + (⌈z⌉ - 1) = N - 1 ∨
    ⌊w⌋ + ⌊x⌋ + ⌊y⌋ + (⌈z⌉ - 1) = N - 2 ∨
    ⌊w⌋ + ⌊x⌋ + ⌊y⌋ + (⌈z⌉ - 1) = N - 3 := by
  have h₁ : ⌊w⌋ + ⌊x⌋ + ⌊y⌋ + (⌈z⌉ - 1) < N := by
    suffices (⌊w⌋ : ℝ) + ⌊x⌋ + ⌊y⌋ + (⌈z⌉ - 1) < N by exact_mod_cast this
    linarith [Int.floor_le w, Int.floor_le x, Int.floor_le y, Int.ceil_lt_add_one z]
  have h₂ : N - 4 < ⌊w⌋ + ⌊x⌋ + ⌊y⌋ + (⌈z⌉ - 1) := by
    suffices (N : ℝ) - 4 < ⌊w⌋ + ⌊x⌋ + ⌊y⌋ + (⌈z⌉ - 1) by exact_mod_cast this
    linarith [Int.lt_floor_add_one w, Int.lt_floor_add_one x, Int.lt_floor_add_one y, Int.le_ceil z]
  omega

def lower (x : Ang) : ZMod 8 := ↑⌊eighth x⌋
def strictLower (x : Ang) : ZMod 8 := ↑(⌈eighth x⌉ - 1 : ℤ)

theorem round_mod (w x y z : Ang) (r : ℤ)
    (h : Four.e (w + x + y + z) = Four.e ((r / 8 : ℝ) : Ang)) :
    lower w + lower x + lower y + strictLower z = r - 1 ∨
    lower w + lower x + lower y + strictLower z = r - 2 ∨
    lower w + lower x + lower y + strictLower z = r - 3 := by
  obtain ⟨n, hn⟩ := sum_eighth w x y z r h
  have ht := round_sum (eighth w) (eighth x) (eighth y) (eighth z) (8*n+r)
    (by push_cast; exact hn)
  have hc : (8 : ZMod 8) = 0 := by decide
  unfold lower strictLower
  rw [← Int.cast_add, ← Int.cast_add, ← Int.cast_add]
  rcases ht with ht | ht | ht
  · left; rw [ht]; push_cast; rw [hc, zero_mul, zero_add]
  · right; left; rw [ht]; push_cast; rw [hc, zero_mul, zero_add]
  · right; right; rw [ht]; push_cast; rw [hc, zero_mul, zero_add]

def digit (k : ZMod 8) : ℤ := if k = 0 ∨ k = 1 ∨ k = 6 ∨ k = 7 then 1 else -1
def out (k : ZMod 8) : ℝ := digit k

theorem out_sign (k : ZMod 8) : out k = 1 ∨ out k = -1 := by
  unfold out digit
  split <;> simp

private def table (t : ZMod 8) : ℤ :=
  ∑ x, ∑ y, ∑ z, digit x * digit y * digit z * digit (t - x - y - z)

set_option maxHeartbeats 800000 in
private theorem entries : table 1 = -128 ∧ table 2 = -192 ∧ table 3 = -128 ∧
    table 5 = 128 ∧ table 6 = 192 ∧ table 7 = 128 := by decide

abbrev Shift := ZMod 8 × ZMod 8 × ZMod 8

private theorem shifted (a b c d : ZMod 8) :
    ∑ t : Shift, out (a + t.1) * out (b + t.2.1) * out (c + t.2.2) *
      out (d - t.1 - t.2.1 - t.2.2) = (table (a + b + c + d) : ℝ) := by
  rw [Fintype.sum_prod_type, table]
  push_cast
  apply Fintype.sum_equiv (Equiv.addLeft a)
  intro x
  rw [Fintype.sum_prod_type]
  apply Fintype.sum_equiv (Equiv.addLeft b)
  intro y
  apply Fintype.sum_equiv (Equiv.addLeft c)
  intro z
  simp only [Equiv.coe_addLeft, out]
  rw [show a+b+c+d - (a+x) - (b+y) - (c+z) = d-x-y-z by abel]

theorem signed_sum (w x y z : Ang) (s : ℂ) (hs : Sign s) (h : Four.e (w+x+y+z) = s) :
    (128 : ℝ) ≤ ∑ t : Shift, s.re * out (lower w + t.1) * out (lower x + t.2.1) *
      out (lower y + t.2.2) * out (strictLower z - t.1 - t.2.1 - t.2.2) := by
  simp_rw [mul_assoc s.re, ← Finset.mul_sum]
  rw [shifted]
  obtain ⟨e₁, e₂, e₃, e₅, e₆, e₇⟩ := entries
  rcases hs with rfl | rfl
  · have hh := round_mod w x y z 0 (by simpa using h)
    rcases hh with hh | hh | hh
    · rw [hh, show ((0 : ℤ) : ZMod 8) - 1 = 7 by decide, e₇]
      norm_num
    · rw [hh, show ((0 : ℤ) : ZMod 8) - 2 = 6 by decide, e₆]
      norm_num
    · rw [hh, show ((0 : ℤ) : ZMod 8) - 3 = 5 by decide, e₅]
      norm_num
  · have hh := round_mod w x y z 4 (by
      rw [show ((4 : ℤ) : ℝ) / 8 = 1/2 by norm_num, half_turn, h])
    rcases hh with hh | hh | hh
    · rw [hh, show ((4 : ℤ) : ZMod 8) - 1 = 3 by decide, e₃]
      norm_num
    · rw [hh, show ((4 : ℤ) : ZMod 8) - 2 = 2 by decide, e₂]
      norm_num
    · rw [hh, show ((4 : ℤ) : ZMod 8) - 3 = 1 by decide, e₁]
      norm_num

end Four.BinaryQuantum.Round
