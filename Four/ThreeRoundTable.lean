import Four.Base

/-! Discrete rounding of three phases. The asymmetric convention at a
quarter-turn boundary avoids a zero remainder in the sum of the three
fractional parts, even if all three phases lie on such boundaries. -/
noncomputable section
namespace Four.Three.Round

/-- Select any lift, measured in quarter-turns. -/
def quarter (x : Ang) : ℝ :=
  4 * (show ∃ r : ℝ, (r : Ang) = x from QuotientAddGroup.mk_surjective x).choose

theorem quarter_spec (x : Ang) : ((quarter x / 4 : ℝ) : Ang) = x := by
  rw [quarter, mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
  exact (show ∃ r : ℝ, (r : Ang) = x from QuotientAddGroup.mk_surjective x).choose_spec

theorem half_turn : Four.e ((1/2 : ℝ) : Ang) = -1 := by
  rw [Four.e, AddCircle.toCircle_apply_mk, show 2 * Real.pi / 1 * (1/2) = Real.pi by ring,
      Circle.coe_exp, Complex.exp_pi_mul_I]

theorem sum_quarter (x y z : Ang) (r : ℝ)
    (h : Four.e (x + y + z) = Four.e ((r / 4 : ℝ) : Ang)) :
    ∃ n : ℤ, quarter x + quarter y + quarter z = 4 * n + r := by
  have he : (((quarter x / 4 + quarter y / 4 + quarter z / 4 - r / 4 : ℝ)) : Ang) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_add, AddCircle.coe_add,
        quarter_spec, quarter_spec, quarter_spec, e_injective h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp he
  rw [zsmul_eq_mul, mul_one] at hn
  exact ⟨n, by linarith⟩

/-- Two remainders in [0,1) and one in (0,1] add to either one or two
whenever the sum before rounding is integral. -/
theorem round_sum (x y z : ℝ) (N : ℤ) (h : x + y + z = N) :
    ⌊x⌋ + ⌊y⌋ + (⌈z⌉ - 1) = N - 1 ∨ ⌊x⌋ + ⌊y⌋ + (⌈z⌉ - 1) = N - 2 := by
  have h₁ : ⌊x⌋ + ⌊y⌋ + (⌈z⌉ - 1) < N := by
    suffices (⌊x⌋ : ℝ) + ⌊y⌋ + (⌈z⌉ - 1) < N by exact_mod_cast this
    linarith [Int.floor_le x, Int.floor_le y, Int.ceil_lt_add_one z]
  have h₂ : N - 3 < ⌊x⌋ + ⌊y⌋ + (⌈z⌉ - 1) := by
    suffices (N : ℝ) - 3 < ⌊x⌋ + ⌊y⌋ + (⌈z⌉ - 1) by exact_mod_cast this
    linarith [Int.lt_floor_add_one x, Int.lt_floor_add_one y, Int.le_ceil z]
  omega

def lower (x : Ang) : ZMod 4 := ↑⌊quarter x⌋
def strictLower (x : Ang) : ZMod 4 := ↑(⌈quarter x⌉ - 1 : ℤ)

theorem round_mod (x y z : Ang) (r : ℤ)
    (h : Four.e (x + y + z) = Four.e ((r / 4 : ℝ) : Ang)) :
    lower x + lower y + strictLower z = r - 1 ∨
    lower x + lower y + strictLower z = r - 2 := by
  obtain ⟨n, hn⟩ := sum_quarter x y z r h
  have ht := round_sum (quarter x) (quarter y) (quarter z) (4*n + r) (by push_cast; exact hn)
  have hc : (4 : ZMod 4) = 0 := by decide
  unfold lower strictLower
  rw [← Int.cast_add, ← Int.cast_add]
  rcases ht with ht | ht
  · left; rw [ht]; push_cast; rw [hc, zero_mul, zero_add]
  · right; rw [ht]; push_cast; rw [hc, zero_mul, zero_add]

def digit (k : ZMod 4) : ℤ := if k = 0 ∨ k = 3 then 1 else -1

def out (k : ZMod 4) : ℝ := digit k

theorem out_sign (k : ZMod 4) : out k = 1 ∨ out k = -1 := by
  unfold out digit
  split <;> simp

private def table (t : ZMod 4) : ℤ :=
  ∑ x, ∑ y, digit x * digit y * digit (t - x - y)

/-- Exact entries of the four-by-four sum, checked by kernel reduction. -/
private theorem entries : table 0 = -8 ∧ table 1 = -8 ∧ table 2 = 8 ∧ table 3 = 8 := by
  decide

private theorem shifted (a b c : ZMod 4) :
    ∑ d : ZMod 4 × ZMod 4, out (a + d.1) * out (b + d.2) * out (c - d.1 - d.2) =
      (table (a + b + c) : ℝ) := by
  rw [Fintype.sum_prod_type, table]
  push_cast
  apply Fintype.sum_equiv (Equiv.addLeft a)
  intro x
  apply Fintype.sum_equiv (Equiv.addLeft b)
  intro y
  simp only [Equiv.coe_addLeft, out]
  rw [show a + b + c - (a + x) - (b + y) = c - x - y by abel]

/-- Over the sixteen shifts the target sign is attained twelve times.
The signed sum is eight, independently for every clause. -/
theorem signed_sum (x y z : Ang) (s : ℂ) (hs : Sign s) (h : Four.e (x+y+z) = s) :
    ∑ d : ZMod 4 × ZMod 4, s.re * out (lower x + d.1) * out (lower y + d.2) *
      out (strictLower z - d.1 - d.2) = 8 := by
  simp_rw [mul_assoc s.re, ← Finset.mul_sum]
  rw [shifted]
  obtain ⟨e₀, e₁, e₂, e₃⟩ := entries
  rcases hs with rfl | rfl
  · have hh := round_mod x y z 0 (by simpa using h)
    rcases hh with hh | hh
    · rw [hh, show ((0 : ℤ) : ZMod 4) - 1 = 3 by decide, e₃]
      norm_num
    · rw [hh, show ((0 : ℤ) : ZMod 4) - 2 = 2 by decide, e₂]
      norm_num
  · have hh := round_mod x y z 2 (by
      rw [show ((2 : ℤ) : ℝ) / 4 = 1/2 by norm_num, half_turn, h])
    rcases hh with hh | hh
    · rw [hh, show ((2 : ℤ) : ZMod 4) - 1 = 1 by decide, e₁]
      norm_num
    · rw [hh, show ((2 : ℤ) : ZMod 4) - 2 = 0 by decide, e₀]
      norm_num

end Four.Three.Round
