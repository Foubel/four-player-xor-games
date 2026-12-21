import Four.SharpRadicalHS

/-! Separating the character of the row index by the translation
y = x + r₁ + z₁. The remaining factors have modulus at most one. -/

noncomputable section
namespace Four.SharpRadical
open Radical Finset
open scoped BigOperators ComplexConjugate Classical

variable {A : Type} [AddCommGroup A] [Fintype A]
  (H : AddSubgroup (A × AddChar A ℂ)) (f g : A → ℂ)

/-- P f, where P is the mean of V_z with weights conjugate to the coefficients. -/
def B (x : A) := 𝔼 z : H, conj (coeff f g z.val) * V z.val f x

/-- The row of L P applied to f. -/
def row (r : H) := 𝔼 x, B H f g x * conj (V r.val f x)

def factor (r : H) (y : A) := f (y - r.val.1) * r.val.2 (y - r.val.1)

def weight (y : A) (z : H) :=
  conj (coeff f g z.val) * conj (f (y - z.val.1)) * conj (z.val.2 (y - z.val.1))

private theorem separate (r z : H) (y : A) :
    factor H f r y * (weight H f g y z * commChar H z r) =
      conj (coeff f g z.val) * V z.val f (y - r.val.1 - z.val.1) *
        conj (V r.val f (y - r.val.1 - z.val.1)) := by
  rw [V, V, sub_add_cancel, show y - r.val.1 - z.val.1 + r.val.1 = y - z.val.1 by abel]
  simp only [factor, weight, commChar, AddChar.coe_mk, Radical.phase, sub_eq_add_neg,
    AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, map_mul, starRingEnd_apply, star_star]
  ring

theorem row_eq (r : H) :
    row H f g r = 𝔼 y, factor H f r y * transform H (weight H f g y) r := by
  simp_rw [row, B, transform, expect_mul, mul_expect]
  rw [expect_comm]
  symm
  rw [expect_comm]
  refine expect_congr rfl fun z _ => ?_
  exact Fintype.expect_equiv ((Equiv.subRight r.val.1).trans (Equiv.subRight z.val.1))
    _ _ (separate H f g r z)

private theorem weight_norm (hf : ∀ x, ‖f x‖ ≤ 1) (y : A) (z : H) :
    ‖weight H f g y z‖ ≤ ‖coeff f g z.val‖ := by
  simp only [weight, norm_mul, Complex.norm_conj, AddChar.norm_apply, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (hf _)

/-- The retained second moment comes from averaging the squared weights. -/
theorem row_bound (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 r, ‖row H f g r‖ ^ 2) ≤
      ((Nat.card (radical H) : ℝ) / Nat.card H) * radicalTheta H f g := by
  have hh (r : H) (y : A) : ‖factor H f r y‖ ≤ 1 := by
    rw [factor, norm_mul, AddChar.norm_apply, mul_one]
    exact hf _
  calc
    _ ≤ 𝔼 r, 𝔼 y, ‖transform H (weight H f g y) r‖ ^ 2 := by
      refine expect_le_expect fun r _ => ?_
      rw [row_eq]
      exact CS.normWeighted (factor H f r) _ (hh r)
    _ ≤ _ := by
      rw [expect_comm]
      refine expect_le univ_nonempty fun y _ => (transform_bound H _).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact expect_le_expect fun z _ => pow_le_pow_left₀ (norm_nonneg _) (weight_norm H f g hf y z) 2

end Four.SharpRadical
