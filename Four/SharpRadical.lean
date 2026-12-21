import Four.SharpRadicalKernel

/-! The sharp square bound on the radical, proved by finite averages.
The proof keeps the coefficient second moment in both Cauchy–Schwarz
and orthogonality estimates. -/

noncomputable section
namespace Four
open Finset Radical
open scoped BigOperators ComplexConjugate Classical

variable {A : Type} [AddCommGroup A] [Fintype A]
  (H : AddSubgroup (A × AddChar A ℂ)) (f g : A → ℂ)

namespace SharpRadical

private theorem theta_eq : (radicalTheta H f g : ℂ) = 𝔼 x, conj (g x) * B H f g x := by
  change (↑(𝔼 z : H, ‖coeff f g z.val‖ ^ 2) : ℂ) = _
  rw [Complex.ofReal_expect]
  symm
  simp_rw [B, mul_expect]
  rw [expect_comm]
  refine expect_congr rfl fun z _ => ?_
  rw [Complex.sq_norm, ← Complex.mul_conj]
  conv_rhs => lhs; unfold coeff
  rw [expect_mul]
  exact expect_congr rfl fun x _ => by ring

private theorem theta_sq_le (hg : ∀ x, ‖g x‖ ≤ 1) :
    radicalTheta H f g ^ 2 ≤ 𝔼 x, ‖B H f g x‖ ^ 2 := by
  have h := CS.normWeighted (fun x => conj (g x)) (B H f g)
    (fun x => by rw [Complex.norm_conj]; exact hg x)
  rwa [← theta_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h

private theorem norm_B_eq :
    (↑(𝔼 x, ‖B H f g x‖ ^ 2) : ℂ) = 𝔼 r : H, coeff f g r.val * row H f g r := by
  have hc (x : A) : conj (B H f g x) = 𝔼 r : H, coeff f g r.val * conj (V r.val f x) := by
    simp only [B, CS.conjMean, map_mul, starRingEnd_self_apply]
  simp_rw [Complex.ofReal_expect, Complex.sq_norm, ← Complex.mul_conj, hc, row, mul_expect]
  rw [expect_comm]
  exact expect_congr rfl fun r _ => expect_congr rfl fun x _ => mul_left_comm _ _ _

/-- Keeping the first factor of the Cauchy–Schwarz product gives the
extra factor Θ, as opposed to using the pointwise bound on a coefficient. -/
theorem row_lower (hg : ∀ x, ‖g x‖ ≤ 1) :
    (radicalTheta H f g ^ 2) ^ 2 ≤ radicalTheta H f g * (𝔼 r, ‖row H f g r‖ ^ 2) := by
  refine (pow_le_pow_left₀ (sq_nonneg _) (theta_sq_le H f g hg) 2).trans ?_
  rw [← sq_abs, ← Real.norm_eq_abs, ← Complex.norm_real, norm_B_eq]
  exact mean_cs (fun r : H => coeff f g r.val) (row H f g)

end SharpRadical

/-- The radical has relative size at least Θ². This form includes Θ = 0
and is valid without a torsion restriction. -/
theorem radical_bound_sharp (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    radicalTheta H f g ^ 2 * (Nat.card H : ℝ) ≤ Nat.card (radical H) := by
  have hn : (0 : ℝ) < Nat.card H := by exact_mod_cast (Nat.card_pos (α := H))
  have hθ : 0 ≤ radicalTheta H f g := by unfold radicalTheta; positivity
  rcases hθ.eq_or_lt with h | hp
  · rw [← h]
    simp
  apply (le_div_iff₀ hn).mp
  apply (mul_le_mul_iff_right₀ (pow_pos hp 2)).mp
  calc
    _ = (radicalTheta H f g ^ 2) ^ 2 := (sq _).symm
    _ ≤ _ := SharpRadical.row_lower H f g hg
    _ ≤ _ := mul_le_mul_of_nonneg_left (SharpRadical.row_bound H f g hf) hp.le
    _ = _ := by ring

end Four
