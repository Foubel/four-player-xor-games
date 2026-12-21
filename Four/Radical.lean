import Four.RadicalHS

/-! A fourth-moment lower bound for the size of the radical of a group of
modulated translations. All norms and inner products use uniform means. -/

noncomputable section
namespace Four
open scoped BigOperators ComplexConjugate Classical
open Finset

variable {A : Type} [AddCommGroup A] [Fintype A]
variable (H : AddSubgroup (A × AddChar A ℂ)) (f g : A → ℂ)

namespace Radical

/-- The averaged rank-one operator applied to `g`. -/
private def B (x : A) := 𝔼 z : H, conj (coeff f g z) * V z f x

private lemma theta_eq : (radicalTheta H f g : ℂ) = 𝔼 x, conj (g x) * B H f g x := by
  change (↑(𝔼 z : H, ‖coeff f g z‖ ^ 2) : ℂ) = _
  rw [Complex.ofReal_expect]
  symm
  simp_rw [B, mul_expect]
  rw [expect_comm]
  refine expect_congr rfl fun z _ => ?_
  rw [Complex.sq_norm, ← Complex.mul_conj]
  conv_rhs => lhs; unfold coeff
  rw [expect_mul]
  exact expect_congr rfl fun x _ => by ring

private lemma theta_sq_le (hg : ∀ x, ‖g x‖ ≤ 1) :
    radicalTheta H f g ^ 2 ≤ 𝔼 x, ‖B H f g x‖ ^ 2 := by
  have h := CS.normWeighted (fun x => conj (g x)) (B H f g)
    (fun x => by rw [Complex.norm_conj]; exact hg x)
  rwa [← theta_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h

private lemma conj_B (y : A) :
    conj (B H f g y) = 𝔼 x, conj (g x) * kernel H f x y := by
  simp_rw [B, kernel, CS.conjMean, map_mul, starRingEnd_self_apply, mul_expect]
  symm
  rw [expect_comm]
  refine expect_congr rfl fun z _ => ?_
  rw [coeff, expect_mul]
  exact expect_congr rfl fun x _ => by ring

private lemma apply_T (x : A) :
    (𝔼 y, f y * T H f g x y) = 𝔼 y, B H f g y * kernel H f x y := by
  simp_rw [T, B, mul_expect, expect_mul]
  rw [expect_comm]
  symm
  rw [expect_comm]
  refine expect_congr rfl fun z _ => ?_
  refine Fintype.expect_equiv (Equiv.addRight z.val.1) _ _ fun y => ?_
  simp only [W, V, Equiv.coe_addRight, add_sub_cancel_right]
  ring

private lemma norm_B_eq :
    (↑(𝔼 y, ‖B H f g y‖ ^ 2) : ℂ) =
      𝔼 x, conj (g x) * (𝔼 y, f y * T H f g x y) := by
  simp_rw [Complex.ofReal_expect, Complex.sq_norm, ← Complex.mul_conj, conj_B, apply_T, mul_expect]
  rw [expect_comm]
  exact expect_congr rfl fun x _ => expect_congr rfl fun y _ => by ring

theorem hs_lower (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    radicalTheta H f g ^ 4 ≤ 𝔼 x, 𝔼 y, ‖T H f g x y‖ ^ 2 := by
  rw [show 4 = 2 * 2 by rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (theta_sq_le H f g hg) 2).trans ?_
  rw [← sq_abs, ← Real.norm_eq_abs, ← Complex.norm_real, norm_B_eq]
  refine (CS.normWeighted (fun x => conj (g x)) _ (fun x => by
    rw [Complex.norm_conj]; exact hg x)).trans ?_
  exact expect_le_expect fun x _ => CS.normWeighted f (T H f g x) hf

end Radical

/-- A large average correlation forces the radical to have polynomial density.
The proof uses scalar kernels and translation of finite averages. -/
theorem radical_bound (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    radicalTheta H f g ^ 4 * (Nat.card H : ℝ) ≤ Nat.card (radical H) := by
  have hpos : (0 : ℝ) < Nat.card H := by exact_mod_cast (Nat.card_pos (α := H))
  exact (le_div_iff₀ hpos).mp ((Radical.hs_lower H f g hf hg).trans
    (Radical.hs_upper H f g hf hg))

end Four
