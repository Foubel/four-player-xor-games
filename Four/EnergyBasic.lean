import Four.CSDef
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Linarith

/-! The second Gowers moment, autocorrelation, and a trilinear estimate. -/

noncomputable section
namespace Four.Energy
open scoped BigOperators ComplexConjugate Classical
open Finset

variable {A : Type} [AddCommGroup A]

lemma norm_deriv_le {f : A → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (h x : A) :
    ‖dMul h f x‖ ≤ 1 := by
  rw [dMul, norm_mul, Complex.norm_conj]
  exact (mul_le_mul_of_nonneg_right (hf _) (norm_nonneg _)).trans (by simpa using hf x)

lemma deriv_comm (f : A → ℂ) (h k x : A) :
    dMul k (dMul h f) x = dMul h (dMul k f) x := by
  simp only [dMul, map_mul, starRingEnd_apply, star_star, add_right_comm x k h]
  ring

variable [Fintype A]

lemma expect_shift (f : A → ℂ) (x : A) : (𝔼 h, f (x + h)) = 𝔼 h, f h :=
  Fintype.expect_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)

lemma norm_expect_sq (f : A → ℂ) :
    (↑(‖𝔼 x, f x‖ ^ 2) : ℂ) = 𝔼 h, 𝔼 x, dMul h f x := by
  rw [Complex.sq_norm, ← Complex.mul_conj, expect_comm]
  simp_rw [dMul, ← expect_mul, expect_shift, ← mul_expect, ← map_expect (starRingEnd ℂ)]

def u2 (f : A → ℂ) : ℝ := 𝔼 h, ‖𝔼 x, dMul h f x‖ ^ 2

lemma u2_eq (f : A → ℂ) :
    (u2 f : ℂ) = 𝔼 h, 𝔼 k, 𝔼 x, dMul k (dMul h f) x := by
  simp_rw [u2, Complex.ofReal_expect, norm_expect_sq]

lemma u3_eq (f : A → ℂ) : u3 f = 𝔼 h, u2 (dMul h f) := by
  unfold u3
  simp_rw [← u2_eq, Complex.re_expect, Complex.ofReal_re]

lemma sq_mean_le (f : A → ℝ) : (𝔼 x, f x) ^ 2 ≤ 𝔼 x, f x ^ 2 := by
  simpa only [one_mul, one_pow, Fintype.expect_one] using
    expect_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) f

lemma pow_four_mean_le (f : A → ℂ) : ‖𝔼 x, f x‖ ^ 4 ≤ 𝔼 x, ‖f x‖ ^ 4 := by
  calc
    _ ≤ (𝔼 x, ‖f x‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) (RCLike.norm_expect_le (K := ℂ)) _
    _ = ((𝔼 x, ‖f x‖) ^ 2) ^ 2 := (pow_mul _ 2 2)
    _ ≤ (𝔼 x, ‖f x‖ ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (sq_mean_le _) _
    _ ≤ 𝔼 x, (‖f x‖ ^ 2) ^ 2 := sq_mean_le _
    _ = _ := by simp_rw [← pow_mul]

omit [AddCommGroup A] in
lemma weighted_mean_le (f g : A → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖𝔼 x, f x * g x‖ ≤ 𝔼 x, ‖g x‖ := by
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect fun x _ => ?_)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (hf x) (norm_nonneg _)).trans (one_mul _).le

lemma trilinear_sq (f g : A → ℂ) :
    (↑(𝔼 x, ‖𝔼 h, f (x+h) * g h‖ ^ 2) : ℂ) =
      𝔼 r, (𝔼 x, dMul r f x) * (𝔼 h, dMul r g h) := by
  simp_rw [Complex.ofReal_expect, norm_expect_sq]
  rw [expect_comm]
  refine expect_congr rfl fun r _ => ?_
  rw [expect_comm, mul_expect]
  refine expect_congr rfl fun h _ => ?_
  rw [expect_mul]
  refine Fintype.expect_equiv (Equiv.addRight h) _ _ fun x => ?_
  simp only [dMul, Equiv.coe_addRight, add_assoc, map_mul]
  ring

lemma trilinear_le (f g : A → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖𝔼 h, (𝔼 x, dMul h f x) * g h‖ ^ 4 ≤ u2 g := by
  have he : (𝔼 h, (𝔼 x, dMul h f x) * g h) =
      𝔼 x, conj (f x) * (𝔼 h, f (x+h) * g h) := by
    simp_rw [expect_mul, mul_expect]
    rw [expect_comm]
    refine expect_congr rfl fun x _ => expect_congr rfl fun h _ => ?_
    unfold dMul
    ring
  have h1 : (𝔼 x, ‖𝔼 h, f (x+h) * g h‖ ^ 2) ≤ 𝔼 r, ‖𝔼 h, dMul r g h‖ := by
    have h2 := weighted_mean_le (fun r => 𝔼 x, dMul r f x) (fun r => 𝔼 h, dMul r g h)
      (fun r => (RCLike.norm_expect_le (K := ℂ)).trans
        (expect_le univ_nonempty (fun x _ => norm_deriv_le hf r x)))
    rw [← trilinear_sq, Complex.norm_real, Real.norm_eq_abs] at h2
    exact (le_abs_self _).trans h2
  rw [he, show 4 = 2 * 2 by rfl, pow_mul]
  refine le_trans (pow_le_pow_left₀ (sq_nonneg _) ?_ 2) (sq_mean_le _)
  refine le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) ((sq_mean_le _).trans h1)
  exact weighted_mean_le (fun x => conj (f x)) _ (fun x => by simpa using hf x)

/-- Normalized Fourier coefficient. -/
def coef (f : A → ℂ) (ξ : AddChar A ℂ) : ℂ := 𝔼 x, f x * conj (ξ x)

lemma corr_coef (f g : A → ℂ) (ξ : AddChar A ℂ) :
    coef (fun h => 𝔼 x, f (x+h) * conj (g x)) ξ = coef f ξ * conj (coef g ξ) := by
  unfold coef
  rw [map_expect (starRingEnd ℂ), Fintype.expect_mul_expect]
  simp_rw [expect_mul]
  rw [expect_comm, expect_comm (f := fun y x => f y * conj (ξ y) * conj (g x * conj (ξ x)))]
  refine expect_congr rfl fun x _ => ?_
  refine Fintype.expect_equiv (Equiv.addLeft x) _ _ fun h => ?_
  have hξ : conj (ξ x) * ξ x = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ξ.norm_apply, one_pow,
      Complex.ofReal_one]
  simp only [Equiv.coe_addLeft, AddChar.map_add_eq_mul, map_mul, starRingEnd_apply, star_star]
  calc
    _ = _ * (conj (ξ x) * ξ x) := (mul_one _).symm.trans (congrArg _ hξ.symm)
    _ = _ := by simp only [starRingEnd_apply]; ring

lemma deriv_coef (f : A → ℂ) (ξ : AddChar A ℂ) :
    coef (fun h => 𝔼 x, dMul h f x) ξ = (↑(‖coef f ξ‖ ^ 2) : ℂ) := by
  simp only [dMul, corr_coef, Complex.sq_norm, Complex.mul_conj]

lemma norm_coef_le_one {f : A → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (ξ : AddChar A ℂ) :
    ‖coef f ξ‖ ≤ 1 := by
  refine (weighted_mean_le f (fun x => conj (ξ x)) hf).trans ?_
  simp only [Complex.norm_conj, ξ.norm_apply, Fintype.expect_one, le_rfl]

end Four.Energy
