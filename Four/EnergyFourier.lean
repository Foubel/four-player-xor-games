import Four.EnergyBasic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! Parseval and the extraction of a frequency for each derivative. -/

noncomputable section
namespace Four.Energy
open scoped BigOperators ComplexConjugate Classical
open Finset

variable {A : Type} [AddCommGroup A] [Fintype A]

lemma sum_coef (f : A → ℂ) : (∑ ξ, coef f ξ) = f 0 := by
  simp_rw [coef, ← expect_sum_comm, ← Finset.mul_sum, ← map_sum, AddChar.sum_apply_eq_ite]
  refine Eq.trans ?_ (expect_boole_mul' f 0)
  refine expect_congr rfl fun x _ => ?_
  split <;> simp [mul_comm]

lemma parseval (f : A → ℂ) : (∑ ξ, ‖coef f ξ‖ ^ 2) = 𝔼 x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_expect]
  simp_rw [← deriv_coef, sum_coef]
  simp only [dMul, add_zero, Complex.mul_conj, Complex.sq_norm]

lemma exists_coef_ge_corr (f g : A → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ∃ ξ, (𝔼 h, ‖𝔼 x, f (x+h) * conj (g x)‖ ^ 2) ≤ ‖coef f ξ‖ ^ 2 := by
  obtain ⟨ξ, _, hξ⟩ := exists_max_image univ (fun ξ => ‖coef f ξ‖ ^ 2) univ_nonempty
  refine ⟨ξ, ?_⟩
  rw [← parseval]
  simp_rw [corr_coef, norm_mul, Complex.norm_conj, mul_pow]
  calc
    _ ≤ ∑ ψ, ‖coef f ξ‖ ^ 2 * ‖coef g ψ‖ ^ 2 :=
      sum_le_sum fun ψ hψ => mul_le_mul_of_nonneg_right (hξ ψ hψ) (sq_nonneg _)
    _ = ‖coef f ξ‖ ^ 2 * 𝔼 x, ‖g x‖ ^ 2 := by rw [← Finset.mul_sum, parseval]
    _ ≤ ‖coef f ξ‖ ^ 2 := by
      exact mul_le_of_le_one_right (sq_nonneg _)
        (expect_le univ_nonempty fun x _ => pow_le_one₀ (norm_nonneg _) (hg x))

lemma exists_freq (f : A → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ ξ : A → AddChar A ℂ, u3 f ≤ 𝔼 h, ‖coef (dMul h f) (ξ h)‖ ^ 2 := by
  choose ξ hξ using fun h => exists_coef_ge_corr (dMul h f) (dMul h f) (norm_deriv_le hf h)
  refine ⟨ξ, ?_⟩
  rw [u3_eq]
  exact expect_le_expect fun h _ => hξ h

end Four.Energy
