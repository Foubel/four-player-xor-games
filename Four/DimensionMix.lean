import Four.DimensionPure
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Convex combinations and randomizations of tensor strategies on fixed local bases. -/

noncomputable section
namespace Four
open scoped BigOperators
open Dimension MeasureTheory

variable {A : Type} [AddCommGroup A] [Fintype A]
  {P : Fin 4 → A × A →+ A} {s : A × A → ℂ} {B : ℝ}
  {D : Fin 4 → Type} [∀ i, Fintype (D i)]

/-- Arbitrary finite mixtures. The state and matrices may both depend on the draw. -/
theorem dimension_mixture (hB : BiasBound P s B) (h₀ : 0 ≤ B)
    {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (ψ : Ω → (∀ i, D i) → ℂ) (hψ : ∀ j, Normalized (ψ j))
    (M : Ω → Measurements A D) (hM : ∀ j i u x y, ‖M j i u x y‖ ≤ 1) :
    ‖𝔼 v, s v * ∑ j, (w j : ℂ) * correlation (ψ j) (M j) (fun i => P i v)‖ ≤
      B * ∏ i, (Fintype.card (D i) : ℝ) := by
  let a (j : Ω) := 𝔼 v, s v * correlation (ψ j) (M j) (fun i => P i v)
  have he : (𝔼 v, s v * ∑ j, (w j : ℂ) * correlation (ψ j) (M j) (fun i => P i v)) =
      ∑ j, (w j : ℂ) * a j := by
    simp only [Finset.mul_sum, Finset.expect_sum_comm, a, Finset.mul_expect]
    exact Finset.sum_congr rfl fun j _ => Finset.expect_congr rfl fun v _ => mul_left_comm _ _ _
  rw [he]
  calc
    _ ≤ ∑ j, w j * (B * ∏ i, (Fintype.card (D i) : ℝ)) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw j)]
      exact mul_le_mul_of_nonneg_left (dimension_bound hB h₀ _ (hψ j) _ (hM j)) (hw j)
    _ = _ := by rw [← Finset.sum_mul, ht, one_mul]

/-- An arbitrary probability law also works. Measurability of the signed
correlation suffices, as its uniform bound implies integrability. -/
theorem dimension_average (hB : BiasBound P s B) (h₀ : 0 ≤ B)
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ψ : Ω → (∀ i, D i) → ℂ) (hψ : ∀ j, Normalized (ψ j))
    (M : Ω → Measurements A D) (hM : ∀ j i u x y, ‖M j i u x y‖ ≤ 1)
    (hmeas : AEStronglyMeasurable
      (fun j => 𝔼 v, s v * correlation (ψ j) (M j) (fun i => P i v)) μ) :
    Integrable (fun j => 𝔼 v, s v * correlation (ψ j) (M j) (fun i => P i v)) μ ∧
    ‖∫ j, (𝔼 v, s v * correlation (ψ j) (M j) (fun i => P i v)) ∂μ‖ ≤
      B * ∏ i, (Fintype.card (D i) : ℝ) := by
  have hb : ∀ᵐ j ∂μ, ‖𝔼 v, s v * correlation (ψ j) (M j) (fun i => P i v)‖ ≤
      B * ∏ i, (Fintype.card (D i) : ℝ) :=
    Filter.Eventually.of_forall fun j => dimension_bound hB h₀ _ (hψ j) _ (hM j)
  exact ⟨(integrable_const _).mono' hmeas hb,
    by simpa using norm_integral_le_of_norm_le_const hb⟩

end Four
