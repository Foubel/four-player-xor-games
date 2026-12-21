import Four.DimensionEntries
import Four.DimensionMix
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! A positive achieved bias forces a lower bound on the sum of local
base-two logarithmic dimensions. -/

noncomputable section
namespace Four
open scoped BigOperators
open Dimension

variable {A : Type} [AddCommGroup A] [Fintype A]
  {P : Fin 4 → A × A →+ A} {s : A × A → ℂ}
  {D : Fin 4 → Type} [∀ i, Fintype (D i)]
  {c δ : ℝ} {d : ℕ}

/-- Positivity of the achieved bias already excludes any zero local dimension. -/
theorem Dimension.log_bound (D : Fin 4 → Type) [∀ i, Fintype (D i)] (hδ : 0 < δ)
    (h : δ ≤ (2 : ℝ) ^ (-c * d) * ∏ i, (Fintype.card (D i) : ℝ)) :
    c * d + Real.log δ / Real.log 2 ≤ ∑ i, Real.log (Fintype.card (D i)) / Real.log 2 := by
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have he := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-c * d)
  have hn := (pos_of_mul_pos_right (hδ.trans_le h) he.le).ne'
  have hl := Real.log_le_log hδ h
  rw [Real.log_mul he.ne' hn, Real.log_rpow (by norm_num),
    Real.log_prod (Finset.prod_ne_zero_iff.mp hn)] at hl
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, le_div_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  linarith

theorem dimension_log (hB : BiasBound P s ((2 : ℝ) ^ (-c * d)))
    (ψ : (∀ i, D i) → ℂ) (hψ : Normalized ψ)
    (M : Measurements A D) (hM : ∀ i u x y, ‖M i u x y‖ ≤ 1) (hδ : 0 < δ)
    (ha : δ ≤ ‖𝔼 v, s v * correlation ψ M (fun i => P i v)‖) :
    c * d + Real.log δ / Real.log 2 ≤ ∑ i, Real.log (Fintype.card (D i)) / Real.log 2 :=
  log_bound D hδ (ha.trans (dimension_bound hB (by positivity) ψ hψ M hM))

theorem dimension_log_mixture (hB : BiasBound P s ((2 : ℝ) ^ (-c * d)))
    {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ j, 0 ≤ w j) (ht : ∑ j, w j = 1)
    (ψ : Ω → (∀ i, D i) → ℂ) (hψ : ∀ j, Normalized (ψ j))
    (M : Ω → Measurements A D) (hM : ∀ j i u x y, ‖M j i u x y‖ ≤ 1) (hδ : 0 < δ)
    (ha : δ ≤ ‖𝔼 v, s v * ∑ j, (w j : ℂ) * correlation (ψ j) (M j) (fun i => P i v)‖) :
    c * d + Real.log δ / Real.log 2 ≤ ∑ i, Real.log (Fintype.card (D i)) / Real.log 2 :=
  log_bound D hδ (ha.trans (dimension_mixture hB (by positivity) w hw ht ψ hψ M hM))

end Four
