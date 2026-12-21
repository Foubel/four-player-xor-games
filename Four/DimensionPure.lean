import Four.QuantumDef
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A bound on tensor strategies from the bias against all complex contractions.
The local bases may differ. The tensor entries use row, then column. -/

noncomputable section
namespace Four
open scoped BigOperators ComplexConjugate

namespace Dimension

variable {X : Type} [Fintype X]

def Normalized (ψ : X → ℂ) : Prop := ∑ x, conj (ψ x) * ψ x = 1

theorem norm_sq_sum {ψ : X → ℂ} (hψ : Normalized ψ) : ∑ x, ‖ψ x‖ ^ 2 = 1 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.conj_mul', Complex.ofReal_one]
  exact hψ

theorem l1_sq {ψ : X → ℂ} (hψ : Normalized ψ) :
    (∑ x, ‖ψ x‖) ^ 2 ≤ (Fintype.card X : ℝ) := by
  simpa [norm_sq_sum hψ] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : X => (1 : ℝ)) (fun x => ‖ψ x‖)

theorem quadratic_bound (ψ : X → ℂ) (z : X → X → ℂ) {B : ℝ}
    (hz : ∀ x y, ‖z x y‖ ≤ B) :
    ‖∑ x, ∑ y, conj (ψ x) * z x y * ψ y‖ ≤ B * (∑ x, ‖ψ x‖) ^ 2 := by
  calc
    _ ≤ ∑ x, ∑ y, B * ‖ψ x‖ * ‖ψ y‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_conj, mul_comm ‖ψ x‖]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hz x y) (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
      ring

variable {A : Type} {D : Fin 4 → Type} [∀ i, Fintype (D i)]

abbrev Measurements (A : Type) (D : Fin 4 → Type) :=
  ∀ i, A → D i → D i → ℂ

/-- The tensor expectation in a product basis. The definition specializes to
`qCorrelation` when all four bases are `QLocal A`. -/
def correlation (ψ : (∀ i, D i) → ℂ) (M : Measurements A D) (z : Fin 4 → A) : ℂ :=
  ∑ x, conj (ψ x) * ∑ y, (∏ i, M i (z i) (x i) (y i)) * ψ y

variable [AddCommGroup A] [Fintype A]
  {P : Fin 4 → A × A →+ A} {s : A × A → ℂ} {B : ℝ}

/-- Applying the complex bias bound once per pair of basis indices. -/
theorem l1_bound (hB : BiasBound P s B) (ψ : (∀ i, D i) → ℂ)
    (M : Measurements A D) (hM : ∀ i u x y, ‖M i u x y‖ ≤ 1) :
    ‖𝔼 v, s v * correlation ψ M (fun i => P i v)‖ ≤ B * (∑ x, ‖ψ x‖) ^ 2 := by
  let z (x y : ∀ i, D i) := 𝔼 v, s v * ∏ i, M i (P i v) (x i) (y i)
  have he : (𝔼 v, s v * correlation ψ M (fun i => P i v)) =
      ∑ x, ∑ y, conj (ψ x) * z x y * ψ y := by
    simp only [correlation, Finset.mul_sum, Finset.expect_sum_comm, z,
      Finset.mul_expect, Finset.expect_mul]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    exact Finset.expect_congr rfl fun v _ => by ring
  rw [he]
  exact quadratic_bound ψ z fun x y =>
    hB (fun i u => M i u (x i) (y i)) (fun i u => hM i u _ _)

end Dimension
open Dimension

variable {A : Type} [AddCommGroup A] [Fintype A]
  {P : Fin 4 → A × A →+ A} {s : A × A → ℂ} {B : ℝ}
  {D : Fin 4 → Type} [∀ i, Fintype (D i)]

/-- Dimension bound for arbitrary local matrices with entries of modulus at most one. -/
theorem dimension_bound (hB : BiasBound P s B) (h₀ : 0 ≤ B)
    (ψ : (∀ i, D i) → ℂ) (hψ : Normalized ψ)
    (M : Measurements A D) (hM : ∀ i u x y, ‖M i u x y‖ ≤ 1) :
    ‖𝔼 v, s v * correlation ψ M (fun i => P i v)‖ ≤
      B * ∏ i, (Fintype.card (D i) : ℝ) := by
  refine (l1_bound hB ψ M hM).trans (mul_le_mul_of_nonneg_left ?_ h₀)
  simpa only [Fintype.card_pi, Nat.cast_prod] using l1_sq hψ

end Four
