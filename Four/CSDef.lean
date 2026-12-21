import Four.Base

/-! Eighth moment of the Gowers norm and the quantitative hypothesis used by CS. -/
noncomputable section
namespace Four
open scoped BigOperators ComplexConjugate

variable {A : Type} [AddCommGroup A]

def dMul (h : A) (f : A → ℂ) (x : A) : ℂ := f (x + h) * conj (f x)

def u3 [Fintype A] (f : A → ℂ) : ℝ :=
  (𝔼 h : A, 𝔼 k : A, 𝔼 l : A, 𝔼 x : A, dMul l (dMul k (dMul h f)) x).re

def invU3 (A : Type) [AddCommGroup A] [Fintype A] (c : ℝ) (p : ℕ) : Prop :=
  ∀ (f : A → ℂ) (δ : ℝ), (∀ x, ‖f x‖ ≤ 1) → 0 < δ → δ ≤ 1 / 2 → δ ≤ u3 f →
    ∃ P : A → Ang, Quad P ∧ c * δ ^ p ≤ ‖𝔼 x : A, f x * e (P x)‖

end Four
