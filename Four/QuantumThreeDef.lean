import Four.Base
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

/-! Three-player strategies on a common complex inner-product space. The
commuting-operator model includes tensor strategies by letting each local
observable act trivially on the other tensor factors. No finite-dimensional
or attainment assumption is used in the approximate relations. -/
noncomputable section
namespace Four.Three
open scoped BigOperators Classical InnerProductSpace

/-- A common state and three families of unitary involutions, commuting
between different players. -/
structure Strategy (X Y Z H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  ψ : H
  norm_ψ : ‖ψ‖ = 1
  A : X → H ≃ₗᵢ[ℂ] H
  B : Y → H ≃ₗᵢ[ℂ] H
  C : Z → H ≃ₗᵢ[ℂ] H
  binaryA : ∀ x, A x * A x = 1
  binaryB : ∀ y, B y * B y = 1
  binaryC : ∀ z, C z * C z = 1
  ab : ∀ x y, Commute (A x) (B y)
  ac : ∀ x z, Commute (A x) (C z)
  bc : ∀ y z, Commute (B y) (C z)

variable {E X Y Z : Type}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Strategy.clause (D : Strategy X Y Z H) (a : E → X) (b : E → Y) (c : E → Z)
    (e : E) : H ≃ₗᵢ[ℂ] H := D.A (a e) * D.B (b e) * D.C (c e)

def Strategy.residual (D : Strategy X Y Z H) (a : E → X) (b : E → Y) (c : E → Z)
    (s : E → ℂ) (e : E) : ℝ := ‖D.clause a b c e D.ψ - s e • D.ψ‖

/-- Winning probability on one clause from the signed product expectation. -/
def Strategy.win (D : Strategy X Y Z H) (a : E → X) (b : E → Y) (c : E → Z)
    (s : E → ℂ) (e : E) : ℝ :=
  (1 + (s e * inner ℂ D.ψ (D.clause a b c e D.ψ)).re) / 2

/-- The state space and the strategy may depend on the tolerance. -/
def Approx (a : E → X) (b : E → Y) (c : E → Z) (s : E → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (D : Strategy X Y Z H), ∀ e, D.residual a b c s e ≤ ε

/-- Supremal success one, in epsilon form, under the weights p. -/
def SupOne [Fintype E] (a : E → X) (b : E → Y) (c : E → Z) (s : E → ℂ) (p : E → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (D : Strategy X Y Z H), 1 - δ < ∑ e, p e * D.win a b c s e

/-- The normalized question word using the reference clause e₀. -/
def delta (a : E → X) (e₀ : E) : FreeGroup E →* FreeGroup X :=
  FreeGroup.lift fun e => FreeGroup.of (a e) * (FreeGroup.of (a e₀))⁻¹

def signUnit (z : ℂ) (hz : Sign z) : ℂˣ :=
  Units.mk0 z (by rcases hz with rfl | rfl <;> simp)

@[simp] theorem signUnit_val (z : ℂ) (hz : Sign z) : ↑(signUnit z hz) = z := rfl

theorem Strategy.exact_approx (D : Strategy X Y Z H) {a : E → X} {b : E → Y} {c : E → Z}
    {s : E → ℂ} (h : ∀ e, D.clause a b c e D.ψ = s e • D.ψ) : Approx a b c s := by
  intro ε hε
  refine ⟨H, inferInstance, inferInstance, D, ?_⟩
  intro e
  simpa [Strategy.residual, h] using hε.le

end Four.Three
