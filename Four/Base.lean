import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Common definitions for a four-player XOR game. Uniform finite means use 𝔼. -/
noncomputable section
namespace Four
open scoped BigOperators ComplexConjugate

abbrev Ang := AddCircle (1 : ℝ)
def e (t : Ang) : ℂ := (AddCircle.toCircle t : ℂ)
@[simp] theorem e_zero : e 0 = 1 := by simp [e]
theorem e_add (x y : Ang) : e (x + y) = e x * e y := by simp [e, AddCircle.toCircle_add]
theorem e_neg (x : Ang) : e (-x) = conj (e x) := by simp only [e, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
theorem e_sub (x y : Ang) : e (x - y) = e x * conj (e y) := by
  rw [sub_eq_add_neg, e_add, e_neg]
@[simp] theorem norm_e (t : Ang) : ‖e t‖ = 1 := by simp [e]
theorem e_injective : Function.Injective e := by
  intro x y h
  exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext h)

abbrev Bi (A : Type) [AddCommGroup A] := A →+ A →+ Ang

variable {A : Type} [AddCommGroup A]

def IsSymm (B : Bi A) := ∀ x y, B x y = B y x
def IsAlt (B : Bi A) := ∀ x, B x x = 0

/-- Polar form including the constant term of the phase. -/
def Polar (Q : A → Ang) (B : Bi A) : Prop :=
  ∀ x y, Q (x + y) - Q x - Q y + Q 0 = B x y

def Quad (Q : A → Ang) : Prop := ∃ B : Bi A, Polar Q B

def proj (T : A →+ A) (i : Fin 4) : A × A →+ A where
  toFun v := ![v.1, v.2, v.1 + v.2, v.1 + T v.2] i
  map_zero' := by fin_cases i <;> simp
  map_add' x y := by fin_cases i <;> simp <;> abel

def PairBij (P : Fin 4 → A × A →+ A) : Prop :=
  ∀ i j, i ≠ j → Function.Bijective (fun v => (P i v, P j v))

def Sign (z : ℂ) := z = 1 ∨ z = -1

def BiasBound [Fintype A] (P : Fin 4 → A × A →+ A) (s : A × A → ℂ) (b : ℝ) : Prop :=
  ∀ f : Fin 4 → A → ℂ, (∀ i x, ‖f i x‖ ≤ 1) →
    ‖𝔼 v : A × A, s v * ∏ i : Fin 4, f i (P i v)‖ ≤ b

end Four
