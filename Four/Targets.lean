import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Four.QuantumDef

/-! Specifications fixed before assembling the proof. A strategy receives only its own
question. The referee samples the two hidden inputs independently and uniformly.
We bound *all* complex contractions, a strengthening of the classical sign bound.
The exponent 1024 is exact, with a witness of order 1024. -/
noncomputable section
namespace Four

structure Instance (d : ℕ) where
  A : Type
  grp : AddCommGroup A
  fin : Fintype A
  size : @Fintype.card A fin = 2 ^ (56 * d)
  kills : ∀ a : A, (1024 : ℕ) • a = 0
  exactOrder : ∃ a : A, addOrderOf a = 1024
  T : A →+ A
  s : A × A → ℂ
  sign : ∀ v, Sign (s v)
  pairs : PairBij (proj T)
  perfect : Perfect (proj T) s

attribute [instance] Instance.grp Instance.fin

def Qualitative : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → 0 < d → Even d →
    ∃ G : Instance d, BiasBound (proj G.T) G.s ε

def Quantitative : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 0 < d → Even d →
    ∃ G : Instance d, BiasBound (proj G.T) G.s ((2 : ℝ) ^ (-c * d))

end Four
