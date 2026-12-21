import Four.XORTensor

/-! The finite XOR model of Bannink et al. The joint law is on the full product
of the question alphabets. A Boolean true encodes a target of odd parity.
Every attainable payoff is a signed bias, and both optima are real suprema. -/
noncomputable section
namespace Four.XOR
open scoped BigOperators ComplexConjugate Classical
open Four.Dimension (Normalized)
open Four.Entangled (Binary)
open Filter Topology

structure Game (k : ℕ) where
  X : Fin k → Type
  fin : ∀ i, Fintype (X i)
  target : (∀ i, X i) → Bool
  law : (∀ i, X i) → ℝ
  nonneg : ∀ z, 0 ≤ law z
  mass : ∑ z, law z = 1

attribute [instance] Game.fin

variable {k : ℕ}

def toSign (b : Bool) : ℂ := if b then -1 else 1

theorem toSign_sign (b : Bool) : Sign (toSign b) := by
  cases b <;> simp [toSign, Sign]

theorem toSign_decode {z : ℂ} (h : Sign z) : toSign (decide (z = -1)) = z := by
  rcases h with rfl | rfl <;> norm_num [toSign]

namespace Game
variable (G : Game k)

abbrev Inputs := ∀ i, G.X i
abbrev Replies := ∀ i, G.X i → ℂ

def sign (x : G.Inputs) := toSign (G.target x)

theorem isSign (x : G.Inputs) : Sign (G.sign x) := toSign_sign _

def payoff (f : G.Inputs → ℂ) : ℝ := ∑ x, G.law x * (G.sign x * f x).re

def classValues : Set ℝ :=
  {b | ∃ f : G.Replies, (∀ i x, Sign (f i x)) ∧ b = G.payoff (fun z => ∏ i, f i (z i))}

def entValues : Set ℝ :=
  {b | ∃ (D : Fin k → Type) (_ : ∀ i, Fintype (D i))
    (ψ : (∀ i, D i) → ℂ) (M : Family G.X D),
      Normalized ψ ∧ (∀ i u, Binary (M i u)) ∧ b = G.payoff (correlation ψ M)}

def classicalBias : ℝ := sSup G.classValues
def entangledBias : ℝ := sSup G.entValues

theorem classValues_iff (b : ℝ) :
    b ∈ G.classValues ↔ ∃ f : ∀ i, G.X i → Bool,
      b = G.payoff (fun z => ∏ i, toSign (f i (z i))) := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    refine ⟨fun i x => decide (f i x = -1), ?_⟩
    simp only [toSign_decode (hf _ _)]
  · rintro ⟨f,rfl⟩
    exact ⟨fun i x => toSign (f i x), fun _ _ => toSign_sign _, rfl⟩

theorem payoff_le_one {f : G.Inputs → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) : G.payoff f ≤ 1 := by
  refine le_trans ?_ G.mass.le
  apply Finset.sum_le_sum
  intro z _
  apply mul_le_of_le_one_right (G.nonneg z)
  refine (Complex.re_le_norm _).trans ?_
  have h : ‖G.sign z‖ = 1 := by rcases G.isSign z with hs | hs <;> simp [hs]
  rw [norm_mul, h, one_mul]
  exact hf z

theorem classUpper : 1 ∈ upperBounds G.classValues := by
  rintro _ ⟨f,hf,rfl⟩
  apply G.payoff_le_one
  intro z
  rw [norm_prod]
  apply le_of_eq
  exact Finset.prod_eq_one (fun i _ => by rcases hf i (z i) with h | h <;> simp [h])

theorem entUpper : 1 ∈ upperBounds G.entValues := by
  rintro _ ⟨D,_,ψ,M,hψ,hM,rfl⟩
  exact G.payoff_le_one fun z => correlation_bound M hM z ψ hψ

theorem entNonempty : G.entValues.Nonempty := by
  let ψ : (Fin k → Unit) → ℂ := fun _ => 1
  let M : Family G.X (fun _ => Unit) := fun _ _ _ _ => 1
  refine ⟨_, fun _ => Unit, inferInstance, ψ, M, ?_, ?_, rfl⟩
  · simp [Normalized, ψ]
  · intro i u
    simp [Binary, M]

theorem entangledBias_le_one : G.entangledBias ≤ 1 :=
  csSup_le G.entNonempty G.entUpper

end Game

/-- At fixed player count k, one sequence of games with exactly perfect
entangled bias at each size and vanishing classical bias. -/
def Solvable (k : ℕ) : Prop :=
  ∃ G : ℕ → Game k, (∀ n, (G n).entangledBias = 1) ∧
    Tendsto (fun n => (G n).classicalBias) atTop (𝓝 0)

end Four.XOR
