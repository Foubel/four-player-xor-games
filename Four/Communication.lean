import Four.Quantitative
import Four.QuantumClassical

/-! Communication corollary with an output local to the designated player.
The state dimension in SixBit is per independent copy. -/
noncomputable section
namespace Four
open scoped BigOperators Classical
open Blackboard Quantum

def ClassicalCost {d : ℕ} (G : Instance d) (r : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (R : Mix G.A ι) (k : ℕ), R.Budget (proj G.T) k →
    (R.meanError (proj G.T) G.s ≤ 1 / 3 → r * d - Real.log 3 / Real.log 2 ≤ k) ∧
    ((∀ z, R.error z (totalSign (proj G.T) G.s z) ≤ 1 / 3) →
        r * d - Real.log 3 / Real.log 2 ≤ k)

/-- All advantages concern one and the same sequence of games. -/
theorem communication : ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 0 < d → Even d →
    ∃ G : Instance d, BiasBound (proj G.T) G.s ((2:ℝ)^(-c * d)) ∧
      PerfectExt (proj G.T) G.s ∧ SixBit (proj G.T) G.s ∧ ClassicalCost G c := by
  obtain ⟨c,hc,h⟩ := exponential_family
  refine ⟨c,hc,fun d hd he => ?_⟩
  obtain ⟨G,hG,hB⟩ := h d hd he
  refine ⟨G,hB,hG.1,hG.1.six_bits G.pairs G.sign, ?_⟩
  intro ι _ R k hk
  rw [neg_mul] at hB
  exact ⟨R.promise_bits hB G.sign hk, R.total_bits G.pairs hB G.sign hk⟩
end Four
