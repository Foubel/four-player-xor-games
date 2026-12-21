import Four.ExpectedPrefix
import Four.ExpectedMix
import Four.Communication

/-! Classical communication lower bounds for the same family with arbitrary
random-tape laws and with either a bounded or an expected bit budget. -/

noncomputable section
namespace Four
open Blackboard Quantum MeasureTheory

universe u

/-- Either a uniform-promise mean error guarantee or a pointwise guarantee
on the total extension suffices. The two budget conclusions are independent. -/
def ExpectedClassicalCost {d : ℕ} (G : Instance d) (r : ℝ) : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Blackboard.Tree G.A), ErrorMeasurable μ T (proj G.T) G.s →
    (expectedError μ T (proj G.T) G.s ≤ 1 / 3 ∨
      ∀ z, errorAt μ T z (totalSign (proj G.T) G.s z) ≤ 1 / 3) →
    (∀ k : ℕ, (∀ᵐ a ∂μ, ∀ v, (T a).bits (questions (proj G.T) v) ≤ k) →
      r * d - Real.log 3 / Real.log 2 ≤ k) ∧
    (CostIntegrable μ T (proj G.T) →
      r * d - Real.log 6 / Real.log 2 ≤ 12 * expectedCost μ T (proj G.T))

theorem Instance.expected_classical {d : ℕ} (G : Instance d) {r : ℝ}
    (hB : BiasBound (proj G.T) G.s ((2 : ℝ)^(-r * d))) : ExpectedClassicalCost.{u} G r := by
  intro Ω _ μ _ T hm he
  rw [neg_mul] at hB
  rcases he with he | he
  · exact ⟨fun _ hk => bounded_promise_bits hm hB G.sign hk he,
      fun hc => expected_promise_bits hm hc hB G.sign he⟩
  · exact ⟨fun _ hk => bounded_total_bits hm G.pairs hB G.sign hk he,
      fun hc => expected_total_bits hm hc G.pairs hB G.sign he⟩

/-- Simultaneous separation against bounded and expected classical budgets,
with the same rate and the same games as the original communication result. -/
theorem expected_communication : ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 0 < d → Even d →
    ∃ G : Instance d, BiasBound (proj G.T) G.s ((2:ℝ)^(-c * d)) ∧
      PerfectExt (proj G.T) G.s ∧ SixBit (proj G.T) G.s ∧
      ClassicalCost G c ∧ ExpectedClassicalCost.{u} G c := by
  obtain ⟨c,hc,h⟩ := communication
  refine ⟨c,hc,fun d hd he => ?_⟩
  obtain ⟨G,hB,hG,hs,hk⟩ := h d hd he
  exact ⟨G,hB,hG,hs,hk,G.expected_classical hB⟩

end Four
