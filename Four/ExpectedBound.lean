import Four.ExpectedTape

/-! Communication bounds under an arbitrary input-independent law on the
joint random tapes. Costs are averaged on the uniform promise even for the
lower bound on the total function. -/

noncomputable section
namespace Four.Blackboard
open scoped BigOperators Classical
open Quantum MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : Type} [AddCommGroup A] [Fintype A] {T : Ω → Tree A}
  {P : Fin 4 → A × A →+ A} {s : A × A → ℂ} {B d : ℝ} {k : ℕ}

theorem expected_advantage (hm : ErrorMeasurable μ T P s) (hc : CostIntegrable μ T P)
    (hB : BiasBound P s B) (hs : ∀ v, Sign (s v)) (k : ℕ) :
    1 - 2 * (expectedError μ T P s + expectedCost μ T P / (k+1)) ≤ (2 : ℝ)^k * B := by
  have hb : ∀ᵐ r ∂μ, ∀ v, ((T r).truncate k).bits (questions P v) ≤ k :=
    Filter.Eventually.of_forall fun r _ => (T r).truncate_bits k _
  refine le_trans ?_ (bounded_advantage (hm.truncate hc k) hB hs hb)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (expected_truncate hm hc k) (by norm_num)) _

/-- A fixed positive signed advantage suffices for a linear lower bound. -/
theorem expected_bias_bits (hm : ErrorMeasurable μ T P s) (hc : CostIntegrable μ T P)
    (hB : BiasBound P s ((2 : ℝ)^(-d))) (hs : ∀ v, Sign (s v))
    {η : ℝ} (hη : 0 < η) (he : η ≤ 1 - 2 * expectedError μ T P s) :
    η / 4 * (d - Real.log (2 / η) / Real.log 2) ≤ expectedCost μ T P :=
  expected_lower_of_bias (expectedCost_nonneg μ T P) hη he (expected_advantage hm hc hB hs)

/-- Bounded-cost version for arbitrary tapes. The cost guarantee is needed
only almost surely, and only on the promise. -/
theorem bounded_promise_bits (hm : ErrorMeasurable μ T P s)
    (hB : BiasBound P s ((2 : ℝ)^(-d))) (hs : ∀ v, Sign (s v))
    (hk : ∀ᵐ r ∂μ, ∀ v, (T r).bits (questions P v) ≤ k)
    (he : expectedError μ T P s ≤ 1 / 3) :
    d - Real.log 3 / Real.log 2 ≤ k := by
  apply logarithmic_lower
  linarith [bounded_advantage hm hB hs hk]

/-- Expected communication on the uniform promise. There is no deterministic
cost bound, and the tape law need not be discrete. -/
theorem expected_promise_bits (hm : ErrorMeasurable μ T P s) (hc : CostIntegrable μ T P)
    (hB : BiasBound P s ((2 : ℝ)^(-d))) (hs : ∀ v, Sign (s v))
    (he : expectedError μ T P s ≤ 1 / 3) :
    d - Real.log 6 / Real.log 2 ≤ 12 * expectedCost μ T P :=
  expected_lower_of_advantage (expectedCost_nonneg μ T P) he (expected_advantage hm hc hB hs)

omit [IsProbabilityMeasure μ] in
private theorem total_error_restrict (hP : PairBij P)
    (he : ∀ z, errorAt μ T z (totalSign P s z) ≤ 1 / 3) :
    expectedError μ T P s ≤ 1 / 3 := by
  calc
    _ ≤ 𝔼 _v : A × A, (1 / 3 : ℝ) := by
      apply Finset.expect_le_expect
      intro v _
      simpa only [total_on hP] using he (questions P v)
    _ = _ := Fintype.expect_const _

/-- Total-function lower bound under a worst-case error guarantee. -/
theorem expected_total_bits (hm : ErrorMeasurable μ T P s) (hc : CostIntegrable μ T P)
    (hP : PairBij P) (hB : BiasBound P s ((2 : ℝ)^(-d))) (hs : ∀ v, Sign (s v))
    (he : ∀ z, errorAt μ T z (totalSign P s z) ≤ 1 / 3) :
    d - Real.log 6 / Real.log 2 ≤ 12 * expectedCost μ T P :=
  expected_promise_bits hm hc hB hs (total_error_restrict hP he)

theorem bounded_total_bits (hm : ErrorMeasurable μ T P s) (hP : PairBij P)
    (hB : BiasBound P s ((2 : ℝ)^(-d))) (hs : ∀ v, Sign (s v))
    (hk : ∀ᵐ r ∂μ, ∀ v, (T r).bits (questions P v) ≤ k)
    (he : ∀ z, errorAt μ T z (totalSign P s z) ≤ 1 / 3) :
    d - Real.log 3 / Real.log 2 ≤ k :=
  bounded_promise_bits hm hB hs hk (total_error_restrict hP he)

omit [IsProbabilityMeasure μ] in
/-- A bound for the expectation separately on every input also bounds the
mean cost in the preceding lower bounds. -/
theorem expectedCost_le {C : ℝ} (hc : ∀ v, costAt μ T (questions P v) ≤ C) :
    expectedCost μ T P ≤ C := by
  calc
    _ ≤ 𝔼 _v : A × A, C := Finset.expect_le_expect fun v _ => hc v
    _ = _ := Fintype.expect_const _

end Four.Blackboard
