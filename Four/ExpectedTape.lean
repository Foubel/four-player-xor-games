import Four.ExpectedTree
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Classical protocols on arbitrary probability spaces of public and private
tapes. Only the cost and error indicators on promised inputs enter the
measurability hypotheses. There is no uniform bound on tree depths. -/

noncomputable section
namespace Four.Blackboard
open scoped BigOperators Classical
open Quantum MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {A : Type}

/-- Per-input error averaged over all tapes, using one input-independent law. -/
def errorAt (μ : Measure Ω) (T : Ω → Tree A) (z : Fin 4 → A) (t : ℂ) : ℝ :=
  ∫ r, (T r).mistake z t ∂μ

/-- Per-input expected communication, in bits. -/
def costAt (μ : Measure Ω) (T : Ω → Tree A) (z : Fin 4 → A) : ℝ :=
  ∫ r, ((T r).bits z : ℝ) ∂μ

variable {μ : Measure Ω} {T : Ω → Tree A}

/-- Measurability of a local answer suffices for measurability of its mistake. -/
lemma measurable_mistake {z : Fin 4 → A} (t : ℂ)
    (h : AEMeasurable (fun r => (T r).answer z) μ) :
    AEMeasurable (fun r => (T r).mistake z t) μ := by
  have hm : Measurable (fun x : ℂ => if x = t then (0 : ℝ) else 1) :=
    Measurable.ite (measurableSet_eq_fun measurable_id measurable_const)
      measurable_const measurable_const
  exact hm.comp_aemeasurable h

private theorem truncate_measurable {z : Fin 4 → A} {t : ℂ}
    (hm : AEMeasurable (fun r => (T r).mistake z t) μ)
    (hc : Integrable (fun r => ((T r).bits z : ℝ)) μ) (k : ℕ) :
    AEMeasurable (fun r => ((T r).truncate k).mistake z t) μ := by
  have he : Measurable (fun p : ℝ × ℝ =>
      if p.1 ≤ k then p.2 else if bitSign true = t then 0 else 1) :=
    Measurable.ite (measurableSet_le measurable_fst measurable_const)
      measurable_snd measurable_const
  simp only [Tree.mistake_truncate]
  exact he.comp_aemeasurable (hc.aemeasurable.prodMk hm)

private theorem integrable_mistake [IsProbabilityMeasure μ] {z : Fin 4 → A} {t : ℂ}
    (hm : AEMeasurable (fun r => (T r).mistake z t) μ) :
    Integrable (fun r => (T r).mistake z t) μ := by
  apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro r
  rw [Real.norm_of_nonneg ((T r).mistake_nonneg _ _)]
  exact (T r).mistake_le_one _ _

private theorem errorAt_truncate [IsProbabilityMeasure μ] {z : Fin 4 → A} {t : ℂ}
    (hm : AEMeasurable (fun r => (T r).mistake z t) μ)
    (hc : Integrable (fun r => ((T r).bits z : ℝ)) μ) (k : ℕ) :
    errorAt μ (fun r => (T r).truncate k) z t ≤ errorAt μ T z t + costAt μ T z / (k + 1) := by
  have he := integrable_mistake hm
  have ht := integrable_mistake (T := fun r => (T r).truncate k) (truncate_measurable hm hc k)
  have h := integral_mono ht (he.add (hc.div_const (k+1))) (fun r =>
    (T r).mistake_truncate_le k z t)
  simp only [Pi.add_apply] at h
  rw [integral_add he (hc.div_const (k+1)), integral_div] at h
  exact h

variable [AddCommGroup A] [Fintype A]

def expectedError (μ : Measure Ω) (T : Ω → Tree A)
    (P : Fin 4 → A × A →+ A) (s : A × A → ℂ) : ℝ :=
  𝔼 v, errorAt μ T (questions P v) (s v)

def expectedCost (μ : Measure Ω) (T : Ω → Tree A) (P : Fin 4 → A × A →+ A) : ℝ :=
  𝔼 v, costAt μ T (questions P v)

def ErrorMeasurable (μ : Measure Ω) (T : Ω → Tree A)
    (P : Fin 4 → A × A →+ A) (s : A × A → ℂ) : Prop :=
  ∀ v, AEMeasurable (fun r => (T r).mistake (questions P v) (s v)) μ

def CostIntegrable (μ : Measure Ω) (T : Ω → Tree A) (P : Fin 4 → A × A →+ A) : Prop :=
  ∀ v, Integrable (fun r => ((T r).bits (questions P v) : ℝ)) μ

variable {P : Fin 4 → A × A →+ A} {s : A × A → ℂ} {B : ℝ}

theorem expectedCost_nonneg (μ : Measure Ω) (T : Ω → Tree A) (P : Fin 4 → A × A →+ A) :
    0 ≤ expectedCost μ T P := by
  apply Finset.expect_nonneg
  intro v _
  exact integral_nonneg (fun _ => Nat.cast_nonneg _)

omit [Fintype A] in
theorem ErrorMeasurable.truncate (hm : ErrorMeasurable μ T P s) (hc : CostIntegrable μ T P)
    (k : ℕ) : ErrorMeasurable μ (fun r => (T r).truncate k) P s :=
  fun v => truncate_measurable (hm v) (hc v) k

variable [IsProbabilityMeasure μ]

theorem expected_truncate (hm : ErrorMeasurable μ T P s) (hc : CostIntegrable μ T P) (k : ℕ) :
    expectedError μ (fun r => (T r).truncate k) P s ≤
      expectedError μ T P s + expectedCost μ T P / (k+1) := by
  unfold expectedError expectedCost
  rw [Finset.expect_div, ← Finset.expect_add_distrib]
  exact Finset.expect_le_expect (fun v _ => errorAt_truncate (hm v) (hc v) k)

theorem expected_truncate_twelve (hm : ErrorMeasurable μ T P s) (hc : CostIntegrable μ T P) :
    expectedError μ (fun r => (T r).truncate ⌊12 * expectedCost μ T P⌋₊) P s ≤
      expectedError μ T P s + 1 / 12 :=
  (expected_truncate hm hc _).trans (add_le_add le_rfl (cutoff_penalty _))

omit [IsProbabilityMeasure μ] in
/-- Integration commutes with the finite uniform input average. -/
private theorem avg_integral {ι : Type} [Fintype ι] (f : ι → Ω → ℝ)
    (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun r => 𝔼 i, f i r) μ ∧
    (∫ r, (𝔼 i, f i r) ∂μ) = 𝔼 i, ∫ r, f i r ∂μ := by
  simp only [Fintype.expect_eq_sum_div_card]
  refine ⟨(integrable_finsetSum Finset.univ (f := f) fun i _ => hf i).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ (f := f) (fun i _ => hf i)]

/-- Almost-sure bounded cost on the promise suffices. No distribution or
measurability of the complete tree is required. -/
theorem bounded_advantage (hm : ErrorMeasurable μ T P s) (hB : BiasBound P s B)
    (hs : ∀ v, Sign (s v)) {k : ℕ}
    (hk : ∀ᵐ r ∂μ, ∀ v, (T r).bits (questions P v) ≤ k) :
    1 - 2 * expectedError μ T P s ≤ (2 : ℝ)^k * B := by
  let f (v : A × A) (r : Ω) := (T r).mistake (questions P v) (s v)
  obtain ⟨hi,he⟩ := avg_integral f (μ := μ) (fun v => integrable_mistake (hm v))
  have h := integral_mono_ae ((integrable_const (1 : ℝ)).sub (hi.const_mul 2))
    (integrable_const ((2 : ℝ)^k * B)) (hk.mono fun r hr => (T r).promise_bound hB hs hr)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (integrable_const _) (hi.const_mul 2), integral_const_mul, he] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  exact h

end Four.Blackboard
