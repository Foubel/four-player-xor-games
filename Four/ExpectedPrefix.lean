import Four.ExpectedBound

/-! It suffices to realize each finite prefix of a randomized protocol on
the promised inputs. There need not be a finite tree for the protocol on all
inputs, and null sets of exceptional tapes may depend on the cutoff. -/

noncomputable section
namespace Four.Blackboard
open scoped BigOperators Classical
open Quantum MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {A : Type} [AddCommGroup A] {P : Fin 4 → A × A →+ A}
  {out : Ω → (Fin 4 → A) → ℂ} {cost : Ω → (Fin 4 → A) → ℕ}

/-- For each cutoff, almost every fixed tape gives a depth-bounded classical
tree that agrees in output and length on the promised runs already finished.
No condition is imposed on the behavior after this cutoff. -/
def HasPrefixes (μ : Measure Ω) (P : Fin 4 → A × A →+ A)
    (out : Ω → (Fin 4 → A) → ℂ) (cost : Ω → (Fin 4 → A) → ℕ) : Prop :=
  ∀ k : ℕ, ∀ᵐ r ∂μ, ∃ U : Tree A, U.depth ≤ k ∧
    ∀ v, cost r (questions P v) ≤ k →
      U.answer (questions P v) = out r (questions P v) ∧
      U.bits (questions P v) = cost r (questions P v)

omit [AddCommGroup A] in
lemma Tree.bits_truncate_on (U : Tree A) (k : ℕ) (z : Fin 4 → A) (h : U.bits z ≤ k) :
    (U.truncate k).bits z = U.bits z := by
  induction U generalizing k with
  | leaf i out => cases k <;> rfl
  | ask i send yes no hy hn =>
    cases k with
    | zero => simp [bits] at h
    | succ k =>
      cases hs : send (z i)
      · simp [bits, hs] at h
        simp [bits, truncate, hs, hn k h]
      · simp [bits, hs] at h
        simp [bits, truncate, hs, hy k h]

/-- Every random family of trees has the required prefixes. -/
theorem hasPrefixes_of_trees (μ : Measure Ω) (P : Fin 4 → A × A →+ A) (T : Ω → Tree A) :
    HasPrefixes μ P (fun r => (T r).answer) (fun r => (T r).bits) :=
  fun k => ae_of_all μ fun r => ⟨(T r).truncate k, (T r).depth_truncate k,
    fun _ h => ⟨(T r).answer_truncate k _ h, (T r).bits_truncate_on k _ h⟩⟩

variable [Fintype A]

/-- Countably many cutoffs can be handled on one full-measure set. On
each such tape the largest of the finitely many promised lengths suffices.
Tree selection need not be measurable. -/
theorem HasPrefixes.realize (h : HasPrefixes μ P out cost) :
    ∃ T : Ω → Tree A, ∀ᵐ r ∂μ, ∀ v,
      (T r).answer (questions P v) = out r (questions P v) ∧
      (T r).bits (questions P v) = cost r (questions P v) := by
  let Good (r : Ω) (U : Tree A) := ∀ v,
    U.answer (questions P v) = out r (questions P v) ∧
    U.bits (questions P v) = cost r (questions P v)
  have he : ∀ᵐ r ∂μ, ∃ U : Tree A, Good r U := by
    refine (ae_all_iff.mpr h).mono ?_
    intro r hr
    let m (v : A × A) := cost r (questions P v)
    obtain ⟨U,_,hu⟩ := hr (Finset.univ.sup m)
    exact ⟨U,fun v => hu v (Finset.le_sup (f := m) (Finset.mem_univ v))⟩
  let T (r : Ω) := if hr : ∃ U, Good r U then hr.choose else Tree.leaf 0 (fun _ => true)
  refine ⟨T,he.mono ?_⟩
  intro r hr
  change Good r (T r)
  rw [show T r = hr.choose from dite_eq_left hr]
  exact hr.choose_spec

/-- Expected-cost lower bound stated directly on the observable results of
the protocol. The output and length can be arbitrary on inputs off the
promise and on a null set of tapes. -/
theorem expected_prefix_bits [IsProbabilityMeasure μ] {s : A × A → ℂ} {d : ℝ}
    (h : HasPrefixes μ P out cost)
    (hm : ∀ v, AEMeasurable (fun r => out r (questions P v)) μ)
    (hc : ∀ v, Integrable (fun r => (cost r (questions P v) : ℝ)) μ)
    (hB : BiasBound P s ((2 : ℝ)^(-d))) (hs : ∀ v, Sign (s v))
    (he : (𝔼 v, ∫ r, (if out r (questions P v) = s v then (0 : ℝ) else 1) ∂μ) ≤ 1 / 3) :
    d - Real.log 6 / Real.log 2 ≤ 12 * (𝔼 v, ∫ r, (cost r (questions P v) : ℝ) ∂μ) := by
  obtain ⟨T,hT⟩ := h.realize
  have ha (v : A × A) : (fun r => (T r).answer (questions P v)) =ᵐ[μ]
      (fun r => out r (questions P v)) := hT.mono fun _ hr => (hr v).1
  have hb (v : A × A) : (fun r => ((T r).bits (questions P v) : ℝ)) =ᵐ[μ]
      (fun r => (cost r (questions P v) : ℝ)) :=
    hT.mono fun _ hr => congrArg (Nat.cast : ℕ → ℝ) (hr v).2
  have hm' : ErrorMeasurable μ T P s :=
    fun v => measurable_mistake _ ((hm v).congr (ha v).symm)
  have hc' : CostIntegrable μ T P := fun v => (hc v).congr (hb v).symm
  have he' : expectedError μ T P s ≤ 1 / 3 := by
    refine le_trans (le_of_eq ?_) he
    apply Finset.expect_congr rfl
    intro v _
    apply integral_congr_ae
    exact (ha v).mono fun _ hr => congrArg (fun z => if z = s v then (0 : ℝ) else 1) hr
  have hcost : expectedCost μ T P = 𝔼 v, ∫ r, (cost r (questions P v) : ℝ) ∂μ :=
    Finset.expect_congr rfl fun v _ => integral_congr_ae (hb v)
  rw [← hcost]
  exact expected_promise_bits hm' hc' hB hs he'

/-- A pointwise error guarantee for the total extension yields the same
bound, measuring cost on the promise. -/
theorem expected_prefix_total_bits [IsProbabilityMeasure μ] {s : A × A → ℂ} {d : ℝ}
    (h : HasPrefixes μ P out cost)
    (hm : ∀ v, AEMeasurable (fun r => out r (questions P v)) μ)
    (hc : ∀ v, Integrable (fun r => (cost r (questions P v) : ℝ)) μ)
    (hP : PairBij P) (hB : BiasBound P s ((2 : ℝ)^(-d))) (hs : ∀ v, Sign (s v))
    (he : ∀ z, (∫ r, (if out r z = totalSign P s z then (0 : ℝ) else 1) ∂μ) ≤ 1 / 3) :
    d - Real.log 6 / Real.log 2 ≤ 12 * (𝔼 v, ∫ r, (cost r (questions P v) : ℝ) ∂μ) := by
  apply expected_prefix_bits h hm hc hB hs
  refine le_trans ?_ (Fintype.expect_const (ι := A × A) (1 / 3 : ℝ)).le
  apply Finset.expect_le_expect
  intro v _
  simpa only [total_on hP] using he (questions P v)

end Four.Blackboard
