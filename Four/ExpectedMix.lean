import Four.ExpectedTree

/-! The finite-mixture formulation of the expected communication bound.
The weights may be arbitrary nonnegative real numbers summing to one. -/

noncomputable section
namespace Four.Blackboard.Mix
open scoped BigOperators Classical
open Quantum

variable {A ι : Type} [Fintype ι] (R : Mix A ι)

/-- Tape-by-tape cutoff, preserving the original real weights. -/
def truncate (k : ℕ) : Mix A ι :=
  { R with tree := fun r => (R.tree r).truncate k }

variable [AddCommGroup A] [Fintype A]
  {P : Fin 4 → A × A →+ A} {s : A × A → ℂ} {B d : ℝ}

def meanCost (P : Fin 4 → A × A →+ A) : ℝ :=
  𝔼 v, ∑ r, R.mass r * ((R.tree r).bits (questions P v) : ℝ)

theorem meanCost_nonneg (P : Fin 4 → A × A →+ A) : 0 ≤ R.meanCost P :=
  Finset.expect_nonneg fun _ _ =>
    Finset.sum_nonneg fun r _ => mul_nonneg (R.nonneg r) (Nat.cast_nonneg _)

omit [Fintype A] in
theorem truncate_budget (P : Fin 4 → A × A →+ A) (k : ℕ) :
    (R.truncate k).Budget P k :=
  fun r _ => (R.tree r).truncate_bits k _

theorem truncate_error (P : Fin 4 → A × A →+ A) (s : A × A → ℂ) (k : ℕ) :
    (R.truncate k).meanError P s ≤ R.meanError P s + R.meanCost P / (k+1) := by
  unfold meanError meanCost
  rw [Finset.expect_div, ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro v _
  unfold error
  rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r _
  rw [mul_assoc, ← div_eq_mul_inv, ← mul_add]
  exact mul_le_mul_of_nonneg_left ((R.tree r).mistake_truncate_le k _ _) (R.nonneg r)

theorem truncate_twelve (P : Fin 4 → A × A →+ A) (s : A × A → ℂ) :
    (R.truncate ⌊12 * R.meanCost P⌋₊).meanError P s ≤ R.meanError P s + 1 / 12 :=
  (R.truncate_error P s _).trans (add_le_add le_rfl (cutoff_penalty _))

theorem expected_advantage (hB : BiasBound P s B) (hs : ∀ v, Sign (s v)) (k : ℕ) :
    1 - 2 * (R.meanError P s + R.meanCost P / (k+1)) ≤ (2 : ℝ)^k * B := by
  refine le_trans ?_ ((R.truncate k).advantage hB hs (R.truncate_budget _ _))
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (R.truncate_error P s k) (by norm_num)) _

theorem expected_bias_bits (hB : BiasBound P s ((2 : ℝ)^(-d))) (hs : ∀ v, Sign (s v))
    {η : ℝ} (hη : 0 < η) (he : η ≤ 1 - 2 * R.meanError P s) :
    η / 4 * (d - Real.log (2 / η) / Real.log 2) ≤ R.meanCost P :=
  expected_lower_of_bias (R.meanCost_nonneg P) hη he (R.expected_advantage hB hs)

theorem expected_promise_bits (hB : BiasBound P s ((2 : ℝ)^(-d)))
    (hs : ∀ v, Sign (s v)) (he : R.meanError P s ≤ 1 / 3) :
    d - Real.log 6 / Real.log 2 ≤ 12 * R.meanCost P :=
  expected_lower_of_advantage (R.meanCost_nonneg P) he (R.expected_advantage hB hs)

theorem expected_total_bits (hP : PairBij P) (hB : BiasBound P s ((2 : ℝ)^(-d)))
    (hs : ∀ v, Sign (s v)) (he : ∀ z, R.error z (totalSign P s z) ≤ 1 / 3) :
    d - Real.log 6 / Real.log 2 ≤ 12 * R.meanCost P :=
  R.expected_promise_bits hB hs (R.total_to_mean hP s he)

end Four.Blackboard.Mix
