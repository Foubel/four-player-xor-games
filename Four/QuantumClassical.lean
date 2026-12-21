import Four.QuantumTree
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Communication lower bound for deterministic trees and arbitrary real
mixtures. Public and private random tapes are fixed together. On finite
alphabets and at bounded depth there are only finitely many distinct trees,
so arbitrary distributions of tapes may be grouped by the resulting tree. -/
noncomputable section
namespace Four.Blackboard
open scoped BigOperators Classical
open Quantum

variable {A : Type}

def Tree.mistake (T : Tree A) (z : Fin 4 → A) (t : ℂ) : ℝ :=
  if T.answer z = t then 0 else 1

theorem Tree.mistake_sign (T : Tree A) (z : Fin 4 → A) (t : ℂ) (ht : Sign t) :
    t * T.answer z = ((1 - 2 * T.mistake z t : ℝ) : ℂ) := by
  unfold mistake
  rcases ht with rfl | rfl <;> rcases T.answer_sign z with h | h <;> norm_num [h]

/-- A distribution of trees after fixing the random tapes. Arbitrary real
probabilities are allowed, with no bound on the number of mixture components. -/
structure Mix (A : Type) (ι : Type) [Fintype ι] where
  tree : ι → Tree A
  mass : ι → ℝ
  nonneg : ∀ r, 0 ≤ mass r
  total : ∑ r, mass r = 1

variable {ι : Type} [Fintype ι]

def Mix.error (R : Mix A ι) (z : Fin 4 → A) (t : ℂ) : ℝ :=
  ∑ r, R.mass r * (R.tree r).mistake z t

variable [AddCommGroup A] [Fintype A]
  {P : Fin 4 → A × A →+ A} {s : A × A → ℂ} {B : ℝ} {k : ℕ}

theorem Tree.mistake_mean (T : Tree A) (P : Fin 4 → A × A →+ A) (s : A × A → ℂ)
    (hs : ∀ v, Sign (s v)) :
    weighted P s T (fun _ _ => 1) =
      ((1 - 2 * (𝔼 v, T.mistake (questions P v) (s v)) : ℝ) : ℂ) := by
  unfold weighted
  simp only [Finset.prod_const_one, mul_one, Tree.mistake_sign T _ _ (hs _)]
  rw [← Complex.ofReal_expect, Finset.expect_sub_distrib, Fintype.expect_const,
      ← Finset.mul_expect]

theorem Tree.promise_bound (T : Tree A) (hB : BiasBound P s B) (hs : ∀ v, Sign (s v))
    (hk : ∀ v, T.bits (questions P v) ≤ k) :
    1 - 2 * (𝔼 v, T.mistake (questions P v) (s v)) ≤ (2 : ℝ)^k * B := by
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB (fun _ _ => 1) (by simp))
  have h := weighted_bound hB (T.truncate k) (fun _ _ => 1) (by simp)
  have he (v : A × A) :
      (T.truncate k).mistake (questions P v) (s v) = T.mistake (questions P v) (s v) := by
    unfold Tree.mistake
    rw [T.answer_truncate k _ (hk v)]
  rw [Tree.mistake_mean _ P s hs, Complex.norm_real, Real.norm_eq_abs] at h
  simp only [he] at h
  exact (le_abs_self _).trans (h.trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (T.depth_truncate k)) hb))

/-- The budget is imposed only along paths reached on promised questions. -/
def Mix.Budget (R : Mix A ι) (P : Fin 4 → A × A →+ A) (k : ℕ) : Prop :=
  ∀ r v, (R.tree r).bits (questions P v) ≤ k

def Mix.meanError (R : Mix A ι) (P : Fin 4 → A × A →+ A) (s : A × A → ℂ) : ℝ :=
  𝔼 v, R.error (questions P v) (s v)

theorem Mix.advantage (R : Mix A ι) (hB : BiasBound P s B)
    (hs : ∀ v, Sign (s v)) (hk : R.Budget P k) :
    1 - 2 * R.meanError P s ≤ (2 : ℝ)^k * B := by
  have ha :
      1 - 2 * R.meanError P s =
        ∑ r, R.mass r * (1 - 2 * (𝔼 v, (R.tree r).mistake (questions P v) (s v))) := by
    unfold meanError error
    rw [Finset.expect_sum_comm]
    simp only [← Finset.mul_expect]
    conv_lhs => lhs; rw [← R.total]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Fintype.sum_congr
    intro r
    ring
  rw [ha]
  calc
    _ ≤ ∑ r, R.mass r * ((2 : ℝ)^k * B) := by
      exact Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left ((R.tree r).promise_bound hB hs (hk r)) (R.nonneg r)
    _ = _ := by rw [← Finset.sum_mul, R.total, one_mul]

theorem Mix.promise_lower (R : Mix A ι) (hB : BiasBound P s B)
    (hs : ∀ v, Sign (s v)) (hk : R.Budget P k) (he : R.meanError P s ≤ 1 / 3) :
    1 / 3 ≤ (2 : ℝ)^k * B := by
  linarith [R.advantage hB hs hk]

theorem Mix.total_to_mean (R : Mix A ι) (hP : PairBij P) (s : A × A → ℂ)
    (he : ∀ z, R.error z (totalSign P s z) ≤ 1 / 3) : R.meanError P s ≤ 1 / 3 := by
  unfold meanError
  calc
    _ ≤ 𝔼 _v : A × A, (1 / 3 : ℝ) := by
      apply Finset.expect_le_expect
      intro v _
      simpa only [total_on hP] using he (questions P v)
    _ = _ := Fintype.expect_const _

theorem Mix.total_lower (R : Mix A ι) (hP : PairBij P) (hB : BiasBound P s B)
    (hs : ∀ v, Sign (s v)) (hk : R.Budget P k)
    (he : ∀ z, R.error z (totalSign P s z) ≤ 1 / 3) :
    1 / 3 ≤ (2 : ℝ)^k * B :=
  R.promise_lower hB hs hk (R.total_to_mean hP s he)

/-- A bound of 2 to the negative exponent d costs at least d - log₂(3) bits. -/
theorem logarithmic_lower {d : ℝ} (h : 1 / 3 ≤ (2 : ℝ)^k * 2^(-d)) :
    d - Real.log 3 / Real.log 2 ≤ k := by
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 3) h
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, Real.log_mul
    (by positivity) (Real.rpow_pos_of_pos (by norm_num) _).ne', Real.log_pow,
    Real.log_rpow (by norm_num)] at hl
  rw [sub_le_comm, le_div_iff₀ hp]
  linarith

theorem Mix.promise_bits (R : Mix A ι) {d : ℝ} (hB : BiasBound P s ((2 : ℝ)^(-d)))
    (hs : ∀ v, Sign (s v)) (hk : R.Budget P k) (he : R.meanError P s ≤ 1 / 3) :
    d - Real.log 3 / Real.log 2 ≤ k :=
  logarithmic_lower (R.promise_lower hB hs hk he)

theorem Mix.total_bits (R : Mix A ι) {d : ℝ} (hP : PairBij P)
    (hB : BiasBound P s ((2 : ℝ)^(-d))) (hs : ∀ v, Sign (s v)) (hk : R.Budget P k)
    (he : ∀ z, R.error z (totalSign P s z) ≤ 1 / 3) :
    d - Real.log 3 / Real.log 2 ≤ k :=
  logarithmic_lower (R.total_lower hP hB hs hk he)

end Four.Blackboard
