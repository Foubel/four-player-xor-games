import Four.Quantum
import Four.QuantumBorn

/-! Classical messages from local measurements. One copy costs three bits on
the promise. Two independent copies cost six bits on the total function,
with zero error on the promise and exactly one quarter elsewhere. -/
noncomputable section
namespace Four
open scoped BigOperators ComplexConjugate Classical

namespace Quantum

/-- Each of the first three players sends a bit to the fourth player. -/
def oneMessage (a : Outcome) (i : Fin 3) : Bool := a i.castSucc

def oneDecision (m : Fin 3 → Bool) (t : Bool) : ℂ :=
  (∏ i, bitSign (m i)) * bitSign t

theorem oneDecision_eq (a : Outcome) :
    oneDecision (oneMessage a) (a (Fin.last 3)) = parity a := by
  unfold parity
  exact (Fin.prod_univ_castSucc (fun i => bitSign (a i))).symm

/-- Each of the first three players sends its own two outcome bits. -/
abbrev Transcript := Fin 3 → Bool × Bool

def messages (a b : Outcome) (i : Fin 3) : Bool × Bool :=
  (a i.castSucc, b i.castSucc)

theorem transcript_card : Fintype.card Transcript = 2 ^ 6 := by
  simp [Transcript]

/-- The fourth player's deterministic decision uses just the transcript and its own bits. -/
def decision (m : Transcript) (t : Bool × Bool) : ℂ :=
  if oneDecision (fun i => (m i).1) t.1 = -1 ∧ oneDecision (fun i => (m i).2) t.2 = -1
  then -1 else 1

def run (a b : Outcome) : ℂ := decision (messages a b) (a (Fin.last 3), b (Fin.last 3))

theorem run_eq (a b : Outcome) :
    run a b = if parity a = -1 ∧ parity b = -1 then -1 else 1 := by
  rw [← oneDecision_eq a, ← oneDecision_eq b]
  rfl

/-- With two independent copies each pair of outcomes has probability p a * p b. -/
def twoError (p : Outcome → ℝ) (s : ℂ) : ℝ :=
  ∑ a, ∑ b, if run a b = s then 0 else p a * p b

def twoNegative (p : Outcome → ℝ) : ℝ :=
  ∑ a, ∑ b, if run a b = -1 then p a * p b else 0

theorem pair_total (p : Outcome → ℝ) (hp : ∑ a, p a = 1) :
    ∑ a, ∑ b, p a * p b = 1 := by
  simp only [← Finset.mul_sum, hp, mul_one]

theorem twoNegative_eq (p : Outcome → ℝ) :
    twoNegative p = (∑ a, if parity a = -1 then p a else 0) ^ 2 := by
  unfold twoNegative
  rw [pow_two, Finset.sum_mul]
  apply Fintype.sum_congr
  intro a
  rw [Finset.mul_sum]
  apply Fintype.sum_congr
  intro b
  rw [run_eq]
  by_cases ha : parity a = -1 <;> by_cases hb : parity b = -1 <;>
    simp [ha, hb, show (1 : ℂ) ≠ -1 by norm_num]

theorem twoError_positive (p : Outcome → ℝ) : twoError p 1 = twoNegative p := by
  unfold twoError twoNegative
  apply Fintype.sum_congr
  intro a
  apply Fintype.sum_congr
  intro b
  rw [run_eq]
  split <;> simp [show (1 : ℂ) ≠ -1 by norm_num, show (-1 : ℂ) ≠ 1 by norm_num]

theorem twoError_negative (p : Outcome → ℝ) (hp : ∑ a, p a = 1) :
    twoError p (-1) = 1 - twoNegative p := by
  apply eq_sub_of_add_eq
  unfold twoError twoNegative
  rw [← Finset.sum_add_distrib, ← pair_total p hp]
  apply Fintype.sum_congr
  intro a
  rw [← Finset.sum_add_distrib]
  apply Fintype.sum_congr
  intro b
  split <;> simp

variable {A : Type}

section
variable [Fintype A]

theorem two_exact (ψ : QState A) (hψ : QNormalized ψ)
    (M : QMeasurements A) (hM : ∀ i u, QBinary (M i u))
    (z : Fin 4 → A) (s : ℂ) (hs : Sign s) (h : qCorrelation ψ M z = s) :
    twoError (born ψ M z) s = 0 := by
  apply Complex.ofReal_injective
  rcases hs with rfl | rfl
  · rw [twoError_positive, twoNegative_eq, Complex.ofReal_pow,
      born_negative ψ hψ M hM, h]
    norm_num
  · rw [twoError_negative _ (born_total ψ hψ M hM z), twoNegative_eq,
      Complex.ofReal_sub, Complex.ofReal_pow, born_negative ψ hψ M hM, h]
    norm_num

theorem two_quarter (ψ : QState A) (hψ : QNormalized ψ)
    (M : QMeasurements A) (hM : ∀ i u, QBinary (M i u))
    (z : Fin 4 → A) (h : qCorrelation ψ M z = 0) :
    twoError (born ψ M z) 1 = 1 / 4 := by
  apply Complex.ofReal_injective
  rw [twoError_positive, twoNegative_eq, Complex.ofReal_pow,
    born_negative ψ hψ M hM, h]
  norm_num

end

variable [AddCommGroup A]

/-- Extend the sign by +1 off the promise. -/
def totalSign (P : Fin 4 → A × A →+ A) (s : A × A → ℂ) (z : Fin 4 → A) : ℂ :=
  if h : ∃ v, questions P v = z then s (Classical.choose h) else 1

theorem total_on {P : Fin 4 → A × A →+ A} (hP : PairBij P) (s : A × A → ℂ)
    (v : A × A) : totalSign P s (questions P v) = s v := by
  have h : ∃ w, questions P w = questions P v := ⟨v, rfl⟩
  unfold totalSign
  rw [dite_eq_left h]
  apply congrArg s
  apply (hP 0 1 (by decide)).injective
  exact Prod.ext (congrFun (Classical.choose_spec h) 0) (congrFun (Classical.choose_spec h) 1)

theorem total_off (P : Fin 4 → A × A →+ A) (s : A × A → ℂ) (z : Fin 4 → A)
    (hz : ∀ v, questions P v ≠ z) : totalSign P s z = 1 := by
  exact dite_eq_right (not_exists.mpr hz)

end Quantum

open Quantum

variable {A : Type} [AddCommGroup A] [Fintype A]

/-- The measured laws are normalized and nonnegative. One copy solves the
promise exactly. The protocol on two copies uses the fixed deterministic
decision function above and solves the total extension with error at most 1/4. -/
def SixBit (P : Fin 4 → A × A →+ A) (s : A × A → ℂ) : Prop :=
  Fintype.card Transcript = 2 ^ 6 ∧
  ∃ (ψ : QState A) (M : QMeasurements A),
    QNormalized ψ ∧ (∀ i u, QBinary (M i u)) ∧
    (∀ z a, 0 ≤ born ψ M z a) ∧ (∀ z, ∑ a, born ψ M z a = 1) ∧
    (∀ v, parityError (born ψ M (questions P v)) (s v) = 0) ∧
    (∀ v, twoError (born ψ M (questions P v)) (s v) = 0) ∧
    (∀ z, (∀ v, questions P v ≠ z) → twoError (born ψ M z) 1 = 1 / 4) ∧
    ∀ z, twoError (born ψ M z) (totalSign P s z) ≤ 1 / 4

theorem PerfectExt.six_bits {P : Fin 4 → A × A →+ A} {s : A × A → ℂ}
    (h : PerfectExt P s) (hP : PairBij P) (hsgn : ∀ v, Sign (s v)) : SixBit P s := by
  obtain ⟨ψ, M, hψ, hM, hon, hoff⟩ := h
  have he (v : A × A) : twoError (born ψ M (questions P v)) (s v) = 0 :=
    two_exact ψ hψ M hM _ _ (hsgn v) (hon v)
  have ho (z : Fin 4 → A) (hz : ∀ v, questions P v ≠ z) :
      twoError (born ψ M z) 1 = 1 / 4 :=
    two_quarter ψ hψ M hM _ (hoff z hz)
  refine ⟨transcript_card, ψ, M, hψ, hM, born_nonneg ψ M,
    born_total ψ hψ M hM, ?_, he, ho, ?_⟩
  · intro v
    exact born_exact ψ hψ M hM _ _ (hsgn v) (hon v)
  · intro z
    by_cases hz : ∃ v, questions P v = z
    · obtain ⟨v, rfl⟩ := hz
      rw [total_on hP, he]
      norm_num
    · have hnot := not_exists.mp hz
      rw [total_off P s z hnot, ho z hnot]

end Four
