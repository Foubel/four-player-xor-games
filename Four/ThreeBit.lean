import Four.QuantumProtocol

/-! One copy, three bits and a private uniform trit at the designated output
player. This variant need only have bounded error, even on the promise. -/
noncomputable section
namespace Four
open scoped BigOperators Classical

namespace Quantum

/-- Only the three communicated bits, the fourth outcome and a local uniform
trit enter the output. -/
def triDecision (m : Fin 3 → Bool) (t : Bool) (r : Fin 3) : ℂ :=
  if r = 0 then 1 else oneDecision m t

def triError (p : Outcome → ℝ) (s : ℂ) : ℝ :=
  (∑ r : Fin 3, ∑ a, if triDecision (oneMessage a) (a (Fin.last 3)) r = s
    then 0 else p a) / 3

theorem triError_eq (p : Outcome → ℝ) (s : ℂ) (hp : ∑ a, p a = 1) :
    triError p s = ((if (1 : ℂ) = s then (0 : ℝ) else 1) + 2 * parityError p s) / 3 := by
  unfold triError triDecision
  simp only [oneDecision_eq]
  rw [Fin.sum_univ_three]
  by_cases hs : (1 : ℂ) = s <;>
    simp [hs, parityError, hp, two_mul, add_assoc]

variable {A : Type} [Fintype A]

theorem tri_on (ψ : QState A) (hψ : QNormalized ψ)
    (M : QMeasurements A) (hM : ∀ i u, QBinary (M i u))
    (z : Fin 4 → A) (s : ℂ) (hs : Sign s) (h : qCorrelation ψ M z = s) :
    triError (born ψ M z) s ≤ 1 / 3 := by
  rw [triError_eq _ _ (born_total ψ hψ M hM z), born_exact ψ hψ M hM _ _ hs h]
  split <;> norm_num

theorem tri_off (ψ : QState A) (hψ : QNormalized ψ)
    (M : QMeasurements A) (hM : ∀ i u, QBinary (M i u))
    (z : Fin 4 → A) (h : qCorrelation ψ M z = 0) :
    triError (born ψ M z) 1 = 1 / 3 := by
  rw [triError_eq _ _ (born_total ψ hψ M hM z), ite_eq_left rfl]
  apply Complex.ofReal_injective
  push_cast
  rw [born_bias ψ hψ M hM _ _ (Or.inl rfl), h]
  norm_num

end Quantum

open Quantum
variable {A : Type} [AddCommGroup A] [Fintype A]

def ThreeBit (P : Fin 4 → A × A →+ A) (s : A × A → ℂ) : Prop :=
  Fintype.card (Fin 3 → Bool) = 2 ^ 3 ∧
  ∃ (ψ : QState A) (M : QMeasurements A),
    QNormalized ψ ∧ (∀ i u, QBinary (M i u)) ∧
    (∀ z a, 0 ≤ born ψ M z a) ∧ (∀ z, ∑ a, born ψ M z a = 1) ∧
    (∀ v, parityError (born ψ M (questions P v)) (s v) = 0) ∧
    ∀ z, triError (born ψ M z) (totalSign P s z) ≤ 1 / 3

theorem PerfectExt.three_bits {P : Fin 4 → A × A →+ A} {s : A × A → ℂ}
    (h : PerfectExt P s) (hP : PairBij P) (hsgn : ∀ v, Sign (s v)) : ThreeBit P s := by
  obtain ⟨ψ,M,hψ,hM,hon,hoff⟩ := h
  refine ⟨by simp, ψ,M,hψ,hM,born_nonneg ψ M,born_total ψ hψ M hM,
    fun v => born_exact ψ hψ M hM _ _ (hsgn v) (hon v),?_⟩
  intro z
  by_cases hz : ∃ v, questions P v = z
  · obtain ⟨v,rfl⟩ := hz
    rw [total_on hP]
    exact tri_on ψ hψ M hM _ _ (hsgn v) (hon v)
  · rw [total_off P s z (not_exists.mp hz), tri_off ψ hψ M hM z (hoff z (not_exists.mp hz))]

end Four
