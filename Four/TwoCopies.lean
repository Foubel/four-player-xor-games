import Four.TwoCopiesBorn
import Four.QuantumUpper

/-! The measured two-copy state followed by a fixed six-bit communication
tree on the local outcome pairs realizes the protocol of Four.QuantumProtocol. -/

noncomputable section
namespace Four
open scoped BigOperators ComplexConjugate Classical
open Quantum

namespace TwoCopies

/-- Only the first three players send their two bits. The fourth player adds
its private outcome pair before applying the original decision function. -/
def answer (t : Joint) : ℂ :=
  decision (fun i => t i.castSucc) (t (Fin.last 3))

theorem answer_pack (a b : Outcome) : answer (pack a b) = run a b := rfl

theorem answer_sign (t : Joint) : Sign (answer t) := by
  unfold answer decision
  split
  · exact .inr rfl
  · exact .inl rfl

def encode : Bits ≃ (Fin 2 → Bool) where
  toFun p := ![p.1, p.2]
  invFun v := (v 0, v 1)
  left_inv _ := rfl
  right_inv v := by funext i; fin_cases i <;> rfl

/-- A classical tree acting only after the private measurements. -/
def tree : Blackboard.Tree Bits := Blackboard.Tree.totalTree encode answer

theorem tree_spec :
    tree.depth = 6 ∧ (∀ t, tree.bits t = 6) ∧ ∀ t, tree.answer t = answer t :=
  Blackboard.Tree.totalTree_correct encode answer_sign

variable {A : Type} [Fintype A]

/-- Probability of error under the joint Born law of the doubled state. -/
def error (ψ : QState A) (M : QMeasurements A) (z : Fin 4 → A) (s : ℂ) : ℝ :=
  ∑ t, if tree.answer t = s then 0 else jointBorn ψ M z t

/-- Agreement with the two independent draws in the original protocol. -/
theorem error_eq (ψ : QState A) (M : QMeasurements A) (z : Fin 4 → A) (s : ℂ) :
    error ψ M z s = twoError (born ψ M z) s := by
  rw [error, sum_packed]
  simp only [tree_spec.2.2, answer_pack, born_pair, twoError]

end TwoCopies

open TwoCopies
variable {A : Type} [AddCommGroup A] [Fintype A]

/-- The state and projectors on the doubled bases, their joint measurement
law, and the classical communication tree evaluated on the measured bits. -/
def TensorSixBit (P : Fin 4 → A × A →+ A) (s : A × A → ℂ) : Prop :=
  Fintype.card (Local A) = (2 * Fintype.card A) ^ 2 ∧
  Fintype.card Transcript = 2 ^ 6 ∧
  tree.depth = 6 ∧ (∀ t, tree.bits t = 6) ∧ (∀ t, tree.answer t = answer t) ∧
  ∃ (ψ : QState A) (M : QMeasurements A),
    QNormalized ψ ∧ (∀ i u, QBinary (M i u)) ∧
    (∑ x, conj (TwoCopies.state ψ x) * TwoCopies.state ψ x = 1) ∧
    (∀ i u, Projective (localProjector (M i u))) ∧
    (∀ z, JointProjective (projector4 M z)) ∧
    (∀ z t, 0 ≤ jointBorn ψ M z t) ∧ (∀ z, ∑ t, jointBorn ψ M z t = 1) ∧
    (∀ z a b, jointBorn ψ M z (pack a b) = born ψ M z a * born ψ M z b) ∧
    (∀ v, error ψ M (questions P v) (s v) = 0) ∧
    (∀ z, (∀ v, questions P v ≠ z) → error ψ M z 1 = 1 / 4) ∧
    ∀ z, error ψ M z (totalSign P s z) ≤ 1 / 4

variable {P : Fin 4 → A × A →+ A} {s : A × A → ℂ}

theorem SixBit.tensor (h : SixBit P s) : TensorSixBit P s := by
  obtain ⟨hc, ψ, M, hψ, hM, _, _, _, hon, hoff, hall⟩ := h
  refine ⟨local_card A, hc, tree_spec.1, tree_spec.2.1, tree_spec.2.2, ψ, M, hψ, hM,
    TwoCopies.normalized ψ hψ, fun i u => local_projective _ (hM i u),
    joint_projective M hM, joint_nonneg ψ M, joint_total ψ hψ M hM, born_pair ψ M, ?_, ?_, ?_⟩
  · intro v
    rw [error_eq, hon]
  · intro z hz
    rw [error_eq, hoff z hz]
  · intro z
    rw [error_eq]
    exact hall z

theorem PerfectExt.tensor_six_bits (h : PerfectExt P s) (hP : PairBij P)
    (hs : ∀ v, Sign (s v)) : TensorSixBit P s :=
  (h.six_bits hP hs).tensor

end Four

#print axioms Four.TwoCopies.local_projective
#print axioms Four.TwoCopies.joint_projective
#print axioms Four.TwoCopies.normalized
#print axioms Four.TwoCopies.born_pair
#print axioms Four.TwoCopies.tree_spec
#print axioms Four.TwoCopies.error_eq
#print axioms Four.SixBit.tensor
#print axioms Four.PerfectExt.tensor_six_bits
