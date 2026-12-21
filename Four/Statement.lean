import Four.Semantics
import Four.Expected
import Four.QuantumUpper

/-!
Theorems stated with all group witnesses and the four projection formulas.
The bound is uniform over all contractions, including dimension-dependent ones.
-/
noncomputable section
namespace Four
open scoped BigOperators Classical
open Quantum

/-- Theorem 1 in the paper. The order of the quantifiers and the joint promise
are explicit. We include the measured error and both numerical biases. -/
theorem theorem_one :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 0 < d → Even d →
      ∃ (A : Type) (_ : AddCommGroup A) (_ : Fintype A)
        (T : A →+ A) (s : A × A → ℂ),
        Fintype.card A = 2 ^ (56 * d) ∧
        (∀ x : A, (1024 : ℕ) • x = 0) ∧ (∃ x : A, addOrderOf x = 1024) ∧
        (∀ v, s v = 1 ∨ s v = -1) ∧
        (∀ x y : A, questions (proj T) (x,y) = ![x, y, x + y, x + T y]) ∧
        (∀ i j : Fin 4, i ≠ j →
          Function.Bijective (fun v => (proj T i v, proj T j v)) ∧
          ∀ F : A → A → ℝ, (𝔼 v, F (proj T i v) (proj T j v)) = 𝔼 x, 𝔼 y, F x y) ∧
        Fintype.card (QLocal A) = 2 * Fintype.card A ∧
        (∃ (ψ : QState A) (M : QMeasurements A),
          QNormalized ψ ∧ (∀ i u, QBinary (M i u)) ∧
          (∀ z a, 0 ≤ born ψ M z a) ∧ (∀ z, ∑ a, born ψ M z a = 1) ∧
          (∀ v, qCorrelation ψ M (questions (proj T) v) = s v ∧
            parityError (born ψ M (questions (proj T) v)) (s v) = 0) ∧
          ∀ z, (∀ v, questions (proj T) v ≠ z) → qCorrelation ψ M z = 0) ∧
        entangledBias (proj T) s = 1 ∧ classicalBias (proj T) s ≤ (2:ℝ)^(-c * d) ∧
        ∀ f : Fin 4 → A → ℂ, (∀ i x, ‖f i x‖ ≤ 1) →
          ‖𝔼 v : A × A, s v * ∏ i : Fin 4, f i (proj T i v)‖ ≤ (2:ℝ)^(-c * d) := by
  obtain ⟨c,hc,h⟩ := separation
  refine ⟨c,hc,fun d hd he => ?_⟩
  obtain ⟨G,hG⟩ := h d hd he
  obtain ⟨ψ,M,hψ,hM,hon,hoff⟩ := hG.2.2.2.2.1
  refine ⟨G.A,G.grp,G.fin,G.T,G.s,G.size,G.kills,G.exactOrder,G.sign,
    fun x y => rfl,fun i j hij => ⟨G.pairs i j hij,G.pairs.uniform hij⟩,
    qLocal_card _, ⟨ψ,M,hψ,hM,born_nonneg ψ M,born_total ψ hψ M hM,?_,hoff⟩,
    hG.1,hG.2.2.1,hG.2.2.2.1⟩
  exact fun v => ⟨hon v,born_exact ψ hψ M hM _ _ (G.sign v) (hon v)⟩

universe u

/-- Corollary 2, including both exact deterministic classical upper bounds
and the arbitrary-tape expected-cost lower bound. -/
theorem corollary_two :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 0 < d → Even d →
      ∃ G : Instance d, Separation G c ∧ ExpectedClassicalCost.{u} G c ∧
        (∃ U : Blackboard.Tree G.A, U.depth = 56*d ∧ (∀ z, U.bits z = 56*d) ∧
          ∀ v, U.answer (questions (proj G.T) v) = G.s v) ∧
        (∃ U : Blackboard.Tree G.A, U.depth = 3*(56*d) ∧ (∀ z, U.bits z = 3*(56*d)) ∧
          ∀ z, U.answer z = totalSign (proj G.T) G.s z) := by
  obtain ⟨c,hc,h⟩ := separation
  refine ⟨c,hc,fun d hd he => ?_⟩
  obtain ⟨G,hG⟩ := h d hd he
  exact ⟨G,hG,G.expected_classical hG.2.2.2.1,G.promise_upper,G.total_upper⟩

end Four
