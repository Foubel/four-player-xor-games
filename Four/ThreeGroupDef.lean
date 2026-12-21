import Mathlib.GroupTheory.Commutator.Basic

/-! Splittings for a pair of kernels in a group. -/

namespace Four

variable {G : Type} [Group G]

/-- Every normal supplement of a pair contains a lift of the quotient projection. -/
def KernelSplit (K L : Subgroup G) : Prop :=
  ∀ (T : Subgroup G) [T.Normal], K ⊔ L ⊔ T = ⊤ →
    ∃ u : G →* G, K ⊔ L ≤ u.ker ∧ ∀ x, u x ∈ T ∧ x * (u x)⁻¹ ∈ K ⊔ L

lemma KernelSplit.symm {K L : Subgroup G} (h : KernelSplit K L) : KernelSplit L K := by
  intro T _ ht
  rw [sup_comm L K] at ht ⊢
  exact h T ht

end Four
