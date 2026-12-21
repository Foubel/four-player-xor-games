import Mathlib.GroupTheory.Commutator.Basic

/-! Pairwise surjectivity of a subgroup of a fourfold product. -/

namespace Four.BinaryGroup
variable {G : Fin 4 → Type} [∀ i, Group (G i)] (S : Subgroup (∀ i, G i))

def PairFull : Prop :=
  ∀ i j : Fin 4, i ≠ j → ∀ (x : G i) (y : G j), ∃ s ∈ S, s i = x ∧ s j = y

end Four.BinaryGroup
