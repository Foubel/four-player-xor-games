import Four.ThreeFreeSplit
import Four.ThreeGroup

/-! The three-kernel result for the normalized projections of a connected game. -/

namespace Four.ThreeFree

variable {E X Y Z : Type}

theorem three_kernel (e₀ : E) (a : E → X) (b : E → Y) (c : E → Z) (h : Connected a b c) :
    (K e₀ a ⊔ commutator (FreeGroup E)) ⊓ (K e₀ b ⊔ commutator (FreeGroup E)) ⊓
    (K e₀ c ⊔ commutator (FreeGroup E)) ≤
    (K e₀ a ⊓ K e₀ b ⊓ K e₀ c) ⊔ commutator (FreeGroup E) :=
  Four.three_kernel _ _ _ (join_top e₀ a b c h)
    (kernelSplit e₀ a b) (kernelSplit e₀ a c) (kernelSplit e₀ b c)

end Four.ThreeFree
