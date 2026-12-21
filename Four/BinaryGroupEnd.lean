import Four.BinaryGroupBridge
import Four.BinaryReduce

/-! The derived subgroup identity (19) for binary linear supports. -/
namespace Four.BinaryGroup
open Four.BinaryFree

variable {E : Type} [AddCommGroup E] {W : Fin 4 → Type} [∀ i, AddCommGroup (W i)]
  [∀ i, Finite (W i)] (h2 : ∀ i (x : W i), x + x = 0)
  (P : ∀ i, E →+ W i)
  (hP : ∀ i j : Fin 4, i ≠ j → ∀ x : W i, ∀ y : W j, ∃ v, P i v = x ∧ P j v = y)
include h2 hP

theorem h19 :
    (π P).range ⊓ commutator (∀ i, G W i) ≤ ⁅(π P).range, (π P).range⁆ :=
  h19_of P hP (binary_reduce h2 P hP)

theorem h19_eq :
    (π P).range ⊓ commutator (∀ i, G W i) = ⁅(π P).range, (π P).range⁆ :=
  le_antisymm (h19 h2 P hP)
    (le_inf (Subgroup.commutator_le_self _) (Subgroup.commutator_mono le_top le_top))

end Four.BinaryGroup
