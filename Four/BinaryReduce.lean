import Four.BinaryReduceCore
import Four.BinaryNorm

/-! Splitting arbitrary compatible alternating forms on a binary linear support. -/

noncomputable section
namespace Four

/-- Lemma 7. The local forms may have nontrivial radicals. -/
theorem binary_reduce {E : Type} [AddCommGroup E]
    {W : Fin 4 → Type} [∀ i, AddCommGroup (W i)] [∀ i, Finite (W i)]
    (h2 : ∀ i (x : W i), x + x = 0) (P : ∀ i, E →+ W i)
    (hP : ∀ i j : Fin 4, i ≠ j → ∀ x : W i, ∀ y : W j, ∃ v, P i v = x ∧ P j v = y)
    (C : ∀ i, Bi (W i)) (hC : ∀ i, IsAlt (C i))
    (hc : ∀ v w, ∑ i, C i (P i v) (P i w) = 0) :
    ∃ b : ∀ i, Bi (W i), (∀ i x y, b i x y - b i y x = C i x y) ∧
      (∀ v w, ∑ i, b i (P i v) (P i w) = 0) :=
  BinaryReduce.of_nondeg (fun {_} _ _ => binary_nondeg) h2 P hP C hC hc

end Four
