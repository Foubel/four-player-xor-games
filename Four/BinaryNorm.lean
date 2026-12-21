import Four.BinaryNormLift
import Four.BinarySplit

/-! Simultaneous splitting of four nondegenerate alternating forms on binary groups. -/
noncomputable section
namespace Four

/-- Lemma 7 after passage to the four radical quotients. The source group
may have a nontrivial common kernel. -/
theorem binary_nondeg {E : Type} [AddCommGroup E] {W : Fin 4 → Type}
    [∀ i, AddCommGroup (W i)] [∀ i, Finite (W i)]
    (h2 : ∀ i (x : W i), x + x = 0) (P : ∀ i, E →+ W i)
    (hP : ∀ i j : Fin 4, i ≠ j → ∀ x : W i, ∀ y : W j, ∃ v, P i v = x ∧ P j v = y)
    (C : ∀ i, Bi (W i)) (hC : ∀ i, IsAlt (C i))
    (hc : ∀ v w, ∑ i, C i (P i v) (P i w) = 0)
    (hn : ∀ i (x : W i), (∀ y, C i x y = 0) → x = 0) :
    ∃ b : ∀ i, Bi (W i), (∀ i x y, b i x y - b i y x = C i x y) ∧
      (∀ v w, ∑ i, b i (P i v) (P i w) = 0) :=
  BinaryNorm.of_split binary_split h2 P hP C hC hc hn

end Four

#print axioms Four.binary_nondeg
