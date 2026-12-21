import Four.Base
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Descent of alternating forms to the quotient by their radical.
The support group itself need not be finite or have exponent two. -/

noncomputable section
namespace Four.BinaryReduce

variable {A : Type} [AddCommGroup A]

/-- An alternating form vanishes in its second variable on the left radical. -/
private theorem right_zero (C : Bi A) (hC : IsAlt C) {y : A} (hy : y ∈ C.ker)
    (x : A) : C x y = 0 := by
  have he := hC (x + y)
  rw [map_add C, AddMonoidHom.mem_ker.mp hy, add_zero, map_add, hC x, zero_add] at he
  exact he

/-- Descend in the first variable, then in the second, using the same radical. -/
def descended (C : Bi A) (hC : IsAlt C) : Bi (A ⧸ C.ker) :=
  let D := QuotientAddGroup.lift C.ker C le_rfl
  (QuotientAddGroup.lift C.ker D.flip (by
    intro y hy
    refine AddMonoidHom.mem_ker.mpr (AddMonoidHom.ext fun x => ?_)
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective C.ker x
    exact right_zero C hC hy x)).flip

theorem descended_mk (C : Bi A) (hC : IsAlt C) (x y : A) :
    descended C hC (QuotientAddGroup.mk' C.ker x) (QuotientAddGroup.mk' C.ker y) =
      C x y := rfl

theorem descended_alt (C : Bi A) (hC : IsAlt C) : IsAlt (descended C hC) := by
  intro x
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective C.ker x
  exact hC x

theorem descended_nondeg (C : Bi A) (hC : IsAlt C) (x : A ⧸ C.ker)
    (hx : ∀ y, descended C hC x y = 0) : x = 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective C.ker x
  apply (QuotientAddGroup.eq_zero_iff x).mpr
  exact AddMonoidHom.mem_ker.mpr (AddMonoidHom.ext fun y => hx (QuotientAddGroup.mk' C.ker y))

variable {E : Type} [AddCommGroup E]
  {W : Fin 4 → Type} [∀ i, AddCommGroup (W i)] [∀ i, Finite (W i)]

/-- Reduction to nondegenerate alternating forms, including zero-dimensional quotients.
Pair surjectivity descends independently in both coordinates. -/
theorem of_nondeg
    (solve : ∀ {V : Fin 4 → Type} [∀ i, AddCommGroup (V i)] [∀ i, Finite (V i)],
      (∀ i (x : V i), x + x = 0) → ∀ P : ∀ i, E →+ V i,
      (∀ i j : Fin 4, i ≠ j → ∀ x : V i, ∀ y : V j, ∃ v, P i v = x ∧ P j v = y) →
      ∀ C : ∀ i, Bi (V i), (∀ i, IsAlt (C i)) →
      (∀ v w, ∑ i, C i (P i v) (P i w) = 0) →
      (∀ i (x : V i), (∀ y, C i x y = 0) → x = 0) →
      ∃ b : ∀ i, Bi (V i), (∀ i x y, b i x y - b i y x = C i x y) ∧
        (∀ v w, ∑ i, b i (P i v) (P i w) = 0))
    (h2 : ∀ i (x : W i), x + x = 0) (P : ∀ i, E →+ W i)
    (hP : ∀ i j : Fin 4, i ≠ j → ∀ x : W i, ∀ y : W j, ∃ v, P i v = x ∧ P j v = y)
    (C : ∀ i, Bi (W i)) (hC : ∀ i, IsAlt (C i))
    (hc : ∀ v w, ∑ i, C i (P i v) (P i w) = 0) :
    ∃ b : ∀ i, Bi (W i), (∀ i x y, b i x y - b i y x = C i x y) ∧
      (∀ v w, ∑ i, b i (P i v) (P i w) = 0) := by
  let V (i : Fin 4) := W i ⧸ (C i).ker
  let q (i : Fin 4) : W i →+ V i := QuotientAddGroup.mk' (C i).ker
  let p (i : Fin 4) := (q i).comp (P i)
  have hq (i : Fin 4) : Function.Surjective (q i) := QuotientAddGroup.mk'_surjective _
  have h2' (i : Fin 4) (x : V i) : x + x = 0 := by
    obtain ⟨x, rfl⟩ := hq i x
    rw [← map_add, h2, map_zero]
  have hp (i j : Fin 4) (hij : i ≠ j) (x : V i) (y : V j) :
      ∃ v, p i v = x ∧ p j v = y := by
    obtain ⟨x, rfl⟩ := hq i x
    obtain ⟨y, rfl⟩ := hq j y
    obtain ⟨v, hvi, hvj⟩ := hP i j hij x y
    exact ⟨v, congrArg (q i) hvi, congrArg (q j) hvj⟩
  obtain ⟨b, hb, hs⟩ := solve h2' p hp (fun i => descended (C i) (hC i))
    (fun i => descended_alt (C i) (hC i)) hc (fun i => descended_nondeg (C i) (hC i))
  exact ⟨fun i => ((b i).compl₂ (q i)).comp (q i), fun i x y => hb i (q i x) (q i y), hs⟩

end Four.BinaryReduce
