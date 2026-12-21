import Four.BinaryCharacters
import Four.BinaryDifference
import Four.BinaryLift

/-! Reduction of the derived subgroup identity to splitting forms on the readings. -/
noncomputable section
namespace Four.BinaryGroup
open Four.BinaryFree
variable {E : Type} [AddCommGroup E] {W : Fin 4 → Type} [∀ i, AddCommGroup (W i)]
  (P : ∀ i, E →+ W i)
  (hP : ∀ i j : Fin 4, i ≠ j → ∀ x : W i, ∀ y : W j, ∃ v, P i v = x ∧ P j v = y)

include hP in
theorem h19_of
    (split : ∀ C : ∀ i, Bi (W i), (∀ i, IsAlt (C i)) →
      (∀ v w, ∑ i, C i (P i v) (P i w) = 0) →
      ∃ b : ∀ i, Bi (W i), (∀ i x y, b i x y - b i y x = C i x y) ∧
        (∀ v w, ∑ i, b i (P i v) (P i w) = 0)) :
    (π P).range ⊓ commutator (∀ i, G W i) ≤ ⁅(π P).range, (π P).range⁆ := by
  rintro t ⟨hs, hd⟩
  apply derived_of_characters t hs
  intro χ
  have hfull := pairFull P hP
  obtain ⟨e⟩ := extend (π P).range hfull χ
  let c := fun (i : Fin 4) (x y : W i) ↦ e.C i (gen i x) (gen i y)
  have hc (v w : E) : ∑ i, c i (P i v) (P i w) = 0 := by
    simpa only [c, π_of] using e.sum_zero (π P (FreeGroup.of v)) ⟨_, rfl⟩
      (π P (FreeGroup.of w)) ⟨_, rfl⟩
  obtain ⟨C, hC⟩ := binary_difference P hP c hc (by intros; simp [c]) (by intros; simp [c])
  have ha (i : Fin 4) : IsAlt (C i) := by
    intro x
    rw [hC]
    exact e.alternate _ _
  have hz (v w : E) : ∑ i, C i (P i v) (P i w) = 0 := by
    simp only [hC]
    exact hc v w
  obtain ⟨b, hb, hsum⟩ := split C ha hz
  obtain ⟨e', he'⟩ := BinaryLift.extension P b hsum
  have he (i : Fin 4) (x y : W i) :
      e.C i (gen i x) (gen i y) = e'.C i (gen i x) (gen i y) := by
    rw [he', hb, hC]
  exact e.unique hfull e' (gen (W := W)) (closure_range_gen W) he t hd hs

end Four.BinaryGroup
