import Four.BinaryFreeDef
import Four.QuantumThreeDef
import Mathlib.GroupTheory.Abelianization.Defs

/-! A commutator correction of a word with all signed margins zero, assuming (19). -/

noncomputable section
namespace Four.BinaryFree

variable {E : Type} [AddCommGroup E] {W : Fin 4 → Type} [∀ i, AddCommGroup (W i)]
variable (P : ∀ i, E →+ W i)

/-- The normalized readings are obtained from the raw readings by deleting zeros. -/
theorem read_gen (i : Fin 4) (w : FreeGroup E) :
    FreeGroup.lift (gen (W := W) i) (raw P i w) = π P w i := by
  have he : (FreeGroup.lift (gen (W := W) i)).comp (raw P i) =
      (Pi.evalMonoidHom (G W) i).comp (π P) := by
    apply FreeGroup.ext_hom
    intro x
    simp
  exact DFunLike.congr_fun he w

/-- Replace a nonzero letter by the letter followed by the inverse zero letter. -/
def insertZero (i : Fin 4) : G W i →* FreeGroup (W i) :=
  FreeGroup.lift fun x => FreeGroup.of x.val * (FreeGroup.of 0)⁻¹

@[simp] theorem insertZero_gen (i : Fin 4) (x : W i) :
    insertZero (W := W) i (gen (W := W) i x) = FreeGroup.of x * (FreeGroup.of 0)⁻¹ := by
  by_cases hx : x = 0
  · subst x
    simp
  · simp [insertZero, gen, hx]

theorem read_delta (i : Fin 4) (w : FreeGroup E) :
    Three.delta (P i) 0 w = insertZero (W := W) i (π P w i) := by
  have he : Three.delta (P i) 0 =
      (insertZero (W := W) i).comp ((Pi.evalMonoidHom (G W) i).comp (π P)) := by
    apply FreeGroup.ext_hom
    intro x
    simp [Three.delta]
  exact DFunLike.congr_fun he w

private theorem commutator_map_le {A B : Type} [Group A] [Group B] (f : A →* B) :
    (commutator A).map f ≤ commutator B := by
  rw [map_commutator_eq, commutator_def]
  exact Subgroup.commutator_mono le_top le_top

/-- The product is finite, so four separate elements of derived groups assemble to
an element of the derived group of the product. -/
theorem π_mem (w : FreeGroup E) (hw : ∀ i, raw P i w ∈ commutator (FreeGroup (W i))) :
    π P w ∈ commutator (∀ i, G W i) := by
  have hp : Subgroup.pi Set.univ (fun i => commutator (G W i)) ≤ commutator (∀ i, G W i) :=
    Subgroup.pi_le_iff.mpr (fun _ => commutator_map_le _)
  apply hp
  apply (Subgroup.mem_pi _).mpr
  intro i _
  exact commutator_map_le (FreeGroup.lift (gen (W := W) i)) ⟨raw P i w, hw i, read_gen P i w⟩

/-- Lift the derived-group correction in the image back to a product of commutators
of point words. Its abelianization is trivial. -/
theorem correct (h19 : (π P).range ⊓ commutator (∀ i, G W i) ≤ ⁅(π P).range, (π P).range⁆)
    (w : FreeGroup E) (hw : ∀ i, raw P i w ∈ commutator (FreeGroup (W i))) :
    ∃ z ∈ commutator (FreeGroup E), π P (w * z⁻¹) = 1 := by
  have h : π P w ∈ ⁅(π P).range, (π P).range⁆ := h19 ⟨⟨w, rfl⟩, π_mem P w hw⟩
  rw [← map_commutator_eq] at h
  obtain ⟨z, hz, he⟩ := h
  exact ⟨z, hz, by rw [map_mul, map_inv, he, mul_inv_cancel]⟩

theorem adjust (h19 : (π P).range ⊓ commutator (∀ i, G W i) ≤ ⁅(π P).range, (π P).range⁆)
    (w : FreeGroup E) (hw : ∀ i, raw P i w ∈ commutator (FreeGroup (W i))) :
    ∃ v, Abelianization.of v = Abelianization.of w ∧ ∀ i, Three.delta (P i) 0 v = 1 := by
  obtain ⟨z, hz, he⟩ := correct P h19 w hw
  refine ⟨w * z⁻¹, ?_, ?_⟩
  · rw [← Abelianization.ker_of, MonoidHom.mem_ker] at hz
    rw [map_mul, map_inv, hz, inv_one, mul_one]
  · intro i
    rw [read_delta, he, Pi.one_apply, map_one]

end Four.BinaryFree
