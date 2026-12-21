import Four.BinaryGroupThird
import Four.ThreePhaseExtend

/-! Extending a character from the intersection with the ambient derived subgroup. -/

noncomputable section
namespace Four.BinaryGroup
variable {F : Type} [Group F]

abbrev Character (S : Subgroup F) := S →* Multiplicative Ang

/-- Agreement is required on the intersection with the ambient derived subgroup. -/
structure Extension (S : Subgroup F) (χ : Character S) where
  φ : Character (commutator F)
  agree : ∀ x (hx : x ∈ commutator F) (hs : x ∈ S), φ ⟨x, hx⟩ = χ ⟨x, hs⟩

lemma kills_derived {S : Subgroup F} (χ : Character S)
    {x : F} (hs : x ∈ S) (hx : x ∈ ⁅S, S⁆) : χ ⟨x, hs⟩ = 1 := by
  rw [← Subgroup.map_subtype_commutator] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker χ hy)

/-- Abelianizing the derived subgroup suffices because its own commutator
subgroup is already killed by the original character. -/
theorem extend_of (S : Subgroup F)
    (h : ⁅commutator F, commutator F⁆ ≤ ⁅S, S⁆) (χ : Character S) : Nonempty (Extension S χ) := by
  let D := commutator F
  let p : (↥(D ⊓ S : Subgroup F)) →* Abelianization D :=
    Abelianization.of.comp (Subgroup.inclusion inf_le_left)
  let r : (↥(D ⊓ S : Subgroup F)) →* S := Subgroup.inclusion inf_le_right
  have hk : p.ker ≤ (χ.comp r).ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    refine kills_derived χ (x.property.2) (h ?_)
    rw [← Subgroup.map_subtype_commutator]
    refine ⟨⟨x, x.property.1⟩, ?_, rfl⟩
    rw [← Abelianization.ker_of (↥D)]
    exact hx
  obtain ⟨ψ, hψ⟩ := Four.Three.extend_phase p (χ.comp r) hk
  exact ⟨⟨ψ.comp Abelianization.of, fun x hx hs ↦ hψ ⟨x, hx, hs⟩⟩⟩

variable {G : Fin 4 → Type} [∀ i, Group (G i)] (S : Subgroup (∀ i, G i))

theorem extend (h : PairFull S) (χ : Character S) : Nonempty (Extension S χ) :=
  extend_of S ((Subgroup.commutator_mono_right le_top).trans (third_le S h)) χ

end Four.BinaryGroup
