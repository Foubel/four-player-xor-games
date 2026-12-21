import Four.RadicalDef
import Four.CharAng

/-! Lifts from a subgroup of the projected radical and the resulting symmetric form. -/
noncomputable section
namespace Four.Integrate
open scoped BigOperators ComplexConjugate Classical

variable {A : Type} [AddCommGroup A] [Fintype A]

/-- The selected lifts need not define a homomorphism. Symmetry of their restrictions
to K first gives independence of any vertical component, then additivity by transposition. -/
theorem lifts (H : AddSubgroup (A × AddChar A ℂ)) (K : AddSubgroup A)
    (hK : K ≤ (radical H).map (AddMonoidHom.fst _ _)) :
    ∃ (s : K → H) (C : Bi K), (∀ k : K, (s k).val.1 = ↑k) ∧ IsSymm C ∧
      ∀ h t : K, (s h).val.2 (t : A) = e (C h t) := by
  have hex (k : K) : ∃ z : H, z.val.1 = (k : A) ∧ z.val ∈ radical H := by
    obtain ⟨z,hz,hk⟩ := hK k.property
    exact ⟨⟨z,radical_le H hz⟩,hk,hz⟩
  choose s hs hrad using hex
  let L : K → K →+ Ang := fun k ↦ (charAng (s k).val.2).comp K.subtype
  have hL (h t : K) : e (L h t) = (s h).val.2 (t : A) := e_charAng _ _
  have hsym (h t : K) : L h t = L t h := by
    have hc := (mem_radical.mp (hrad h)).2 _ (s t).property
    rw [hs,hs] at hc
    exact e_injective (by rw [hL,hL,hc])
  have ha (x y : K) : L (x + y) = L x + L y := by
    ext z
    rw [hsym, map_add, hsym z x, hsym z y, AddMonoidHom.add_apply]
  exact ⟨s,AddMonoidHom.mk' L ha,hs,hsym,fun h t ↦ (hL h t).symm⟩

end Four.Integrate
