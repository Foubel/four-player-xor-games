import Four.BinaryFreeAdjust
import Four.QuantumThreeWords

/-! Equality of the lattices of ordered relations and zero signed margins under (19).
The abelianization of the free group on clauses records their signed multiplicities. -/

noncomputable section
namespace Four.BinaryFree

variable {E : Type} [AddCommGroup E] {W : Fin 4 → Type} [∀ i, AddCommGroup (W i)]
variable (P : ∀ i, E →+ W i)

/-- Substitution of each point by that point followed by the inverse of the base
point produces the normalized word in every reading, with zero retained. -/
theorem raw_delta (i : Fin 4) (v : FreeGroup E) :
    raw P i (Three.delta id 0 v) = Three.delta (P i) 0 v := by
  have he : FreeGroup.lift (@FreeGroup.of (W i)) = MonoidHom.id (FreeGroup (W i)) := by
    apply FreeGroup.ext_hom
    intro x
    simp
  simpa only [raw, he, MonoidHom.id_apply] using Three.lift_delta (P i) FreeGroup.of 0 v

/-- Zero signed margins imply zero total exponent. It therefore costs no signed
multiplicity to insert the inverse base point after every positive letter. -/
theorem normalize_counts (w v : FreeGroup E)
    (hw : ∀ i, raw P i w ∈ commutator (FreeGroup (W i)))
    (hv : Abelianization.of v = Abelianization.of w) :
    Abelianization.of (Three.delta id 0 v) = Abelianization.of w := by
  let c : FreeGroup (W 0) →* Abelianization (FreeGroup E) :=
    FreeGroup.lift fun _ => Abelianization.of (FreeGroup.of 0)
  let f := c.comp (raw P 0)
  have hf : f w = 1 := MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker c (hw 0))
  have hv' : f v = f w := congrArg (Abelianization.lift f) hv
  have hm : Abelianization.of.comp (Three.delta (id : E → E) 0) =
      Abelianization.of * f⁻¹ := by
    apply FreeGroup.ext_hom
    intro x
    simp [Three.delta, f, c]
  change Abelianization.of.comp (Three.delta id 0) v = _
  rw [hm, MonoidHom.mul_apply, MonoidHom.inv_apply, hv', hf, inv_one, mul_one, hv]

/-- The witness has alternating signs since it comes from the substitution
x ↦ x 0⁻¹. All four raw words reduce to the identity. -/
theorem ordered (h19 : (π P).range ⊓ commutator (∀ i, G W i) ≤ ⁅(π P).range, (π P).range⁆)
    (w : FreeGroup E) (hw : ∀ i, raw P i w ∈ commutator (FreeGroup (W i))) :
    ∃ v, Abelianization.of (Three.delta id 0 v) = Abelianization.of w ∧
      ∀ i, raw P i (Three.delta id 0 v) = 1 := by
  obtain ⟨v, hv, he⟩ := adjust P h19 w hw
  exact ⟨v, normalize_counts P w v hw hv, fun i => (raw_delta P i v).trans (he i)⟩

/-- Relations whose readings all freely cancel, recorded by signed counts. -/
def O : Subgroup (Abelianization (FreeGroup E)) :=
  (⨅ i, (raw P i).ker).map Abelianization.of

/-- Signed counts with all integer margins zero. -/
def K : Subgroup (Abelianization (FreeGroup E)) :=
  ⨅ i, (Abelianization.map (raw P i)).ker

theorem mem_K (w : FreeGroup E) :
    Abelianization.of w ∈ K P ↔ ∀ i, raw P i w ∈ commutator (FreeGroup (W i)) := by
  simp only [K, Subgroup.mem_iInf, MonoidHom.mem_ker, Abelianization.map_of,
    ← Abelianization.ker_of]

theorem O_le_K : O P ≤ K P := by
  rintro _ ⟨w, hw, rfl⟩
  apply (mem_K P w).mpr
  intro i
  rw [MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp hw i)]
  exact Subgroup.one_mem _

/-- Equality as subgroups of the free abelian group of point multiplicities. -/
theorem lattice_eq (h19 : (π P).range ⊓ commutator (∀ i, G W i) ≤ ⁅(π P).range, (π P).range⁆) :
    O P = K P := by
  refine le_antisymm (O_le_K P) ?_
  intro x hx
  obtain ⟨w, hw⟩ : ∃ w : FreeGroup E, Abelianization.of w = x :=
    QuotientGroup.mk'_surjective (commutator (FreeGroup E)) x
  subst x
  obtain ⟨v, hv, he⟩ := ordered P h19 w ((mem_K P w).mp hx)
  exact ⟨Three.delta id 0 v, Subgroup.mem_iInf.mpr fun i => MonoidHom.mem_ker.mpr (he i), hv⟩

end Four.BinaryFree
