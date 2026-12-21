import Four.BinaryQuantumWord
import Four.ThreePhase

/-! Local phases from the joint relation test and equality of the two integer lattices. -/

noncomputable section
namespace Four

variable {E : Type} [AddCommGroup E] {W : Fin 4 → Type} [∀ i, AddCommGroup (W i)]

namespace BinaryFree

variable (P : ∀ i, E →+ W i)

/-- The four integer margins bundled into a single morphism. -/
def margins : Abelianization (FreeGroup E) →* ∀ i, Abelianization (FreeGroup (W i)) :=
  MonoidHom.pi fun i => Abelianization.map (raw P i)

theorem margins_ker : (margins P).ker = K P := by
  ext x
  simp only [MonoidHom.mem_ker, K, Subgroup.mem_iInf, funext_iff, Pi.one_apply,
    margins, MonoidHom.pi_apply]

theorem margins_of (x : E) (i : Fin 4) :
    margins P (Abelianization.of (FreeGroup.of x)) i =
      Abelianization.of (FreeGroup.of (P i x)) := by
  simp [margins]

/-- Every angle character trivial on the freely cancelling relations is a sum
of four local angles whenever the ordered and marginal lattices agree. -/
theorem phase_of_relation (heq : O P = K P) (t : E → Multiplicative Ang)
    (ht : ∀ w, (∀ i, raw P i w = 1) → FreeGroup.lift t w = 1) :
    ∃ u : ∀ i, W i → Ang, ∀ x, (∑ i, u i (P i x)) = (t x).toAdd := by
  let χ := Abelianization.lift (FreeGroup.lift t)
  have hk : (margins P).ker ≤ χ.ker := by
    rw [margins_ker, ← heq]
    rintro _ ⟨w, hw, rfl⟩
    exact MonoidHom.mem_ker.mpr (ht w fun i => MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp hw i))
  obtain ⟨φ, hφ⟩ := Three.extend_phase (margins P) χ hk
  have split (p : ∀ i, Abelianization (FreeGroup (W i))) :
      (∑ i, (φ (Pi.mulSingle i (p i))).toAdd) = (φ p).toAdd := by
    rw [← toAdd_prod, ← map_prod, Finset.univ_prod_mulSingle]
  refine ⟨fun i a => (φ (Pi.mulSingle i (Abelianization.of (FreeGroup.of a)))).toAdd, ?_⟩
  intro x
  have h := split (margins P (Abelianization.of (FreeGroup.of x)))
  simpa only [margins_of, hφ, χ, Abelianization.lift_apply_of, FreeGroup.lift_apply_of] using h

end BinaryFree

namespace BinaryQuantum

variable {P : ∀ i, E →+ W i} {s : E → ℂ}

/-- Approximate perfect play implies an exact local factorization of the signs
on every support for which the lattice equality has been proved. -/
theorem Approx.phase (h : Approx P s) (hs : ∀ i, Sign (s i)) (heq : BinaryFree.O P = BinaryFree.K P) :
    ∃ u : ∀ i, W i → Ang, ∀ x, Four.e (∑ i, u i (P i x)) = s x := by
  choose t ht using fun x => Three.sign_phase (s x) (hs x)
  have hm : Three.expUnit.comp (FreeGroup.lift t) =
      FreeGroup.lift (fun x => Three.signUnit (s x) (hs x)) := by
    apply FreeGroup.ext_hom
    intro x
    simp [ht]
  have hr (w : FreeGroup E) (hw : ∀ i, BinaryFree.raw P i w = 1) : FreeGroup.lift t w = 1 := by
    have hz := h.word hs w hw
    rw [← hm, MonoidHom.comp_apply] at hz
    exact congrArg Multiplicative.ofAdd (e_injective
      ((congrArg (fun z : ℂˣ => (z : ℂ)) hz).trans e_zero.symm))
  obtain ⟨u, hu⟩ := BinaryFree.phase_of_relation P heq t hr
  refine ⟨u, ?_⟩
  intro x
  rw [hu]
  exact congrArg (fun z : ℂˣ => (z : ℂ)) (ht x)

end BinaryQuantum
end Four
