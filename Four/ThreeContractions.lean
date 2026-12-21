import Four.ThreeContractionsWord
import Four.ThreeRound

/-! Classical rounding for Hermitian contractions on a common space.
The joint word obstruction supplies the same kernel inclusion as in
the projective model. No dilation, completeness or attainment is assumed. -/
noncomputable section
namespace Four.Three.Contractions
open ThreeFree
open scoped IsMulCommutative

variable {E X Y Z : Type} {a : E → X} {b : E → Y} {c : E → Z} {s : E → ℂ}

/-- For each player, the value on a generator of the abelian quotient
depends only on the local question. -/
private theorem descend (j : E) (q : E → X) (J : Subgroup (FreeGroup E)) [J.Normal]
    (hj : K j q ≤ J) (u : (FreeGroup E ⧸ J) → Ang) :
    ∃ f : X → Ang, ∀ i, f (q i) = u (QuotientGroup.mk' J (FreeGroup.of i)) := by
  let v (i : E) := u (QuotientGroup.mk' J (FreeGroup.of i))
  have hv : Function.FactorsThrough v q :=
    fun _ _ he => congrArg u (same_question j q J hj he)
  exact ⟨Function.extend q v 0, hv.extend_apply 0⟩

theorem Approx.phase_connected (h : Approx a b c s) (hs : ∀ i, Sign (s i))
    (j : E) (hc : ThreeFree.Connected a b c) :
    ∃ (u : X → Ang) (v : Y → Ang) (w : Z → Ang),
      ∀ i, Four.e (u (a i) + v (b i) + w (c i)) = s i := by
  choose t ht using fun i => sign_phase (s i) (hs i)
  let χ := FreeGroup.lift fun i => t i * (t j)⁻¹
  have heχ : expUnit.comp χ =
      FreeGroup.lift fun i => signUnit (s i) (hs i) * (signUnit (s j) (hs j))⁻¹ := by
    apply FreeGroup.ext_hom
    intro i
    simp [χ, ht]
  have hk : K j a ⊓ K j b ⊓ K j c ≤ χ.ker := by
    intro x hx
    have hr := h.word hs j x (MonoidHom.mem_ker.mp hx.1.1) (MonoidHom.mem_ker.mp hx.1.2)
      (MonoidHom.mem_ker.mp hx.2)
    rw [← heχ, MonoidHom.comp_apply] at hr
    rw [MonoidHom.mem_ker]
    exact congrArg Multiplicative.ofAdd (e_injective
      ((congrArg (fun z : ℂˣ => (z : ℂ)) hr).trans e_zero.symm))
  let J := K j a ⊔ commutator (FreeGroup E)
  let L := K j b ⊔ commutator (FreeGroup E)
  let N := K j c ⊔ commutator (FreeGroup E)
  let : IsMulCommutative (FreeGroup E ⧸ J) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_sup_right
  let : IsMulCommutative (FreeGroup E ⧸ L) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_sup_right
  let : IsMulCommutative (FreeGroup E ⧸ N) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_sup_right
  have hχ : J ⊓ L ⊓ N ≤ χ.ker := (ThreeFree.three_kernel j a b c hc).trans
    (sup_le hk (Abelianization.commutator_subset_ker χ))
  obtain ⟨u,v,w,he⟩ := split_phase (QuotientGroup.mk' J) (QuotientGroup.mk' L)
    (QuotientGroup.mk' N) χ (by simp only [QuotientGroup.ker_mk']; exact hχ)
  obtain ⟨f,hf⟩ := descend j a J le_sup_left u
  obtain ⟨g,hg⟩ := descend j b L le_sup_left v
  obtain ⟨k,hk⟩ := descend j c N le_sup_left w
  refine ⟨f, g, fun z => k z + (t j).toAdd, fun i => ?_⟩
  change e (f (a i) + g (b i) + (k (c i) + (t j).toAdd)) = s i
  rw [hf, hg, hk, ← add_assoc, he]
  have hi : χ (FreeGroup.of i) * t j = t i := by simp [χ]
  rw [← toAdd_mul, hi]
  exact congrArg (fun z : ℂˣ => (z : ℂ)) (ht i)

theorem Approx.phase (h : Approx a b c s) (hs : ∀ i, Sign (s i)) :
    ∃ (u : X → Ang) (v : Y → Ang) (w : Z → Ang),
      ∀ i, Four.e (u (a i) + v (b i) + w (c i)) = s i := by
  apply ThreeFree.glue
  intro d
  induction d using Quot.inductionOn with
  | _ j =>
    let q := ThreeFree.component a b c
    let I := {i // q i = q j}
    let f : I → E := Subtype.val
    have hc : ThreeFree.Connected (a ∘ f) (b ∘ f) (c ∘ f) :=
      ThreeFree.connected_fiber (q j)
    obtain ⟨u,v,w,he⟩ := (h.comp f).phase_connected (fun i => hs (f i)) ⟨j,rfl⟩ hc
    exact ⟨u,v,w,fun i hi => he ⟨i,hi⟩⟩

/-- Supremal success one for commuting Hermitian contractions on each
clause of a finite support forces a deterministic bias at least 1/2. -/
theorem SupOne.classical [Fintype E] {p : E → ℝ} (h : SupOne a b c s p) (hp : ∀ i, 0 < p i)
    (hmass : ∑ i, p i = 1) (hs : ∀ i, Sign (s i)) :
    ∃ (f : X → ℝ) (g : Y → ℝ) (k : Z → ℝ),
      (∀ x, f x = 1 ∨ f x = -1) ∧ (∀ y, g y = 1 ∨ g y = -1) ∧
      (∀ z, k z = 1 ∨ k z = -1) ∧
      (1 : ℝ) / 2 ≤ ∑ i, p i * ((s i).re * f (a i) * g (b i) * k (c i)) := by
  obtain ⟨u,v,w,hu⟩ := (h.approx hp hmass hs).phase hs
  exact phase_classical p hmass hs u v w hu

end Four.Three.Contractions
