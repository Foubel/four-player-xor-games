import Four.QuantumThree
import Four.ThreeFree
import Four.ThreePhaseExtend

/-! A connected three-player game with arbitrarily small clause residuals
has an exact solution by local phases. -/

noncomputable section
namespace Four.Three
open ThreeFree
open scoped IsMulCommutative

variable {E X Y Z : Type} {a : E → X} {b : E → Y} {c : E → Z} {s : E → ℂ}

def expUnit : Multiplicative Ang →* ℂˣ where
  toFun t := Units.mk0 (e t.toAdd) (by
    intro h
    simpa [h] using norm_e t.toAdd)
  map_one' := Units.ext e_zero
  map_mul' x y := Units.ext (e_add x.toAdd y.toAdd)

theorem sign_phase (z : ℂ) (hz : Sign z) :
    ∃ t : Multiplicative Ang, expUnit t = signUnit z hz := by
  let w : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr (by rcases hz with rfl | rfl <;> simp)⟩
  let φ := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  refine ⟨Multiplicative.ofAdd (φ.symm w), Units.ext ?_⟩
  change e (φ.symm w) = z
  rw [e, ← AddCircle.homeomorphCircle_apply one_ne_zero]
  exact congrArg (fun v : Circle => (v : ℂ)) (φ.apply_symm_apply w)

/-- The normalized angle character kills every word killed by all three
normalized question projections. -/
private theorem angle_kernel (h : Approx a b c s) (hs : ∀ i, Sign (s i)) (e₀ : E)
    (t : E → Multiplicative Ang) (ht : ∀ i, expUnit (t i) = signUnit (s i) (hs i)) :
    K e₀ a ⊓ K e₀ b ⊓ K e₀ c ≤ (FreeGroup.lift fun i => t i * (t e₀)⁻¹).ker := by
  have hh : expUnit.comp (FreeGroup.lift fun i => t i * (t e₀)⁻¹) =
      FreeGroup.lift fun i => signUnit (s i) (hs i) * (signUnit (s e₀) (hs e₀))⁻¹ := by
    apply FreeGroup.ext_hom
    intro i
    simp [ht]
  intro x hx
  have hx' := h.word hs e₀ x (MonoidHom.mem_ker.mp hx.1.1) (MonoidHom.mem_ker.mp hx.1.2)
    (MonoidHom.mem_ker.mp hx.2)
  rw [← hh, MonoidHom.comp_apply] at hx'
  rw [MonoidHom.mem_ker]
  exact congrArg Multiplicative.ofAdd (e_injective
    ((congrArg (fun z : ℂˣ => (z : ℂ)) hx').trans e_zero.symm))

/-- The factor on a quotient descends to question labels because normalized
generators of clauses with the same question have the same quotient image. -/
private theorem on_questions (e₀ : E) (a : E → X) (J : Subgroup (FreeGroup E)) [J.Normal]
    (hJ : K e₀ a ≤ J) (u : (FreeGroup E ⧸ J) → Ang) :
    ∃ f : X → Ang, ∀ i, f (a i) = u (QuotientGroup.mk' J (FreeGroup.of i)) := by
  let g (i : E) := u (QuotientGroup.mk' J (FreeGroup.of i))
  have hg : Function.FactorsThrough g a :=
    fun _ _ hij => congrArg u (same_question e₀ a J hJ hij)
  exact ⟨Function.extend a g 0, hg.extend_apply 0⟩

/-- An exact local phase solution for a connected component, with no
finiteness requirement and no attainment hypothesis. -/
theorem Approx.phase_connected (h : Approx a b c s) (hs : ∀ i, Sign (s i))
    (e₀ : E) (hc : ThreeFree.Connected a b c) :
    ∃ (u : X → Ang) (v : Y → Ang) (w : Z → Ang),
      ∀ i, Four.e (u (a i) + v (b i) + w (c i)) = s i := by
  choose t ht using fun i => sign_phase (s i) (hs i)
  let χ := FreeGroup.lift fun i => t i * (t e₀)⁻¹
  let J := K e₀ a ⊔ commutator (FreeGroup E)
  let L := K e₀ b ⊔ commutator (FreeGroup E)
  let M := K e₀ c ⊔ commutator (FreeGroup E)
  let : IsMulCommutative (FreeGroup E ⧸ J) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_sup_right
  let : IsMulCommutative (FreeGroup E ⧸ L) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_sup_right
  let : IsMulCommutative (FreeGroup E ⧸ M) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_sup_right
  have hχ : J ⊓ L ⊓ M ≤ χ.ker :=
    (ThreeFree.three_kernel e₀ a b c hc).trans
      (sup_le (angle_kernel h hs e₀ t ht) (Abelianization.commutator_subset_ker χ))
  obtain ⟨u,v,w,he⟩ := split_phase (QuotientGroup.mk' J) (QuotientGroup.mk' L)
    (QuotientGroup.mk' M) χ (by simp only [QuotientGroup.ker_mk']; exact hχ)
  obtain ⟨f,hf⟩ := on_questions e₀ a J le_sup_left u
  obtain ⟨g,hg⟩ := on_questions e₀ b L le_sup_left v
  obtain ⟨k,hk⟩ := on_questions e₀ c M le_sup_left w
  refine ⟨f, g, fun z => k z + (t e₀).toAdd, fun i => ?_⟩
  change e (f (a i) + g (b i) + (k (c i) + (t e₀).toAdd)) = s i
  rw [hf, hg, hk, ← add_assoc, he]
  have hi : χ (FreeGroup.of i) * t e₀ = t i := by simp [χ]
  rw [← toAdd_mul, hi]
  exact congrArg (fun z : ℂˣ => (z : ℂ)) (ht i)

end Four.Three
