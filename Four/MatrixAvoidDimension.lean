import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Dimension of a commutant.  Restricting an intertwiner at one point also
fixes its value at the image point. When no pair can be added, all remaining
intertwiners take values in one common eigenspace. -/

noncomputable section
namespace Four.MatrixAvoid

open Module Submodule LinearMap

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

private theorem common_scalar (Y : V →ₗ[K] V) (F : Submodule K (V →ₗ[K] V))
    (h : ∀ x : V, ∃ a : K, ∀ f ∈ F, Y (f x) = a • f x) :
    ∃ a : K, ∀ f ∈ F, ∀ x : V, Y (f x) = a • f x := by
  classical
  by_cases ht : ∀ f ∈ F, ∀ x : V, f x = 0
  · exact ⟨0, fun f hf x => by rw [ht f hf x, map_zero, smul_zero]⟩
  push Not at ht
  obtain ⟨f,hf,x,hx⟩ := ht
  obtain ⟨a,ha⟩ := h x
  refine ⟨a, ?_⟩
  intro g hg y
  obtain ⟨b,hb⟩ := h y
  by_cases hab : a = b
  · rw [hab, hb g hg]
  obtain ⟨c,hc⟩ := h (x + y)
  have he (s : V →ₗ[K] V) (hs : s ∈ F) : (a-c) • s x = (c-b) • s y := by
    have hh := hc s hs
    rw [map_add, map_add, ha s hs, hb s hs, smul_add] at hh
    rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add]
    simpa [add_comm, add_left_comm, add_assoc] using hh
  have hh : (Y - b • (LinearMap.id : V →ₗ[K] V)) ((a-c) • f x) = 0 := by
    rw [he f hf, map_smul]
    simp [hb f hf]
  rw [map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    ha f hf, ← sub_smul] at hh
  have hac : a = c := by
    simpa [smul_eq_zero, sub_eq_zero, hx, hab] using hh
  subst c
  have hy : g y = 0 := by
    have hh' := he g hg
    simpa [smul_eq_zero, sub_eq_zero, hab] using hh'.symm
  rw [hy, map_zero, smul_zero]

variable [Module.Finite K V]

private theorem bound_factored (W E : Submodule K V) (F : Submodule K (V →ₗ[K] V))
    (hw : ∀ f ∈ F, W ≤ LinearMap.ker f)
    (he : ∀ f ∈ F, ∀ x, f x ∈ E) :
    finrank K F ≤ finrank K (V ⧸ W) * finrank K E := by
  let pass (f : F) : (V ⧸ W) →ₗ[K] E :=
    W.liftQ (LinearMap.codRestrict E f.val (he f.val f.property)) (by
      intro x hx
      exact LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp (hw f.val f.property hx))))
  let Φ : F →ₗ[K] ((V ⧸ W) →ₗ[K] E) :=
    { toFun := pass
      map_add' := by
        intro f g
        apply LinearMap.ext
        intro z
        obtain ⟨x, rfl⟩ := W.mkQ_surjective z
        rfl
      map_smul' := by
        intro a f
        apply LinearMap.ext
        intro z
        obtain ⟨x, rfl⟩ := W.mkQ_surjective z
        rfl }
  have inj : Function.Injective Φ := by
    intro f g hfg
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact congrArg Subtype.val (LinearMap.congr_fun hfg (W.mkQ x))
  rw [← Module.finrank_linearMap K K (V ⧸ W) E]
  exact LinearMap.finrank_le_finrank_of_injective inj

private theorem comm_bound_aux (Y : V →ₗ[K] V)
    (hY : ∀ a : K, 2 * finrank K (LinearMap.ker (Y - a • (LinearMap.id : V →ₗ[K] V)))
      ≤ finrank K V)
    (W : Submodule K V) (F : Submodule K (V →ₗ[K] V))
    (hf : ∀ f ∈ F, ∀ x, f (Y x) = Y (f x))
    (hw : ∀ f ∈ F, W ≤ LinearMap.ker f) :
    2 * finrank K F ≤ finrank K (V ⧸ W) * finrank K V := by
  classical
  by_cases hv : ∃ v : V, v ∉ W ∧ Y v ∉ W ⊔ K ∙ v
  · obtain ⟨v,hv,hyv⟩ := hv
    let W' := (W ⊔ K ∙ v) ⊔ K ∙ (Y v)
    let ev : F →ₗ[K] V :=
      (LinearMap.applyₗ (R := K) (M₂ := V) v).domRestrict F
    let F' := (LinearMap.ker ev).map F.subtype
    have hFdim : finrank K F ≤ finrank K V + finrank K F' := by
      unfold F'
      rw [Submodule.finrank_map_subtype_eq, ← ev.finrank_range_add_finrank_ker]
      exact Nat.add_le_add_right (LinearMap.range ev).finrank_le _
    have hF' : F' ≤ F := by
      rintro f ⟨g, _, rfl⟩
      exact g.property
    have hw' : ∀ f ∈ F', W' ≤ LinearMap.ker f := by
      rintro f ⟨g, hg, rfl⟩
      have hgv : g.val v = 0 := LinearMap.mem_ker.mp hg
      refine sup_le (sup_le (hw g.val g.property) ?_) ?_
      · exact (Submodule.span_singleton_le_iff_mem ..).mpr (LinearMap.mem_ker.mpr hgv)
      · apply (Submodule.span_singleton_le_iff_mem ..).mpr
        apply LinearMap.mem_ker.mpr
        change g.val (Y v) = 0
        rw [hf g.val g.property v, hgv, map_zero]
    have hdim : finrank K (V ⧸ W') + 2 = finrank K (V ⧸ W) := by
      have hh := W'.finrank_quotient_add_finrank
      have he : finrank K W' = finrank K W + 1 + 1 := by
        unfold W'
        rw [Submodule.finrank_sup_span_singleton hyv,
          Submodule.finrank_sup_span_singleton hv]
      have h := W.finrank_quotient_add_finrank
      omega
    have hrec := comm_bound_aux Y hY W' F' (fun f h => hf f (hF' h)) hw'
    rw [← hdim, add_mul]
    omega
  · have hs : ∀ x : V, ∃ a : K, ∀ f ∈ F, Y (f x) = a • f x := by
      intro x
      by_cases hx : x ∈ W
      · refine ⟨0, ?_⟩
        intro f h
        rw [LinearMap.mem_ker.mp (hw f h hx), map_zero, smul_zero]
      have hmem : Y x ∈ W ⊔ K ∙ x := by_contra fun h => hv ⟨x, hx, h⟩
      obtain ⟨y,hy,z,hz,he⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
      refine ⟨a, ?_⟩
      intro f h
      rw [← hf f h, ← he, map_add, map_smul, LinearMap.mem_ker.mp (hw f h hy), zero_add]
    obtain ⟨a,ha⟩ := common_scalar Y F hs
    let E := LinearMap.ker (Y - a • (LinearMap.id : V →ₗ[K] V))
    have he : ∀ f ∈ F, ∀ x, f x ∈ E := by
      intro f h x
      apply LinearMap.mem_ker.mpr
      simp [ha f h x]
    calc
      _ ≤ 2 * (finrank K (V ⧸ W) * finrank K E) :=
        Nat.mul_le_mul_left 2 (bound_factored W E F hw he)
      _ = finrank K (V ⧸ W) * (2 * finrank K E) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hY a)
termination_by finrank K (V ⧸ W)
decreasing_by
  change finrank K (V ⧸ W') < finrank K (V ⧸ W)
  omega

/-- All scalar eigenspaces of dimension at most half imply the half-square
bound on the dimension of any linear space of commuting endomorphisms. -/
theorem comm_bound (Y : V →ₗ[K] V)
    (hY : ∀ a : K, 2 * finrank K (LinearMap.ker (Y - a • (LinearMap.id : V →ₗ[K] V)))
      ≤ finrank K V)
    (F : Submodule K (V →ₗ[K] V))
    (hf : ∀ f ∈ F, ∀ x, f (Y x) = Y (f x)) :
    2 * finrank K F ≤ finrank K V * finrank K V := by
  exact (comm_bound_aux Y hY ⊥ F hf (fun _ _ => bot_le)).trans
    (Nat.mul_le_mul_right _ (Submodule.finrank_quotient_le _))

end Four.MatrixAvoid
