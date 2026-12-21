import Four.QuantumThreeDef
import Four.ThreeGroupDef
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! Splitting the join of the kernels of two normalized projections on a free group. -/
noncomputable section
namespace Four.ThreeFree

variable {E X Y : Type}

abbrev p (e₀ : E) (a : E → X) := Four.Three.delta a e₀
abbrev K (e₀ : E) (a : E → X) := (p e₀ a).ker

@[simp] theorem p_of (e₀ : E) (a : E → X) (i : E) :
    p e₀ a (FreeGroup.of i) = FreeGroup.of (a i) * (FreeGroup.of (a e₀))⁻¹ :=
  FreeGroup.lift_apply_of

theorem base_mem (e₀ : E) (a : E → X) : FreeGroup.of e₀ ∈ K e₀ a := by
  rw [MonoidHom.mem_ker, p_of, mul_inv_cancel]

theorem same_question (e₀ : E) (a : E → X) (J : Subgroup (FreeGroup E)) [J.Normal]
    (hJ : K e₀ a ≤ J) {i j : E} (h : a i = a j) :
    QuotientGroup.mk' J (FreeGroup.of i) = QuotientGroup.mk' J (FreeGroup.of j) := by
  apply (QuotientGroup.eq_iff_div_mem (N := J)).mpr
  apply hJ
  rw [MonoidHom.mem_ker, map_div, p_of, p_of, h, div_eq_mul_inv, mul_inv_cancel]

/-- Every assignment constant on the fibres and trivial at the distinguished clause
factors through the normalized projection. Questions outside the image can be sent to 1. -/
theorem lift_kills {G : Type} [Group G] (e₀ : E) (a : E → X) (f : E → G)
    (h₀ : f e₀ = 1) (he : ∀ i j, a i = a j → f i = f j) :
    K e₀ a ≤ (FreeGroup.lift f).ker := by
  classical
  let g : X → G := fun x ↦ if h : ∃ i, a i = x then f h.choose else 1
  have hg (i : E) : g (a i) = f i := by
    have hex : ∃ j, a j = a i := ⟨i,rfl⟩
    rw [show g (a i) = _ from dite_eq_left hex]
    exact he _ _ hex.choose_spec
  have hh : (FreeGroup.lift g).comp (p e₀ a) = FreeGroup.lift f := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply, p_of, map_mul, map_inv, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, hg, hg, h₀, inv_one, mul_one]
  intro x hx
  rw [MonoidHom.mem_ker, ← hh, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hx, map_one]

/-- Representatives in L of all cosets modulo J. They form a pointed set-theoretic section. -/
theorem section_in {G : Type} [Group G] (J L : Subgroup G) [J.Normal] [L.Normal]
    (h : J ⊔ L = ⊤) :
    ∃ r : (G ⧸ J) → G, r 1 = 1 ∧ ∀ z, r z ∈ L ∧ QuotientGroup.mk' J (r z) = z := by
  classical
  have hex (z : G ⧸ J) : ∃ t : G, t ∈ L ∧ QuotientGroup.mk' J t = z := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective J z
    have hx : x ∈ J ⊔ L := by rw [h]; exact Subgroup.mem_top _
    obtain ⟨j,hj,t,ht,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
    have hq : QuotientGroup.mk' J j = 1 := (QuotientGroup.eq_one_iff _).mpr hj
    exact ⟨t,ht,by rw [map_mul,hq,one_mul]⟩
  choose r hr using hex
  refine ⟨fun z ↦ if z = 1 then 1 else r z, by simp, ?_⟩
  intro z
  by_cases hz : z = 1
  · subst z; simp
  · simp only [ite_eq_right hz]; exact hr z

/-- The lettering of the free generators by pointed representatives in L gives a
homomorphism killing both kernels. It acts as the identity after quotienting by their join. -/
theorem split (e₀ : E) (a : E → X) (b : E → Y)
    (L : Subgroup (FreeGroup E)) [L.Normal] (h : K e₀ a ⊔ K e₀ b ⊔ L = ⊤) :
    ∃ u : FreeGroup E →* FreeGroup E, K e₀ a ⊔ K e₀ b ≤ u.ker ∧
      ∀ x, u x ∈ L ∧ x * (u x)⁻¹ ∈ K e₀ a ⊔ K e₀ b := by
  let J := K e₀ a ⊔ K e₀ b
  let q := QuotientGroup.mk' J
  obtain ⟨r,hr₀,hr⟩ := section_in J L h
  let f : E → FreeGroup E := fun i ↦ r (q (FreeGroup.of i))
  have hf₀ : f e₀ = 1 := by
    have hm : FreeGroup.of e₀ ∈ J := Subgroup.mem_sup_left (base_mem e₀ a)
    have hq : q (FreeGroup.of e₀) = 1 := (QuotientGroup.eq_one_iff _).mpr hm
    exact (congrArg r hq).trans hr₀
  let u := FreeGroup.lift f
  have hu : q.comp u = q := by
    apply FreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply]
    change q (FreeGroup.lift f (FreeGroup.of i)) = _
    rw [FreeGroup.lift_apply_of]
    exact (hr _).2
  have hrange : u.range ≤ L := by
    apply FreeGroup.range_lift_le
    rintro _ ⟨i,rfl⟩
    exact (hr _).1
  refine ⟨u, sup_le ?_ ?_, ?_⟩
  · exact lift_kills e₀ a f hf₀ (fun i j hij ↦ congrArg r (same_question e₀ a J le_sup_left hij))
  · exact lift_kills e₀ b f hf₀ (fun i j hij ↦ congrArg r (same_question e₀ b J le_sup_right hij))
  · intro x
    refine ⟨hrange ⟨x,rfl⟩,?_⟩
    rw [← div_eq_mul_inv]
    apply (QuotientGroup.eq_iff_div_mem (N := J)).mp
    exact (DFunLike.congr_fun hu x).symm

theorem kernelSplit (e₀ : E) (a : E → X) (b : E → Y) : KernelSplit (K e₀ a) (K e₀ b) :=
  fun L _ h ↦ split e₀ a b L h

variable {Z : Type}

/-- The clause graph has an edge when two clauses share a question of one player. -/
def Connected (a : E → X) (b : E → Y) (c : E → Z) : Prop :=
  ∀ i j, Relation.EqvGen (fun i j => a i = a j ∨ b i = b j ∨ c i = c j) i j

/-- In the quotient by the three kernels, every generator in a connected component
has the same image. The chosen base clause maps to the identity. -/
theorem join_top (e₀ : E) (a : E → X) (b : E → Y) (c : E → Z) (h : Connected a b c) :
    K e₀ a ⊔ K e₀ b ⊔ K e₀ c = ⊤ := by
  let J := K e₀ a ⊔ K e₀ b ⊔ K e₀ c
  let q := QuotientGroup.mk' J
  have ha : K e₀ a ≤ J := le_sup_left.trans le_sup_left
  have hb : K e₀ b ≤ J := le_sup_right.trans le_sup_left
  have hc : K e₀ c ≤ J := le_sup_right
  have he (i j : E) : q (FreeGroup.of i) = q (FreeGroup.of j) := by
    induction h i j with
    | rel i j hij =>
      rcases hij with hij | hij | hij
      · exact same_question e₀ a J ha hij
      · exact same_question e₀ b J hb hij
      · exact same_question e₀ c J hc hij
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have h₀ : q (FreeGroup.of e₀) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (ha (base_mem e₀ a))
  apply top_unique
  rw [← FreeGroup.closure_range_of E, Subgroup.closure_le]
  rintro _ ⟨i,rfl⟩
  exact (QuotientGroup.eq_one_iff _).mp ((he i e₀).trans h₀)

end Four.ThreeFree
