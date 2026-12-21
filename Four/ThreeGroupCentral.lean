import Four.ThreeGroupDef
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! Centrality modulo the commutator of two of the normal subgroups. -/

namespace Four.ThreeGroup
open scoped commutatorElement

variable {G : Type} [Group G] (K L M : Subgroup G) [K.Normal] [L.Normal] [M.Normal]

lemma central (h : K ⊔ L ⊔ M = ⊤) :
    ⁅(K ⊔ L) ⊓ (K ⊔ M), (⊤ : Subgroup G)⁆ ≤ K ⊔ ⁅L, M⁆ := by
  rw [← h, Subgroup.commutator_sup_left, Subgroup.commutator_sup_left]
  refine sup_le (sup_le ((Subgroup.commutator_le_right _ K).trans le_sup_left) ?_) ?_
  · refine (Subgroup.commutator_mono_left inf_le_right).trans ?_
    rw [Subgroup.commutator_sup_right, Subgroup.commutator_comm M L]
    exact sup_le_sup (Subgroup.commutator_le_left _ _) le_rfl
  · refine (Subgroup.commutator_mono_left inf_le_left).trans ?_
    rw [Subgroup.commutator_sup_right]
    exact sup_le_sup (Subgroup.commutator_le_left _ _) le_rfl

omit [L.Normal] in
lemma residual (u v : G →* G)
    (hu : ∀ x, u x ∈ L ∧ x * (u x)⁻¹ ∈ K ⊔ M)
    (hv : ∀ x, v x ∈ M ∧ x * (v x)⁻¹ ∈ K ⊔ L) (x : G) :
    x * (u x * v x)⁻¹ ∈ (K ⊔ L) ⊓ (K ⊔ M) := by
  rw [mul_inv_rev, ← mul_assoc]
  refine ⟨(K ⊔ L).mul_mem (hv x).2 ((K ⊔ L).inv_mem (Subgroup.mem_sup_right (hu x).1)), ?_⟩
  have hn : (K ⊔ M).Normal := inferInstance
  rw [mul_assoc]
  apply hn.mem_comm
  rw [mul_assoc]
  exact (K ⊔ M).mul_mem ((K ⊔ M).inv_mem (Subgroup.mem_sup_right (hv x).1)) (hn.mem_comm (hu x).2)

lemma commute_quotient {H : Subgroup G} [H.Normal] {x y : G} (h : ⁅x, y⁆ ∈ H) :
    Commute (QuotientGroup.mk' H x) (QuotientGroup.mk' H y) := by
  rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr h

lemma prod_map (u v : G →* G)
    (hu : ∀ x, u x ∈ L) (hv : ∀ x, v x ∈ M) (x y : G) :
    let q := QuotientGroup.mk' (K ⊔ ⁅L, M⁆)
    q (u (x*y) * v (x*y)) = q (u x * v x) * q (u y * v y) := by
  have h : ⁅u y, v x⁆ ∈ K ⊔ ⁅L, M⁆ :=
    Subgroup.mem_sup_right (Subgroup.commutator_mem_commutator (hu y) (hv x))
  simp only [map_mul]
  exact (commute_quotient h).mul_mul_mul_comm _ _

/-- If the discrepancy from a product is central, it vanishes on the derived group. -/
lemma derived {H : Type} [Group H] (q : G →* H) (p : G → G)
    (hp1 : p 1 = 1) (hp : ∀ x y, q (p (x*y)) = q (p x) * q (p y))
    (hc : ∀ x y, Commute (q (x * (p x)⁻¹)) (q y))
    {w : G} (hw : w ∈ commutator G) : q (w * (p w)⁻¹) = 1 := by
  let c : G →* H := {
    toFun := fun x ↦ q (x * (p x)⁻¹)
    map_one' := by simp [hp1]
    map_mul' := by
      intro x y
      have hy := (hc y ((p x)⁻¹)).eq
      simp only [map_mul, map_inv] at hy
      simp only [map_mul, map_inv, hp, mul_inv_rev]
      rw [mul_assoc, ← mul_assoc (q y), hy, mul_assoc]
  }
  have hk : commutator G ≤ c.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [MonoidHom.mem_ker, map_commutatorElement]
    exact (hc x (y * (p y)⁻¹)).commutator_eq
  exact MonoidHom.mem_ker.mp (hk hw)

lemma derived_mem (h : K ⊔ L ⊔ M = ⊤)
    (hKL : KernelSplit K L) (hKM : KernelSplit K M)
    {w : G} (hd : w ∈ commutator G) (hl : w ∈ K ⊔ L) (hm : w ∈ K ⊔ M) :
    w ∈ K ⊔ ⁅L, M⁆ := by
  obtain ⟨u, uk, hu⟩ := hKM L (by rw [sup_right_comm]; exact h)
  obtain ⟨v, vk, hv⟩ := hKL M h
  let q := QuotientGroup.mk' (K ⊔ ⁅L, M⁆)
  have hc (x y : G) : Commute (q (x * (u x * v x)⁻¹)) (q y) :=
    commute_quotient (Subgroup.commutator_le.mp (central K L M h) _
      (residual K L M u v hu hv x) y (Subgroup.mem_top _))
  have hz := derived q (fun x ↦ u x * v x) (by simp)
    (prod_map K L M u v (fun x ↦ (hu x).1) (fun x ↦ (hv x).1)) hc hd
  rw [MonoidHom.mem_ker.mp (uk hm), MonoidHom.mem_ker.mp (vk hl),
    one_mul, inv_one, mul_one] at hz
  exact (QuotientGroup.eq_one_iff _).mp hz

end Four.ThreeGroup
