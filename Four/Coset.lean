import Four.RadicalDef
import Mathlib.GroupTheory.Index

/-! Transfer of graph correlations from a coset to a subgroup, and
control of the index of its first projection. -/

noncomputable section
namespace Four
open scoped BigOperators ComplexConjugate Classical
open Finset

namespace Coset
variable {A : Type} [AddCommGroup A] [Fintype A]

omit [Fintype A] in
private theorem index_identity (H : AddSubgroup (A × AddChar A ℂ)) :
    (H.map (AddMonoidHom.fst _ _)).index * Nat.card H =
      Nat.card ((AddMonoidHom.fst A (AddChar A ℂ)).comp H.subtype).ker * Nat.card A := by
  let p := AddMonoidHom.fst A (AddChar A ℂ)
  have he : (p.comp H.subtype).range = H.map p := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, y.property, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y,hy⟩, rfl⟩
  have hh := AddSubgroup.card_ker_mul_card_range (p.comp H.subtype)
  rw [he] at hh
  rw [← hh, ← (H.map p).card_mul_index]
  change (H.map p).index * (Nat.card (p.comp H.subtype).ker * Nat.card (H.map p)) =
    Nat.card (p.comp H.subtype).ker * (Nat.card (H.map p) * (H.map p).index)
  ring

private def moved (f : A → ℂ) (t : A × AddChar A ℂ) (x : A) :=
  t.2 (x - t.1) * f (x - t.1)

private theorem shifted (f : A → ℂ) (t z : A × AddChar A ℂ) :
    ‖𝔼 x, conj (z.2 x) * f (x + z.1) * conj (moved f t x)‖ ^ 2 =
      ‖𝔼 x, dMul (z + t).1 f x * conj ((z + t).2 x)‖ ^ 2 := by
  have h : (𝔼 x, conj (z.2 x) * f (x + z.1) * conj (moved f t x)) =
      conj (z.2 t.1) * (𝔼 x, dMul (z+t).1 f x * conj ((z+t).2 x)) := by
    rw [← Four.CS.meanShift (fun x => conj (z.2 x) * f (x + z.1) * conj (moved f t x)) t.1,
      mul_expect]
    refine expect_congr rfl fun x _ => ?_
    simp only [moved, add_sub_cancel_right, dMul, Prod.fst_add, Prod.snd_add,
      AddChar.add_apply, AddChar.map_add_eq_mul, map_mul]
    rw [add_assoc x t.1 z.1, add_comm t.1 z.1]
    ring
  rw [h, norm_mul, Complex.norm_conj, z.2.norm_apply, one_mul]

private theorem sum_bound {U : Finset (A × AddChar A ℂ)}
    {H : AddSubgroup (A × AddChar A ℂ)} {t : A × AddChar A ℂ}
    (hu : ∀ z ∈ U, z - t ∈ H) (f : A → ℂ) {θ : ℝ}
    (hc : ∀ z ∈ U, θ ≤ ‖𝔼 x, dMul z.1 f x * conj (z.2 x)‖ ^ 2) :
    (U.card : ℝ) * θ ≤ (Fintype.card H : ℝ) * radicalTheta H f (moved f t) := by
  let pick : U → H := fun z => ⟨z.val - t, hu z.val z.property⟩
  have inj : Function.Injective pick := by
    intro z w he
    exact Subtype.ext (sub_left_inj.mp (congrArg Subtype.val he))
  let weight (z : H) := ‖𝔼 x, conj (z.val.2 x) * f (x + z.val.1) *
    conj (moved f t x)‖ ^ 2
  have hlow (z : U) : θ ≤ weight (pick z) := by
    unfold weight
    rw [shifted, show (pick z).val + t = z.val from sub_add_cancel z.val t]
    exact hc z.val z.property
  change _ ≤ (Fintype.card H : ℝ) * 𝔼 z : H, weight z
  rw [Fintype.card_mul_expect]
  calc
    _ = ∑ _ : U, θ := by simp
    _ ≤ ∑ z : U, weight (pick z) := Finset.sum_le_sum fun z _ => hlow z
    _ = ∑ z ∈ Finset.univ.image pick, weight z := (Finset.sum_image inj.injOn).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun z _ _ => sq_nonneg _)

private theorem projection_bound {U : Finset (A × AddChar A ℂ)}
    {H : AddSubgroup (A × AddChar A ℂ)} {t : A × AddChar A ℂ}
    (hu : ∀ z ∈ U, z - t ∈ H)
    (hi : Set.InjOn Prod.fst (↑U : Set (A × AddChar A ℂ))) :
    U.card ≤ Nat.card (H.map (AddMonoidHom.fst _ _)) := by
  let project : U → H.map (AddMonoidHom.fst _ _) := fun z =>
    ⟨(z.val - t).1, z.val - t, hu z.val z.property, rfl⟩
  have inj : Function.Injective project := by
    intro z w he
    have hh : z.val.1 - t.1 = w.val.1 - t.1 := congrArg Subtype.val he
    exact Subtype.ext (hi z.property w.property (sub_left_inj.mp hh))
  exact (Fintype.card_coe U).symm.le.trans (by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective project inj)

end Coset
variable {A : Type} [AddCommGroup A] [Fintype A]

/-- Passing to a subgroup costs at most its relative index in the first projection. -/
theorem projection_index_le {R H : AddSubgroup (A × AddChar A ℂ)} (h : R ≤ H) :
    (R.map (AddMonoidHom.fst _ _)).index * Nat.card R ≤
      (H.map (AddMonoidHom.fst _ _)).index * Nat.card H := by
  rw [Coset.index_identity R, Coset.index_identity H]
  let p := AddMonoidHom.fst A (AddChar A ℂ)
  let embed : (p.comp R.subtype).ker → (p.comp H.subtype).ker :=
    fun z => ⟨⟨z.val.val, h z.val.property⟩, z.property⟩
  have inj : Function.Injective embed := by
    intro z w he
    exact Subtype.ext (Subtype.ext (congrArg (fun y => y.val.val) he))
  exact Nat.mul_le_mul_right _ (Nat.card_le_card_of_injective embed inj)

/-- A popular coset of a graph of large correlations gives both a large
second moment and a first projection of controlled index. -/
theorem coset_transfer {f : A → ℂ} {S : Finset (A × AddChar A ℂ)} {θ ρ : ℝ}
    {H : AddSubgroup (A × AddChar A ℂ)} {t : A × AddChar A ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) (hi : Set.InjOn Prod.fst (↑S : Set (A × AddChar A ℂ)))
    (hθ : 0 ≤ θ) (hc : ∀ z ∈ S, θ ≤ ‖𝔼 x, dMul z.1 f x * conj (z.2 x)‖ ^ 2)
    (hH : Nat.card H ≤ Fintype.card A) (hρ : 0 ≤ ρ)
    (hs : ρ * Fintype.card A ≤ ∑ z ∈ S, if z - t ∈ H then (1 : ℝ) else 0) :
    ∃ g : A → ℂ, (∀ x, ‖g x‖ ≤ 1) ∧ θ * ρ ≤ radicalTheta H f g ∧
      ρ * ((H.map (AddMonoidHom.fst _ _)).index : ℝ) ≤ 1 := by
  let U := S.filter fun z => z - t ∈ H
  have hu (z) (hz : z ∈ U) : z - t ∈ H := (Finset.mem_filter.mp hz).2
  have hsub : U ⊆ S := Finset.filter_subset _ _
  have hus : ρ * (Fintype.card A : ℝ) ≤ (U.card : ℝ) := by
    rw [← Finset.sum_filter] at hs
    simpa [U] using hs
  refine ⟨Coset.moved f t, ?_, ?_, ?_⟩
  · intro x
    rw [Coset.moved, norm_mul, t.2.norm_apply, one_mul]
    exact hf _
  · have hh : (Fintype.card H : ℝ) ≤ Fintype.card A := by
      rw [Nat.card_eq_fintype_card] at hH
      exact_mod_cast hH
    have hp : 0 < (Fintype.card H : ℝ) := by exact_mod_cast Fintype.card_pos
    apply (mul_le_mul_iff_right₀ hp).mp
    calc
      _ ≤ (Fintype.card A : ℝ) * (θ * ρ) :=
        mul_le_mul_of_nonneg_right hh (mul_nonneg hθ hρ)
      _ = (ρ * Fintype.card A) * θ := by ring
      _ ≤ (U.card : ℝ) * θ := mul_le_mul_of_nonneg_right hus hθ
      _ ≤ _ := Coset.sum_bound hu f (fun z hz => hc z (hsub hz))
  · let P := H.map (AddMonoidHom.fst _ _)
    have hproj : U.card ≤ Nat.card P :=
      Coset.projection_bound hu (hi.mono (by intro z hz; exact hsub hz))
    have hreal : (U.card : ℝ) ≤ Nat.card P := by exact_mod_cast hproj
    have hp : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
    apply (mul_le_mul_iff_right₀ hp).mp
    calc
      _ = (ρ * Fintype.card A) * (P.index : ℝ) := by unfold P; ring
      _ ≤ (Nat.card P : ℝ) * P.index :=
        mul_le_mul_of_nonneg_right (hus.trans hreal) (Nat.cast_nonneg _)
      _ = (Fintype.card A : ℝ) * 1 := by
        rw [mul_one, ← Nat.cast_mul, P.card_mul_index, Nat.card_eq_fintype_card]

end Four
