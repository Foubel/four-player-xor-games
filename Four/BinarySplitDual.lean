import Four.CharAng
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Finite character duality for subgroups equipped with an alternating pairing. -/

noncomputable section
namespace Four.BinarySplit

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

lemma skew {ω : Bi X} (ha : IsAlt ω) (x y : X) : ω x y = -ω y x := by
  have h := ha (x+y)
  simp only [map_add, AddMonoidHom.add_apply, ha x, ha y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The pairing with the second variable restricted to a subgroup. -/
def right (ω : Bi X) (V : AddSubgroup X) : X →+ V →+ Ang :=
  AddMonoidHom.mk' (fun x => (ω x).comp V.subtype) (by intro x y; ext; simp)

def pair (ω : Bi X) (U V : AddSubgroup X) : U →+ V →+ Ang :=
  (right ω V).comp U.subtype

@[simp] lemma right_apply (ω : Bi X) (V : AddSubgroup X) (x : X) (y : V) :
    right ω V x y = ω x y := rfl

@[simp] lemma pair_apply (ω : Bi X) (U V : AddSubgroup X) (x : U) (y : V) :
    pair ω U V x y = ω x y := rfl

variable [Finite Y]

lemma dual_card (X : Type) [AddCommGroup X] [Finite X] :
    Nat.card (X →+ Ang) = Nat.card X := by
  let : Fintype X := Fintype.ofFinite X
  rw [← Nat.card_congr (charAngEquiv (A := X)).toEquiv, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, AddChar.card_eq]

/-- An injective pairing against a group of no greater size is perfect. -/
theorem perfect (f : X →+ Y →+ Ang) (h : ∀ x, (∀ y, f x y = 0) → x = 0)
    (hc : Nat.card Y ≤ Nat.card X) : Function.Bijective f := by
  let : Finite (Y →+ Ang) := Finite.of_equiv _ (charAngEquiv (A := Y)).toEquiv
  have hi : Function.Injective f := by
    intro x x' hxx
    apply sub_eq_zero.mp
    apply h
    intro y
    rw [map_sub, hxx, sub_self]
    rfl
  rw [Nat.bijective_iff_injective_and_card]
  exact ⟨hi, le_antisymm (Nat.card_le_card_of_injective f hi) ((dual_card Y).trans_le hc)⟩

variable [Finite X]

lemma eq_zero_of_all (x : X) (hx : ∀ f : X →+ Ang, f x = 0) : x = 0 := by
  apply AddChar.forall_apply_eq_zero.mp
  intro χ
  rw [← e_charAng, hx, e_zero]

/-- The character of a quotient separating a point from a subgroup is
represented by pairing against a vector of the ambient space. -/
theorem separate {ω : Bi X} (hn : ∀ x, (∀ y, ω x y = 0) → x = 0)
    (L : AddSubgroup X) {x : X} (hx : x ∉ L) :
    ∃ v, ω v x ≠ 0 ∧ ∀ y ∈ L, ω v y = 0 := by
  let q := QuotientAddGroup.mk' L
  have hq : q x ≠ 0 := fun h => hx ((QuotientAddGroup.eq_zero_iff x).mp h)
  obtain ⟨ψ,hψ⟩ := AddChar.exists_apply_ne_zero.mpr hq
  obtain ⟨v,hv⟩ := (perfect ω hn le_rfl).surjective ((charAng ψ).comp q)
  refine ⟨v, ?_, ?_⟩
  · intro h
    rw [hv, AddMonoidHom.comp_apply] at h
    exact hψ (by rw [← e_charAng, h, e_zero])
  · intro y hy
    have hz : q y = 0 := (QuotientAddGroup.eq_zero_iff y).mpr hy
    rw [hv, AddMonoidHom.comp_apply, hz, map_zero]

/-- Perfection in one direction gives perfection in the other. -/
theorem perfect_reverse {ω : Bi X} (ha : IsAlt ω) {U V : AddSubgroup X}
    (h : Function.Bijective (pair ω U V)) :
    Function.Bijective (pair ω V U) := by
  apply perfect
  · intro y hy
    apply eq_zero_of_all
    intro f
    obtain ⟨x,rfl⟩ := h.surjective f
    rw [pair_apply, skew ha, ← pair_apply ω V U, hy, neg_zero]
  · exact ((Nat.card_congr (Equiv.ofBijective _ h)).trans (dual_card V)).le

end Four.BinarySplit
