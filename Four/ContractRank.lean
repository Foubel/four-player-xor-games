import Four.LayerDef
import Mathlib.Algebra.Field.ZMod

/-! A contraction involves only two distinct first arguments of the defect.
The binary row space therefore injects into a product of two copies of its range. -/

noncomputable section
namespace Four
namespace Contraction

variable {A : Type} [AddCommGroup A] {d : ℕ}

private def readout (E : Bi A) (q : ℕ) (x y : Fin d → A) :
    (E.range × E.range) →+ (Fin d → Ang) :=
  AddMonoidHom.mk' (fun p b => q •
    ((p.1 : A →+ Ang) (y b) + (p.2 : A →+ Ang) (x b) + (p.2 : A →+ Ang) (y b))) (by
    intro p r
    funext b
    simp only [Prod.fst_add, Prod.snd_add, AddSubgroup.coe_add, AddMonoidHom.add_apply,
      nsmul_add, Pi.add_apply]
    abel)

private theorem row_representation (E : Bi A) (q : ℕ) (u v x y : Fin d → A)
    (K : Mat₂ d) (hK : ∀ a b, tauB (K a b) = q • contract E (u a) (v a) (x b) (y b)) :
    ∀ w ∈ Submodule.span (ZMod 2) (Set.range K.row),
      ∃ p, ∀ b, tauB (w b) = readout E q x y p b := by
  intro w hw
  refine Submodule.span_induction
    (p := fun z _ => ∃ p, ∀ b, tauB (z b) = readout E q x y p b) ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨a, rfl⟩
    exact ⟨(E.rangeRestrict (u a), E.rangeRestrict (v a)), hK a⟩
  · exact ⟨0, by simp [tauB]⟩
  · rintro w₁ w₂ _ _ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
    refine ⟨p₁ + p₂, fun b => ?_⟩
    rw [Pi.add_apply, map_add, Pi.add_apply, ← hp₁, ← hp₂]
    exact map_add ZMod.toAddCircle _ _
  · intro c z _ hz
    have hc : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases hc c with rfl | rfl
    · exact ⟨0, by simp [tauB]⟩
    · simpa only [one_smul] using hz

theorem rank_bound [Finite A] (E : Bi A) (q : ℕ) (u v x y : Fin d → A)
    (K : Mat₂ d) (hK : ∀ a b, tauB (K a b) = q • contract E (u a) (v a) (x b) (y b))
    {n : ℕ} (hE : Nat.card E.range ≤ 2 ^ n) : K.rank ≤ 2 * n := by
  classical
  let S := Submodule.span (ZMod 2) (Set.range K.row)
  have hrepr : ∀ w : S, ∃ p, ∀ b, tauB (w.val b) = readout E q x y p b :=
    fun w => row_representation E q u v x y K hK w.val w.property
  choose f hf using hrepr
  have hinj : Function.Injective f := by
    intro w z h
    apply Subtype.ext
    funext b
    apply ZMod.toAddCircle_injective 2
    exact (hf w b).trans (h ▸ (hf z b).symm)
  let : Finite E.range := Finite.of_surjective E.rangeRestrict E.rangeRestrict_surjective
  have hcard : Nat.card S = 2 ^ K.rank := by
    rw [Nat.card_congr (Module.finBasis (ZMod 2) S).equivFun.toEquiv, Nat.card_fun,
      Nat.card_fin, Nat.card_eq_fintype_card (α := ZMod 2), ZMod.card,
      Matrix.rank_eq_finrank_span_row]
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  calc
    2 ^ K.rank = Nat.card S := hcard.symm
    _ ≤ Nat.card (E.range × E.range) := Nat.card_le_card_of_injective f hinj
    _ = Nat.card E.range * Nat.card E.range := Nat.card_prod _ _
    _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hE hE
    _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]

end Contraction
end Four
