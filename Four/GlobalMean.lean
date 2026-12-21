import Four.EnergyFourier
import Four.CharAng

/-! A local mean on a subgroup is detected globally by a quotient character. -/

noncomputable section
namespace Four.Global
open scoped BigOperators ComplexConjugate Classical
open Finset

variable {A : Type} [AddCommGroup A] [Fintype A]

lemma quotient_average (K : AddSubgroup A) (F : A → ℂ) :
    (𝔼 k : K, F k) =
      (K.index : ℂ) * (𝔼 χ : AddChar (A ⧸ K) ℂ, 𝔼 x : A, F x * χ (QuotientAddGroup.mk' K x)) := by
  have he (x : A) : F x * (𝔼 χ : AddChar (A ⧸ K) ℂ, χ (QuotientAddGroup.mk' K x)) =
      if x ∈ K then F x else 0 := by
    rw [AddChar.expect_apply_eq_ite]
    have hq : QuotientAddGroup.mk' K x = 0 ↔ x ∈ K := QuotientAddGroup.eq_zero_iff x
    simp only [hq, mul_ite, mul_one, mul_zero]
  have hk : Fintype.card K * K.index = Fintype.card A := by
    simpa only [Nat.card_eq_fintype_card] using K.card_mul_index
  rw [expect_comm]
  simp_rw [← mul_expect, he]
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card K : ℂ) ≠ 0)
  rw [← mul_assoc, ← Nat.cast_mul, hk, Fintype.card_mul_expect, Fintype.card_mul_expect,
    ← sum_filter]
  exact (sum_subtype _ (p := fun x => x ∈ K) (by simp) F).symm

lemma subgroup_mean_le (K : AddSubgroup A) (F : A → ℂ) :
    ∃ l : A →+ Ang, ‖𝔼 k : K, F k‖ ≤ (K.index : ℝ) * ‖𝔼 x : A, F x * e (l x)‖ := by
  let q := QuotientAddGroup.mk' K
  let M := fun χ : AddChar (A ⧸ K) ℂ => 𝔼 x : A, F x * χ (q x)
  obtain ⟨χ, _, hχ⟩ := exists_le_of_le_expect univ_nonempty
    (RCLike.norm_expect_le (K := ℂ) (f := M))
  refine ⟨(charAng χ).comp q, ?_⟩
  rw [quotient_average, norm_mul, Complex.norm_natCast]
  simp only [AddMonoidHom.comp_apply, e_charAng]
  exact mul_le_mul_of_nonneg_left hχ (by positivity)

end Four.Global
