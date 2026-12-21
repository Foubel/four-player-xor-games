import Four.EnergyBasic
import Four.CharAng
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.GroupTheory.Index

/-! Quadratic Gauss sums on a finite abelian group. -/

noncomputable section
namespace Four
open scoped BigOperators ComplexConjugate Classical
open Finset

variable {A : Type} [AddCommGroup A] [Fintype A] {P : A → Ang} {C : Bi A}

private lemma gauss_deriv (h : Polar P C) (y : A) :
    ‖𝔼 x, dMul y (fun z => e (P z)) x‖ = if y ∈ C.ker then (1 : ℝ) else 0 := by
  have hd (x : A) : dMul y (fun z => e (P z)) x =
      e (P y - P 0) * angChar (C y) x := by
    have hp : P (x + y) - P x = (P y - P 0) + C y x := by
      rw [← h y x, add_comm y x]
      abel
    rw [dMul, ← e_sub, hp, e_add, angChar_apply]
  have hc : angChar (C y) = 0 ↔ y ∈ C.ker :=
    (charAngEquiv.symm.map_eq_zero_iff).trans AddMonoidHom.mem_ker.symm
  simp_rw [hd]
  rw [← mul_expect, norm_mul, norm_e, one_mul, AddChar.expect_eq_ite]
  simp only [hc, apply_ite norm, norm_one, norm_zero]

/-- The polar image controls the squared norm of the normalized Gauss sum. -/
theorem gauss_bound (h : Polar P C) :
    ‖𝔼 x : A, e (P x)‖ ^ 2 * (Nat.card C.range : ℝ) ≤ 1 := by
  have hb := RCLike.norm_expect_le (K := ℂ) (s := univ)
    (f := fun y => 𝔼 x, dMul y (fun z => e (P z)) x)
  rw [← Energy.norm_expect_sq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)] at hb
  simp_rw [gauss_deriv h] at hb
  refine (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  have hk : Fintype.card C.ker * Nat.card C.range = Fintype.card A := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      AddSubgroup.card_ker_mul_card_range]
  rw [Fintype.expect_eq_sum_div_card, ← sum_filter,
    sum_subtype _ (p := fun y => y ∈ C.ker) (by simp) (fun _ => (1 : ℝ)),
    sum_const, card_univ, nsmul_eq_mul, mul_one, div_mul_eq_mul_div,
    ← Nat.cast_mul, hk, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Strict exponential form for the polar-image threshold used in the construction. -/
theorem gauss_exp {d : ℕ} (h : Polar P C) (hC : 2 ^ d < (Nat.card C.range) ^ 192) :
    ‖𝔼 x : A, e (P x)‖ < (2 : ℝ) ^ (-(d : ℝ) / 384) := by
  have hc : (2 : ℝ) ^ d < (Nat.card C.range : ℝ) ^ 192 := by exact_mod_cast hC
  have hb : (_ : ℝ) ^ 192 ≤ 1 := pow_le_one₀ (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (gauss_bound h)
  rw [mul_pow, ← pow_mul] at hb
  by_contra! hle
  have hr := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hle (2 * 192)
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    show (-(d : ℝ) / 384) * ((2 * 192 : ℕ) : ℝ) = -d by push_cast; ring,
    Real.rpow_neg (by norm_num), Real.rpow_natCast] at hr
  have hu := (mul_le_mul_of_nonneg_right hr (pow_nonneg (Nat.cast_nonneg _) _)).trans hb
  rw [inv_mul_le_iff₀ (by positivity), mul_one] at hu
  exact hc.not_ge hu

end Four

#print axioms Four.gauss_bound
#print axioms Four.gauss_exp
