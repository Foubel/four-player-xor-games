import Four.CSDef
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite mean identities for complex functions and a single Cauchy–Schwarz step. -/
noncomputable section
namespace Four.CS
open scoped BigOperators ComplexConjugate

variable {V A : Type} [Fintype V] [Fintype A]

lemma reMean (f : V → ℂ) : (𝔼 x, f x).re = 𝔼 x, (f x).re := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum]

lemma conjMean (f : V → ℂ) : conj (𝔼 x, f x) = 𝔼 x, conj (f x) := by
  simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_sum, map_natCast]

lemma normMean (f : V → ℂ) : ‖𝔼 x, f x‖ ≤ 𝔼 x, ‖f x‖ :=
  RCLike.norm_expect_le (K := ℂ)

lemma sqMean [Nonempty V] (f : V → ℝ) : (𝔼 x, f x) ^ 2 ≤ 𝔼 x, (f x) ^ 2 := by
  let m := 𝔼 x, f x
  have h : (𝔼 x, (2 * m * f x - m ^ 2)) ≤ 𝔼 x, f x ^ 2 := by
    exact Finset.expect_le_expect fun x _ ↦ by linarith only [sq_nonneg (m - f x)]
  rw [Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const] at h
  change 2 * m * m - m ^ 2 ≤ _ at h
  change m ^ 2 ≤ _
  linarith only [h]

lemma normMeanSq [Nonempty V] (f : V → ℂ) :
    ‖𝔼 x, f x‖ ^ 2 ≤ 𝔼 x, ‖f x‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (normMean f) 2).trans (sqMean _)

lemma normMeanFourth [Nonempty V] (f : V → ℂ) :
    ‖𝔼 x, f x‖ ^ 4 ≤ 𝔼 x, ‖f x‖ ^ 4 := by
  simp only [show 4 = 2 * 2 from rfl, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) (normMeanSq f) 2).trans (sqMean _)

lemma normWeighted [Nonempty V] (u f : V → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1) :
    ‖𝔼 x, u x * f x‖ ^ 2 ≤ 𝔼 x, ‖f x‖ ^ 2 := by
  apply (normMeanSq _).trans
  apply Finset.expect_le_expect
  intro x _
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hu _)

lemma normOne [Nonempty V] (f : V → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) : ‖𝔼 x, f x‖ ≤ 1 :=
  (normMean f).trans (Finset.expect_le Finset.univ_nonempty fun x _ ↦ hf x)

variable [AddCommGroup V] [AddCommGroup A]

lemma meanShift (f : V → ℂ) (t : V) : (𝔼 x, f (x+t)) = 𝔼 x, f x :=
  Fintype.expect_equiv (Equiv.addRight t) _ _ (fun _ ↦ rfl)

lemma meanSquare (d : A →+ V) (f : V → ℂ) :
    (𝔼 v, ‖𝔼 h, f (v + d h)‖ ^ 2) =
      (𝔼 h, 𝔼 v, dMul (d h) f v).re := by
  have aux (v : V) :
      ‖𝔼 h, f (v + d h)‖ ^ 2 = (𝔼 k, 𝔼 h, dMul (d h) f (v + d k)).re := by
    have H (z : ℂ) : ‖z‖ ^ 2 = (z * conj z).re := by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]
    rw [H, conjMean, Fintype.expect_mul_expect, Finset.expect_comm]
    congr 1
    refine Finset.expect_congr rfl fun k _ ↦ ?_
    symm
    apply Fintype.expect_equiv (Equiv.addRight k)
    intro h
    change dMul (d h) f (v + d k) = f (v + d (h + k)) * conj (f (v + d k))
    rw [dMul, map_add, add_comm (d h), add_assoc]
  simp_rw [aux]
  rw [← reMean, Finset.expect_comm]
  have hk (k : A) : (𝔼 v, 𝔼 h, dMul (d h) f (v + d k)) = 𝔼 h, 𝔼 v, dMul (d h) f v := by
    rw [Finset.expect_comm]
    exact Finset.expect_congr rfl fun h _ ↦ meanShift (dMul (d h) f) (d k)
  simp_rw [hk, Fintype.expect_const]

lemma eliminate (d : A →+ V) (u f : V → ℂ) (hu : ∀ v, ‖u v‖ ≤ 1)
    (hinv : ∀ v h, u (v + d h) = u v) :
    ‖𝔼 v, u v * f v‖ ^ 2 ≤ (𝔼 h, 𝔼 v, dMul (d h) f v).re := by
  have h : (𝔼 v, u v * (𝔼 a, f (v + d a))) = (𝔼 v, u v * f v) := by
    simp_rw [Finset.mul_expect]
    rw [Finset.expect_comm]
    have ha (a : A) : (𝔼 v, u v * f (v + d a)) = 𝔼 v, u v * f v := by
      simpa only [hinv] using meanShift (fun v ↦ u v * f v) (d a)
    simp_rw [ha, Fintype.expect_const]
  rw [← h, ← meanSquare]
  exact normWeighted _ _ hu

end Four.CS
