import Four.RadicalKernel

/-! The squared Hilbert–Schmidt norm of the mean kernel is bounded by the
density of the radical. -/

noncomputable section
namespace Four.Radical
open scoped BigOperators ComplexConjugate Classical
open Finset

variable {A : Type} [AddCommGroup A] [Fintype A]
variable (H : AddSubgroup (A × AddChar A ℂ)) (f g : A → ℂ)

def T (x y : A) := 𝔼 z : H, W H f g z x y

private lemma mul_le {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ha).trans hb

private lemma W_le (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1)
    (z : A × AddChar A ℂ) (x y : A) : ‖W H f g z x y‖ ≤ 1 := by
  have hv (w : A × AddChar A ℂ) (u : A) : ‖V w f u‖ ≤ 1 := by
    simpa [V, norm_mul, w.2.norm_apply] using hf (u + w.1)
  unfold W
  apply mul_le
  · rw [Complex.norm_conj]
    exact CS.normOne _ fun u => mul_le (hv z u) (by rw [Complex.norm_conj]; exact hg u)
  · apply mul_le
    · exact CS.normOne _ fun w => mul_le (hv w x) (by rw [Complex.norm_conj]; exact hv w _)
    · rw [Complex.norm_conj, z.2.norm_apply]

private lemma pair_le (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1)
    (z t : H) :
    (pair H f g z t).re ≤ if z.val - t.val ∈ radical H then (1 : ℝ) else 0 := by
  split_ifs with h
  · refine (Complex.re_le_norm _).trans ?_
    unfold pair
    exact CS.normOne _ fun x => CS.normOne _ fun y =>
      mul_le (W_le H f g hf hg z x y) (by rw [Complex.norm_conj]; exact W_le H f g hf hg t x y)
  · rw [pair_zero H f g z t h, Complex.zero_re]

private lemma density (t : H) :
    (𝔼 z : H, if z.val - t.val ∈ radical H then (1 : ℝ) else 0) =
      (Nat.card (radical H) : ℝ) / Nat.card H := by
  have h : (𝔼 z : H, if z.val - t.val ∈ radical H then (1 : ℝ) else 0) =
      (𝔼 z : H, if z.val ∈ radical H then (1 : ℝ) else 0) := by
    symm
    apply Fintype.expect_equiv (Equiv.addRight t)
    intro z
    simp
  rw [h, Fintype.expect_eq_sum_div_card, sum_boole, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  have hc : Nat.card {z : H // z.val ∈ radical H} = Nat.card (radical H) :=
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe (radical_le H)).toEquiv
  rw [hc]

lemma move_front {ι κ μ M : Type} [Fintype ι] [Fintype κ] [Fintype μ]
    [AddCommMonoid M] [Module ℚ≥0 M] (F : ι → κ → μ → M) :
    (𝔼 x, 𝔼 y, 𝔼 z, F x y z) = 𝔼 z, 𝔼 x, 𝔼 y, F x y z := by
  symm
  rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

private lemma T_sq (x y : A) :
    ‖T H f g x y‖ ^ 2 = 𝔼 z : H, 𝔼 t : H, (W H f g z x y * conj (W H f g t x y)).re := by
  rw [show ‖T H f g x y‖ ^ 2 = (T H f g x y * conj (T H f g x y)).re by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.sq_norm]]
  unfold T
  simp only [CS.conjMean, Fintype.expect_mul_expect, Complex.re_expect]

theorem hs_upper (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    (𝔼 x, 𝔼 y, ‖T H f g x y‖ ^ 2) ≤ (Nat.card (radical H) : ℝ) / Nat.card H := by
  have h : (𝔼 x, 𝔼 y, ‖T H f g x y‖ ^ 2) =
      𝔼 z : H, 𝔼 t : H, (pair H f g z t).re := by
    simp only [T_sq, pair, Complex.re_expect]
    rw [move_front]
    exact expect_congr rfl fun _ _ => move_front _
  rw [h, expect_comm]
  refine expect_le univ_nonempty fun t _ => ?_
  rw [← density H t]
  exact expect_le_expect fun z _ => pair_le H f g hf hg z t

end Four.Radical
