import Four.SharpRadicalChar
import Four.EnergyBasic

/-! A weighted orthogonality estimate. The second moment of the coefficients
is retained, so the estimate can be used without a spectral decomposition. -/

noncomputable section
namespace Four.SharpRadical
open Finset
open scoped BigOperators ComplexConjugate Classical

theorem mean_cs {X : Type} [Fintype X] (a b : X → ℂ) :
    ‖𝔼 x, a x * b x‖ ^ 2 ≤ (𝔼 x, ‖a x‖ ^ 2) * (𝔼 x, ‖b x‖ ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (CS.normMean _) 2).trans ?_
  simp only [norm_mul]
  exact expect_mul_sq_le_sq_mul_sq univ _ _

private theorem autocorrelation {X : Type} [Fintype X] [AddCommGroup X]
    (c : X → ℂ) (v : X) :
    (𝔼 t, dMul v c t).re ≤ 𝔼 t, ‖c t‖ ^ 2 := by
  have hh : (𝔼 t, ‖c (t + v)‖ ^ 2) = 𝔼 t, ‖c t‖ ^ 2 :=
    Fintype.expect_equiv (Equiv.addRight v) _ _ (fun t => rfl)
  have hc := mean_cs (fun t => c (t + v)) (fun t => conj (c t))
  simp only [Complex.norm_conj, hh, ← sq] at hc
  exact (Complex.re_le_norm _).trans ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hc)

variable {A : Type} [AddCommGroup A] [Fintype A]
  (H : AddSubgroup (A × AddChar A ℂ))

def transform (c : H → ℂ) (r : H) := 𝔼 z, c z * commChar H z r

private theorem norm_transform (c : H → ℂ) (r : H) :
    (↑(‖transform H c r‖ ^ 2) : ℂ) =
      𝔼 v, (𝔼 t, dMul v c t) * commChar H v r := by
  rw [transform, Energy.norm_expect_sq]
  refine expect_congr rfl fun v _ => ?_
  rw [expect_mul]
  refine expect_congr rfl fun t _ => ?_
  simp only [dMul, map_mul]
  rw [mul_mul_mul_comm, commChar_diff]

/-- At each difference v, averaging over r leaves exactly the radical indicator. -/
theorem transform_sq (c : H → ℂ) :
    (𝔼 r, ‖transform H c r‖ ^ 2) =
      𝔼 v : H, if v.val ∈ radical H then (𝔼 t, dMul v c t).re else 0 := by
  have he : (↑(𝔼 r, ‖transform H c r‖ ^ 2) : ℂ) =
      𝔼 v : H, (𝔼 t, dMul v c t) * (if v.val ∈ radical H then 1 else 0) := by
    simp_rw [Complex.ofReal_expect, norm_transform]
    rw [expect_comm]
    exact expect_congr rfl fun v _ => by rw [← mul_expect, commChar_mean]
  rw [← Complex.ofReal_re (𝔼 r, ‖transform H c r‖ ^ 2), he, Complex.re_expect]
  exact expect_congr rfl fun v _ => by split <;> simp

theorem transform_bound (c : H → ℂ) :
    (𝔼 r, ‖transform H c r‖ ^ 2) ≤
      ((Nat.card (radical H) : ℝ) / Nat.card H) * (𝔼 z, ‖c z‖ ^ 2) := by
  rw [transform_sq, ← density, expect_mul]
  refine expect_le_expect fun v _ => ?_
  split
  · rw [one_mul]; exact autocorrelation c v
  · rw [zero_mul]

end Four.SharpRadical
