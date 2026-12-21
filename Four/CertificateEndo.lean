import Four.CertificateControl

/-! Reduction from cyclic endomorphism coordinates to the form equations.
Commutation is required only modulo the order of the target row. -/

namespace Four.Certificate
open Matrix

def Commutes (D t : Mat) : Prop :=
  ∀ a b, (weight a : R) * (D * t - t * D) a b = 0

/-- The extra weight translates a row congruence exactly into ZMod 1024. -/
theorem row_zero (a : I) (n : ℕ) :
    (weight a : R) * (n : R) = 0 ↔ ord a ∣ n := by
  have hw : 0 < weight a := Nat.pow_pos (by decide)
  have he : weight a * ord a = 1024 := (Nat.mul_comm _ _).trans (ord_weight a).2
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← he]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left hw, Nat.mul_dvd_mul_left _⟩

theorem preserves_iff (t : Mat) :
    Preserves t ↔ ∀ a b, ord a ∣ (t a b).val * ord b := by
  unfold Preserves
  simp only [← row_zero, Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc]

theorem commutes_iff (D t : Mat) :
    Commutes D t ↔ ∀ a b, ord a ∣ ((D * t - t * D) a b).val := by
  unfold Commutes
  simp only [← row_zero, ZMod.natCast_zmod_val]

theorem Ω_skew : Ωᵀ = -Ω := by
  rw [← C₀_skew, transpose_sub, transpose_transpose, neg_sub]

theorem Ω_adjoint (special : Bool) : Ω * T special = (T special)ᵀ * Ω := by
  cases special <;> decide +kernel

theorem Ω_compatible : Compatible Ω := by unfold Compatible; decide +kernel

private theorem kill (a b : I) (z : R) (h : (weight a : R) * z = 0) : z * Ω a b = 0 := by
  rw [Ω, Matrix.of_apply]
  split
  · split
    · rw [mul_comm, h]
    · rw [mul_neg, mul_comm, h, neg_zero]
  · exact mul_zero _

theorem endo_compatible (D : Mat) (hd : Preserves D) : Compatible (Dᵀ * Ω) := by
  intro a b
  rw [Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply Finset.sum_eq_zero
    intro k _
    rw [transpose_apply, ← mul_assoc]
    apply kill
    rw [mul_comm (ord a : R), ← mul_assoc]
    exact hd k a
  · apply Finset.sum_eq_zero
    intro k _
    rw [mul_left_comm, (Ω_compatible k b).2, mul_zero]

theorem endo_skew (D : Mat) (hs : Dᵀ * Ω + Ω * D = Ω) : Dᵀ * Ω - (Dᵀ * Ω)ᵀ = Ω := by
  rw [transpose_mul, transpose_transpose, Ω_skew, neg_mul, sub_neg_eq_add, hs]

theorem endo_commutes (D : Mat) (special : Bool) (hc : Commutes D (T special)) :
    Dᵀ * Ω * T special = (T special)ᵀ * (Dᵀ * Ω) := by
  have he : (D * T special - T special * D)ᵀ * Ω = 0 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    apply Finset.sum_eq_zero
    intro k _
    rw [transpose_apply]
    exact kill k b _ (hc k a)
  rw [transpose_sub, transpose_mul, transpose_mul, Matrix.sub_mul, sub_eq_zero] at he
  rw [Matrix.mul_assoc, Ω_adjoint, ← Matrix.mul_assoc, ← he, Matrix.mul_assoc]

end Four.Certificate
