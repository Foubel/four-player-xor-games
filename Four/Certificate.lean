import Four.CertificateSpan
import Four.CertificateEndo

/-! Exact obstruction and identity-block control for the d = 2 instance.
All congruences take place in ZMod 1024. The endomorphism commutation
equations carry the additional row weights appropriate to the cyclic orders. -/

namespace Four.Certificate
open Matrix

/-- All 136 unknowns disappear from the weighted combination of the equations. -/
theorem dual_correction (x : I → I → R) :
    dual (F (T true) (correction x)) = 0 := by
  change test (correction x) = 0
  unfold correction
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro a _
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro b _
  by_cases hab : a ≤ b
  · have hc : test (symmColumn a b) = 0 := dual_columns a b hab
    rw [ite_eq_left hab, map_smul, hc, smul_zero]
  · rw [ite_eq_right hab, map_zero]

/-- Every solution of the defect equation gives the false equality 0 = 512. -/
theorem contradiction (x : I → I → R) (hx : F (T true) (C₀ + correction x) = 0) :
    (0 : R) = 512 := by
  have hadd : F (T true) (C₀ + correction x) = F (T true) C₀ + F (T true) (correction x) := by
    rw [F, F, F, Matrix.add_mul, Matrix.mul_add, sub_add_sub_comm]
  rw [hadd] at hx
  calc
    (0 : R) = dual (F (T true) (correction x)) := (dual_correction x).symm
    _ = dual (-F (T true) C₀) := by rw [eq_neg_of_add_eq_zero_right hx]
    _ = 512 := dual_rhs

/-- No form with entries respecting both orders has the prescribed skew part
and makes T self-adjoint. -/
theorem no_solution : ¬ ∃ C : Mat, Compatible C ∧ C - Cᵀ = Ω ∧ C * T true = (T true)ᵀ * C := by
  rintro ⟨C, hc, hs, hF⟩
  obtain ⟨x, rfl⟩ := form_span C hc hs
  exact zero_ne_half (contradiction x (sub_eq_zero.mpr hF))

/-- The obstruction also excludes endomorphisms commuting modulo each row order. -/
theorem no_endomorphism :
    ¬ ∃ D : Mat, Preserves D ∧ Dᵀ * Ω + Ω * D = Ω ∧ Commutes D (T true) := by
  rintro ⟨D, hd, hs, hc⟩
  exact no_solution ⟨Dᵀ * Ω, endo_compatible D hd, endo_skew D hs, endo_commutes D true hc⟩

/-- The all-identity comparison has the triangular solution and a commuting projection. -/
theorem control :
    Compatible C₀ ∧ C₀ - C₀ᵀ = Ω ∧ C₀ * T false = (T false)ᵀ * C₀ ∧
    Preserves D₀ ∧ D₀ᵀ * Ω = C₀ ∧ D₀ᵀ * Ω + Ω * D₀ = Ω ∧ D₀ * T false = T false * D₀ :=
  ⟨C₀_compatible, C₀_skew, sub_eq_zero.mp control_defect,
    D₀_preserves, D₀_form, D₀_split, D₀_commutes⟩

theorem control_endomorphism :
    Preserves D₀ ∧ D₀ᵀ * Ω + Ω * D₀ = Ω ∧ Commutes D₀ (T false) := by
  refine ⟨D₀_preserves, D₀_split, ?_⟩
  intro a b
  rw [D₀_commutes, sub_self, Matrix.zero_apply, mul_zero]

end Four.Certificate
