import Four.CertificateDef

/-! Nine rows of the defect give a functional that vanishes on all 136
symmetric correction columns and takes value 512 on the right hand side. -/

namespace Four.Certificate
open Matrix

def symmColumn (a b : I) : Mat :=
  (scale a b : R) • (single a b 1 + if a = b then 0 else single b a 1)

theorem column_count : (Finset.univ.filter (fun p : I × I => p.1 ≤ p.2)).card = 136 := by
  decide +kernel

/-- The weighted sum acts linearly on the 256 entries. -/
def functional : Mat →ₗ[R] R where
  toFun := dual
  map_add' C D := by simp only [dual, Matrix.add_apply]; ring
  map_smul' r C := by
    simp only [dual, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
    ring

def test : Mat →ₗ[R] R where
  toFun C := functional (F (T true) C)
  map_add' C D := by
    rw [← map_add, F, F, F, Matrix.add_mul, Matrix.mul_add, sub_add_sub_comm]
  map_smul' r C := by
    rw [RingHom.id_apply, ← map_smul, F, F, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

/-- The sparse computation used below agrees with genuine matrix multiplication. -/
theorem F_single (t : Mat) (a b : I) : F t (single a b 1) = entry t a b := by
  ext u v
  rw [F, Matrix.sub_apply, entry, Matrix.of_apply]
  apply congrArg₂ (fun x y : R => x - y)
  · by_cases h : u = a
    · subst u; rw [Matrix.single_mul_apply_same, one_mul, ite_eq_left rfl]
    · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ h, ite_eq_right h]
  · by_cases h : v = b
    · subst v; rw [Matrix.mul_single_apply_same, mul_one, Matrix.transpose_apply, ite_eq_left rfl]
    · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ h, ite_eq_right h]

theorem test_single (a b : I) : test (single a b 1) = coefficient a b := by
  change dual (F (T true) (single a b 1)) = _
  rw [F_single]
  rfl

/-- A direct kernel computation with the explicit nine weights and entries of T. -/
private theorem checked : ∀ a b : I, a ≤ b →
    (scale a b : R) * (coefficient a b + if a = b then 0 else coefficient b a) = 0 := by
  decide +kernel

theorem dual_columns (a b : I) (hab : a ≤ b) :
    dual (F (T true) (symmColumn a b)) = 0 := by
  change test (symmColumn a b) = 0
  rw [symmColumn, map_smul, map_add, test_single, smul_eq_mul]
  rw [apply_ite test, map_zero, test_single]
  exact checked a b hab

theorem dual_rhs : dual (-F (T true) C₀) = 512 := by decide +kernel

theorem zero_ne_half : (0 : R) ≠ 512 := by decide +kernel

end Four.Certificate
