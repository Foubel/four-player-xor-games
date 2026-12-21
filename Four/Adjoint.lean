import Four.MatrixAvoid

/-! The transpose-adjoint form of Lemma 4 of the initial manuscript.
K may in particular be a four-element field. L is the inverse of J.
The transpose is linear over K, with no field conjugation. -/
noncomputable section
namespace Four.MatrixAvoid
open Matrix
variable {K : Type} [Field K] [CharP K 2] {d : ℕ}

omit [CharP K 2] in
private theorem subadd (X Y : Mat K d) : (X + Y).rank ≤ X.rank + Y.rank := by
  change Module.finrank K (LinearMap.range (Matrix.toLin' (X + Y))) ≤
    Module.finrank K (LinearMap.range (Matrix.toLin' X)) +
    Module.finrank K (LinearMap.range (Matrix.toLin' Y))
  rw [map_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem adjoint_admissible (J L Y : Mat K d) (hj : L * J = 1)
    (hy : Y + L * Yᵀ * J = 1) : admissible Y := by
  intro a
  let X := Y - a • (1 : Mat K d)
  have hz : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
  have ha : a • (1 : Mat K d) + a • (1 : Mat K d) = 0 := by
    rw [← add_smul, ← two_mul, hz, zero_mul, zero_smul]
  have hx : X + L * Xᵀ * J = 1 := by
    unfold X
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, mul_sub,
      mul_smul_comm, mul_one, sub_mul, smul_mul_assoc, hj,
      sub_add_sub_comm, ha, sub_zero, hy]
  calc
    d = (1 : Mat K d).rank := by rw [Matrix.rank_one, Fintype.card_fin]
    _ = (X + L * Xᵀ * J).rank := congrArg Matrix.rank hx.symm
    _ ≤ X.rank + (L * Xᵀ * J).rank := subadd _ _
    _ ≤ X.rank + Xᵀ.rank := Nat.add_le_add_left
      ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)) _
    _ = 2 * X.rank := by rw [Matrix.rank_transpose, two_mul]

/-- One triple works simultaneously against every admissible transpose-adjoint test. -/
theorem exists_triple_adjoint (K : Type) [Field K] [Fintype K] [CharP K 2]
    (d : ℕ) (hd : 0 < d) :
    ∃ A B C : Mat K d, ∀ J L Y : Mat K d, L * J = 1 → Y + L * Yᵀ * J = 1 →
      d < 16 * max (Y * A - A * Y).rank
        (max (Y * B - B * Y).rank (Y * C - C * Y).rank) := by
  obtain ⟨A,B,C,h⟩ := exists_avoiding_field K d hd
  exact ⟨A,B,C,fun J L Y hj hy => h Y (adjoint_admissible J L Y hj hy)⟩

end Four.MatrixAvoid
