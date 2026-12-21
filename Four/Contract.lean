import Four.ContractLayer
import Four.ContractRank

/-! Binary residues of a biadditive form with small intertwining defect. -/

noncomputable section
namespace Four
open scoped Matrix

variable {A : Type} [AddCommGroup A] {d : ℕ}
    {T : A →+ A} {M : Fin 4 → Fin 4 → IntMat d} {g h : Fin 4 → Fin d → A}

namespace Contraction

private theorem right_ord (H : LayerEq T M g h) (B : Bi (A × A))
    (i j : Fin 4) (a b : Fin d) :
    (2 ^ ordExp j : ℕ) • B (point g h i a) (point g h j b) = 0 := by
  rw [← map_nsmul, point_ord H, map_zero]

private theorem left_ord (H : LayerEq T M g h) (B : Bi (A × A))
    (i j : Fin 4) (a b : Fin d) :
    (2 ^ ordExp i : ℕ) • B (point g h i a) (point g h j b) = 0 :=
  right_ord H B.flip j i b a

private theorem residue_exists (H : LayerEq T M g h) (B : Bi A) :
    ∃ C : Fin 4 → Mat₂ d, Residue B g h C := by
  have hex : ∀ i a b, ∃ t, tauB t = (2 ^ (ordExp i - 1) : ℕ) •
      paired B (point g h i a) (point g h i b) := by
    intro i a b
    have ht : (2 : ℕ) • ((2 ^ (ordExp i - 1) : ℕ) •
        paired B (point g h i a) (point g h i b)) = 0 := by
      have he : ordExp i - 1 + 1 = ordExp i := by unfold ordExp; omega
      rw [smul_smul, mul_comm, ← pow_succ, he]
      exact right_ord H (paired B) i i a b
    obtain ⟨m, _, hm⟩ := (AddCircle.nsmul_eq_zero_iff (by decide)).mp ht
    refine ⟨(m : ZMod 2), ?_⟩
    rw [tauB, ZMod.toAddCircle_natCast]
    simpa only [mul_one] using hm
  choose c hc using hex
  exact ⟨fun i => Matrix.of (c i), hc⟩

theorem block (H : LayerEq T M g h) (B : Bi A)
    {C : Fin 4 → Mat₂ d} (hC : Residue B g h C) (i j : Fin 4) (a b : Fin d) :
    tauB ((C i * red (M i j) - (red (M j i))ᵀ * C j) a b) =
      (2 ^ (i.val + j.val) : ℕ) • contract (defect B T) (g i a) (h i a) (g j b) (h j b) := by
  have h₁ := collect i j (fun k c => M k j c b)
    (fun k c => paired B (point g h i a) (point g h k c))
    (fun k c => left_ord H (paired B) i k a c)
    (fun k c => right_ord H (paired B) i k a c)
  have h₂ := collect j i (fun k c => M k i c a)
    (fun k c => paired B (point g h k c) (point g h j b))
    (fun k c => right_ord H (paired B) k j c b)
    (fun k c => left_ord H (paired B) k j c b)
  rw [Nat.add_comm j.val i.val] at h₂
  rw [expand H B, nsmul_sub, h₁, h₂]
  simp only [tauB, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, red,
    Matrix.map_apply, Int.coe_castRingHom, map_sub, map_sum]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)
  · intro c _
    rw [mul_comm, ← zsmul_eq_mul, map_zsmul]
    exact congrArg (fun t : Ang => M i j c b • t) (hC i a c)
  · intro c _
    rw [← zsmul_eq_mul, map_zsmul]
    exact congrArg (fun t : Ang => M j i c a • t) (hC j c b)

end Contraction

/-- Two distinct first arguments of the defect suffice to encode every row. -/
theorem contract_bound_two [Finite A] (H : LayerEq T M g h) (B : Bi A)
    {n : ℕ} (hB : LowDefect T B n) :
    ∃ C : Fin 4 → Mat₂ d, Residue B g h C ∧
      ∀ i j, i ≠ j → (C i * red (M i j) - (red (M j i))ᵀ * C j).rank ≤ 2 * n := by
  obtain ⟨C, hC⟩ := Contraction.residue_exists H B
  refine ⟨C, hC, fun i j _ => ?_⟩
  exact Contraction.rank_bound (defect B T) (2 ^ (i.val + j.val)) (g i) (h i) (g j) (h j)
    _ (Contraction.block H B hC i j) hB

theorem contract_bound [Finite A] (H : LayerEq T M g h) (B : Bi A)
    {n : ℕ} (hB : LowDefect T B n) :
    ∃ C : Fin 4 → Mat₂ d, Residue B g h C ∧
      ∀ i j, i ≠ j → (C i * red (M i j) - (red (M j i))ᵀ * C j).rank ≤ 3 * n := by
  obtain ⟨C, hC, h⟩ := contract_bound_two H B hB
  exact ⟨C, hC, fun i j hij => (h i j hij).trans (by omega)⟩

end Four
