import Four.MatrixAvoid
import Four.ChoiceDef

/-! Integral symplectic matrix and a hard system of six edge matrices. -/

noncomputable section
namespace Four
open Matrix
namespace MatrixAvoid
variable {d : ℕ}

private theorem symplectic_exists (d : ℕ) (he : Even d) :
    ∃ J : IntMat d, Jᵀ = -J ∧ J * J = -1 := by
  obtain ⟨k, rfl⟩ := he
  let T := Matrix.fromBlocks (0 : IntMat k) (1 : IntMat k) (-1 : IntMat k) (0 : IntMat k)
  have ht : Tᵀ = -T := by
    simp [T, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg]
  have hs : T * T = -1 := by
    unfold T
    rw [Matrix.fromBlocks_multiply,
      ← Matrix.fromBlocks_one (l := Fin k) (m := Fin k) (α := ℤ),
      Matrix.fromBlocks_neg]
    simp
  let e : Fin (k+k) ≃ Fin k ⊕ Fin k := finSumFinEquiv.symm
  refine ⟨T.submatrix e e, ?_, ?_⟩
  · rw [Matrix.transpose_submatrix, ht]
    rfl
  · rw [Matrix.submatrix_mul_equiv, hs]
    change -((1 : Matrix (Fin k ⊕ Fin k) (Fin k ⊕ Fin k) ℤ).submatrix e e) = -1
    rw [Matrix.submatrix_one_equiv]

private def dual (J X : IntMat d) : IntMat d := -(J * Xᵀ * J)

private theorem dual_adj (J X : IntMat d) (ht : Jᵀ = -J) (hs : J * J = -1) :
    (dual J X)ᵀ * J = J * X := by
  simp [dual, ht, mul_assoc, hs]

private theorem adj_dual (J X : IntMat d) (hs : J * J = -1) :
    Xᵀ * J = J * dual J X := by
  simp [dual, ← mul_assoc, hs]

private def lift₂ (A : Mat₂ d) : IntMat d :=
  Matrix.of fun i j => ((A i j).val : ℤ)

private theorem red_lift₂ (A : Mat₂ d) : red (lift₂ A) = A := by
  ext i j
  change (((A i j).val : ℤ) : ZMod 2) = A i j
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

private theorem red_mul (X Y : IntMat d) : red (X * Y) = red X * red Y :=
  Matrix.map_mul

private theorem red_one : red (1 : IntMat d) = 1 := by
  ext i j
  simp [red, Matrix.one_apply]

private theorem red_neg (X : IntMat d) : red (-X) = -red X := by
  ext i j
  simp [red]

private theorem red_transpose (X : IntMat d) : red Xᵀ = (red X)ᵀ := rfl

private def upper (A B C : Mat₂ d) (i j : Fin 4) : IntMat d :=
  if i = 0 then 1 else if i = 1 then
    if j = 2 then lift₂ A else lift₂ B
  else lift₂ C

private def edge (J : IntMat d) (A B C : Mat₂ d) (i j : Fin 4) : IntMat d :=
  if i < j then upper A B C i j else if j < i then dual J (upper A B C j i) else 0

private theorem edge_coeff (J : IntMat d) (A B C : Mat₂ d)
    (ht : Jᵀ = -J) (hs : J * J = -1) :
    Coeff J (edge J A B C) := by
  refine ⟨ht, hs, fun i => by simp [edge], ?_⟩
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [edge, ite_eq_left hij, ite_eq_right (not_lt.mpr hij.le)]
    exact dual_adj J _ ht hs
  · simp [edge]
  · simp only [edge, ite_eq_left hji, ite_eq_right (not_lt.mpr hji.le)]
    exact adj_dual J _ hs

private theorem edge_zero (J : IntMat d) (A B C : Mat₂ d) (hs : J * J = -1)
    (i : Fin 4) (hi : i ≠ 0) : edge J A B C 0 i = 1 ∧ edge J A B C i 0 = 1 := by
  have hp : (0 : Fin 4) < i := Fin.pos_iff_ne_zero.mpr hi
  simp [edge, hp, not_lt.mpr hp.le, upper, dual, hs]

private theorem rank_sum (X Y : Mat₂ d) : (X + Y).rank ≤ X.rank + Y.rank := by
  change Module.finrank (ZMod 2) (LinearMap.range (Matrix.toLin' (X + Y))) ≤
    Module.finrank (ZMod 2) (LinearMap.range (Matrix.toLin' X)) +
    Module.finrank (ZMod 2) (LinearMap.range (Matrix.toLin' Y))
  rw [map_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private theorem rank_diff (X Y : Mat₂ d) : (X - Y).rank ≤ X.rank + Y.rank := by
  rw [ZModModule.sub_eq_add]
  exact rank_sum X Y

/-- Left multiplication by the reduced symplectic matrix identifies each
scalar shift with a form whose antisymmetrization has full rank. -/
private theorem admissible_of_skew (S C : Mat₂ d) (ht : Sᵀ = S) (hs : S * S = 1)
    (hc : C - Cᵀ = S) : admissible (S * C) := by
  intro a
  let H := S * C - a • (1 : Mat₂ d)
  have he : S * H = C - a • S := by
    unfold H
    rw [mul_sub, ← mul_assoc, hs, one_mul, mul_smul_comm, mul_one]
  have hw : S * H - (S * H)ᵀ = S := by
    calc
      _ = C - Cᵀ := by
        rw [he, Matrix.transpose_sub, Matrix.transpose_smul, ht]
        abel
      _ = S := hc
  calc
    d = (1 : Mat₂ d).rank := by rw [Matrix.rank_one, Fintype.card_fin]
    _ = (S * S).rank := by rw [hs]
    _ ≤ S.rank := Matrix.rank_mul_le_right S S
    _ = (S * H - (S * H)ᵀ).rank := congrArg Matrix.rank hw.symm
    _ ≤ (S * H).rank + (S * H)ᵀ.rank := rank_diff _ _
    _ = 2 * (S * H).rank := by rw [Matrix.rank_transpose, two_mul]
    _ ≤ 2 * H.rank := Nat.mul_le_mul_left 2 (Matrix.rank_mul_le_right _ _)

/-- The defects on the triangle 0,i,j control a single commutator. -/
private theorem transfer (S C₀ Cᵢ Cⱼ M N : Mat₂ d) (hs : S * S = 1)
    (ha : N * S = S * M) (n : ℕ) (hi : (C₀ - Cᵢ).rank ≤ n)
    (hij : (Cᵢ * M - N * Cⱼ).rank ≤ n) (hj : (Cⱼ - C₀).rank ≤ n) :
    (S * C₀ * M - M * (S * C₀)).rank ≤ 3 * n := by
  have hsn : S * N = M * S := by
    calc
      _ = S * N * (S * S) := by rw [hs, mul_one]
      _ = S * (N * S) * S := by simp only [mul_assoc]
      _ = M * S := by rw [ha, ← mul_assoc, hs, one_mul]
  have he : S * C₀ * M - M * (S * C₀) = S * (C₀ * M - N * C₀) := by
    rw [mul_sub, ← mul_assoc S C₀, ← mul_assoc S N, hsn, mul_assoc M S]
  have ht : C₀ * M - N * C₀ =
      (C₀ - Cᵢ) * M + (Cᵢ * M - N * Cⱼ) + N * (Cⱼ - C₀) := by
    rw [sub_mul, mul_sub]
    abel
  rw [he]
  refine (Matrix.rank_mul_le_right _ _).trans ?_
  rw [ht]
  have h1 := (Matrix.rank_mul_le_left (C₀ - Cᵢ) M).trans hi
  have h3 := (Matrix.rank_mul_le_right N (Cⱼ - C₀)).trans hj
  have h12 := (rank_sum ((C₀ - Cᵢ) * M) (Cᵢ * M - N * Cⱼ)).trans (Nat.add_le_add h1 hij)
  exact (rank_sum _ _).trans ((Nat.add_le_add h12 h3).trans (by omega))

end MatrixAvoid
open MatrixAvoid

/-- Integer matrices satisfying the symplectic coefficient identities and
the residue-level obstruction, with the original strict threshold. -/
theorem coeff_exists (d : ℕ) (hd : 0 < d) (he : Even d) :
    ∃ J : IntMat d, ∃ M : Fin 4 → Fin 4 → IntMat d, Coeff J M ∧ Hard J M := by
  obtain ⟨J,ht,hs⟩ := symplectic_exists d he
  obtain ⟨A,B,C,havoid⟩ := exists_avoiding d hd he
  let M := edge J A B C
  have hcoeff : Coeff J M := edge_coeff J A B C ht hs
  refine ⟨J, M, hcoeff, ?_⟩
  intro D hD n hr
  have ht' : (red J)ᵀ = red J := by
    rw [← red_transpose, ht, red_neg, ZModModule.neg_eq_self]
  have hs' : red J * red J = 1 := by
    rw [← red_mul, hs, red_neg, red_one, ZModModule.neg_eq_self]
  have hh := havoid (red J * D 0) (admissible_of_skew _ _ ht' hs' (hD 0))
  have small (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) :
      (red J * D 0 * red (M i j) - red (M i j) * (red J * D 0)).rank ≤ 3 * n := by
    have ha := congrArg red (hcoeff.adj i j)
    rw [red_mul, red_mul, red_transpose] at ha
    have h₁ := hr 0 i hi.symm
    have h₃ := hr j 0 hj
    have h0i : M 0 i = 1 ∧ M i 0 = 1 := edge_zero J A B C hs i hi
    have h0j : M 0 j = 1 ∧ M j 0 = 1 := edge_zero J A B C hs j hj
    rw [h0i.1, h0i.2, red_one, Matrix.transpose_one, mul_one, one_mul] at h₁
    rw [h0j.1, h0j.2, red_one, Matrix.transpose_one, mul_one, one_mul] at h₃
    exact transfer _ _ _ _ _ _ hs' ha n h₁ (hr i j hij) h₃
  have h12 := small 1 2 (by decide) (by decide) (by decide)
  have h13 := small 1 3 (by decide) (by decide) (by decide)
  have h23 := small 2 3 (by decide) (by decide) (by decide)
  rw [show red (M 1 2) = A from red_lift₂ A] at h12
  rw [show red (M 1 3) = B from red_lift₂ B] at h13
  rw [show red (M 2 3) = C from red_lift₂ C] at h23
  omega

end Four
