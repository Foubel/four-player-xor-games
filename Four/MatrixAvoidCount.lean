import Four.MatrixAvoidDimension
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Counting matrices whose commutator with a fixed operator has small rank. -/

noncomputable section
namespace Four.MatrixAvoid

open Module Submodule LinearMap

abbrev Mat (K : Type) (d : ℕ) := Matrix (Fin d) (Fin d) K
variable {K : Type} [Field K] {d r : ℕ}

def admissible (Y : Mat K d) : Prop :=
  ∀ a : K, d ≤ 2 * (Y - a • (1 : Mat K d)).rank

def commMap (Y : Mat K d) : Mat K d →ₗ[K] Mat K d where
  toFun M := Y * M - M * Y
  map_add' A B := by rw [mul_add, add_mul, add_sub_add_comm]
  map_smul' a M := by rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]; rfl

theorem comm_ker_bound (Y : Mat K d) (hy : admissible Y) :
    2 * finrank K (LinearMap.ker (commMap Y)) ≤ d * d := by
  let F := (LinearMap.ker (commMap Y)).map Matrix.toLin'.toLinearMap
  have he (a : K) :
      2 * finrank K (LinearMap.ker (Matrix.toLin' Y - a • LinearMap.id)) ≤
        finrank K (Fin d → K) := by
    have hh := hy a
    change d ≤ 2 * finrank K (LinearMap.range (Matrix.toLin' (Y - a • (1 : Mat K d)))) at hh
    have hs := (Matrix.toLin' (Y - a • (1 : Mat K d))).finrank_range_add_finrank_ker
    rw [map_sub, map_smul, Matrix.toLin'_one] at hh hs
    rw [finrank_pi, Fintype.card_fin] at hs ⊢
    omega
  have hf : ∀ f ∈ F, ∀ x, f (Matrix.toLin' Y x) = Matrix.toLin' Y (f x) := by
    rintro _ ⟨M,hM,rfl⟩ x
    have hm : Y * M = M * Y :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp hM : Y * M - M * Y = 0)
    change (Matrix.toLin' M ∘ₗ Matrix.toLin' Y) x = (Matrix.toLin' Y ∘ₗ Matrix.toLin' M) x
    rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hm]
  have hc := comm_bound (Matrix.toLin' Y) he F hf
  unfold F at hc
  rw [LinearEquiv.finrank_map_eq, finrank_pi, Fintype.card_fin] at hc
  exact hc

/-- A rank at most r matrix factors through the r-dimensional vector space,
including when r is zero. -/
theorem rank_factor (M : Mat K d) (hr : M.rank ≤ r) :
    ∃ (A : Matrix (Fin d) (Fin r) K) (B : Matrix (Fin r) (Fin d) K), A * B = M := by
  let f := Matrix.toLin' M
  have hd : finrank K (LinearMap.range f) ≤ finrank K (Fin r → K) := by
    rw [finrank_pi, Fintype.card_fin]
    exact hr
  obtain ⟨s,hs⟩ := finrank_le_iff_exists_linearMap.mp hd
  obtain ⟨t,ht⟩ := s.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hs)
  refine ⟨Matrix.toLin'.symm ((LinearMap.range f).subtype ∘ₗ t),
    Matrix.toLin'.symm (s ∘ₗ f.rangeRestrict), ?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  change (((t ∘ₗ s) (f.rangeRestrict x)) : Fin d → K) = f x
  rw [ht]
  rfl

open scoped Classical
variable [Fintype K]

theorem card_matrix (K : Type) [Field K] [Fintype K] (m n : ℕ) :
    Fintype.card (Matrix (Fin m) (Fin n) K) = Fintype.card K ^ (m * n) := by
  rw [Module.card_eq_pow_finrank (K := K) (V := Matrix (Fin m) (Fin n) K),
    Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, Fintype.card_fin]

def bad (Y : Mat K d) (r : ℕ) : Finset (Mat K d) :=
  Finset.univ.filter fun M => (Y * M - M * Y).rank ≤ r

/-- All bad matrices lie in the image of the product of two rectangular
matrix spaces with the linear commutant.  A choice of one preimage per
commutator is enough. The choice need not be linear. -/
theorem bad_card_le (Y : Mat K d) (hy : admissible Y) (r : ℕ) :
    (bad Y r).card ≤ Fintype.card K ^ (d * r + (r * d + d * d / 2)) := by
  classical
  let pre (P : Mat K d) : Mat K d :=
    if hp : ∃ X, commMap Y X = P then hp.choose else 0
  have hpre (M : Mat K d) : commMap Y (pre (commMap Y M)) = commMap Y M := by
    have hh : ∃ X, commMap Y X = commMap Y M := ⟨M, rfl⟩
    unfold pre
    rw [dite_eq_left hh]
    exact hh.choose_spec
  let Code := Matrix (Fin d) (Fin r) K × Matrix (Fin r) (Fin d) K × (commMap Y).ker
  let decode (p : Code) := pre (p.1 * p.2.1) + p.2.2.val
  have hsub : bad Y r ⊆ Finset.univ.image decode := by
    intro M hM
    have hr : (commMap Y M).rank ≤ r := (Finset.mem_filter.mp hM).2
    obtain ⟨A,B,hAB⟩ := rank_factor (commMap Y M) hr
    have hk : M - pre (commMap Y M) ∈ (commMap Y).ker := by
      rw [LinearMap.mem_ker, map_sub, hpre, sub_self]
    refine Finset.mem_image.mpr ⟨(A, B, ⟨_,hk⟩), Finset.mem_univ _, ?_⟩
    change pre (A * B) + (M - pre (commMap Y M)) = M
    rw [hAB, add_sub_cancel]
  have hc : (bad Y r).card ≤ Fintype.card Code := by
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans_eq Finset.card_univ)
  refine hc.trans ?_
  unfold Code
  rw [Fintype.card_prod, Fintype.card_prod, card_matrix, card_matrix,
    Module.card_eq_pow_finrank (K := K) (V := (commMap Y).ker), ← pow_add, ← pow_add]
  have hh := comm_ker_bound Y hy
  exact Nat.pow_le_pow_right Fintype.card_pos (by omega)

end Four.MatrixAvoid
