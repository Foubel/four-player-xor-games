import Four.Algebra
import Four.CharAng
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! The integral alternating pairing realizes the full character dual,
and preserves the image size of the commutator with T. -/

noncomputable section
namespace Four.Layers
open Matrix
variable {d : ℕ} (J : IntMat d) (M : Fin 4 → Fin 4 → IntMat d)

private theorem t_circle (i : Fin 4) :
    t i = ZMod.toAddCircle (1 : ZMod (2 ^ ordExp i)) := by
  rw [t, τ, ← map_nsmul, Nat.smul_one_eq_cast, ZMod.toAddCircle_natCast,
    ← Nat.cast_one (R := ZMod (2 ^ ordExp i)), ZMod.toAddCircle_natCast]
  congr 1
  fin_cases i <;> norm_num [denom, ordExp]

/-- Pairing against a column of J reads the negative of one coordinate,
since J squared is minus the identity. -/
theorem w_column (H : Coeff J M) (i : Fin 4) (a : Fin d) (x : R d) :
    w J x (∑ b, J b a • r i b) = -ZMod.toAddCircle (x i a) := by
  let eval : R d →+ ZMod (2 ^ ordExp i) :=
    AddMonoidHom.mk' (fun y => y i a) (by intro u v; rfl)
  let col := ∑ b, J b a • r i b
  have he : (w J).flip col = -(ZMod.toAddCircle.comp eval) := by
    apply Layers.ext
    intro j c
    change w J (r j c) (∑ b, J b a • r i b) = -ZMod.toAddCircle (r j c i a)
    by_cases h : j = i
    · subst j
      have hh : w J (r i c) (∑ b, J b a • r i b) = (J * J) c a • t i := by
        rw [map_sum, Matrix.mul_apply, Finset.sum_smul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [map_zsmul, w_r, ite_eq_left rfl, smul_smul, mul_comm]
      rw [hh, H.sq, Matrix.neg_apply, Matrix.one_apply]
      by_cases hca : c = a
      · subst c; simp [t_circle]
      · simp [hca, Ne.symm hca]
    · simp only [map_sum, map_zsmul, w_r, ite_eq_right h, smul_zero, Finset.sum_const_zero]
      simp [Ne.symm h]
  exact DFunLike.congr_fun he x

theorem w_nondegenerate (H : Coeff J M) (x : R d) (hx : ∀ y, w J x y = 0) : x = 0 := by
  funext i a
  have he := w_column J M H i a x
  rw [hx, eq_comm, neg_eq_zero, ZMod.toAddCircle_eq_zero] at he
  exact he

theorem form_nondegenerate (H : Coeff J M) (x : A d)
    (hx : ∀ y, form J x y = 0) : x = 0 := by
  apply Prod.ext
  · apply w_nondegenerate J M H
    intro y
    simpa [form_apply] using hx (y, 0)
  · apply w_nondegenerate J M H
    intro y
    simpa [form_apply] using hx (0, y)

theorem form_perfect (H : Coeff J M) : Function.Bijective (form J) := by
  have hi : Function.Injective (form J) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact form_nondegenerate J M H x (fun y => DFunLike.congr_fun hx y)
  let : Finite (A d →+ Ang) := Finite.of_equiv _ (charAngEquiv (A := A d)).toEquiv
  rw [Nat.bijective_iff_injective_and_card]
  refine ⟨hi, ?_⟩
  rw [← Nat.card_congr (charAngEquiv (A := A d)).toEquiv,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]

/-- Exact adjoint condition D + D* = I forces a large commutator. -/
theorem commutator_bound (H : Coeff J M) (L : Hard J M) (D : A d →+ A d)
    (hD : ∀ x y, form J (D x) y + form J x (D y) = form J x y) :
    2 ^ d < (Nat.card ((T M).comp D - D.comp (T M)).range) ^ 96 := by
  have ho := obstruction J M H L
  let B := (form J).comp D
  have hB (x y : A d) : B x y - B y x = form J x y := by
    change form J (D x) y - form J (D y) x = _
    rw [ho.alt.skew (D y) x, sub_neg_eq_add, hD]
  have he : defect B (T M) = (form J).comp ((T M).comp D - D.comp (T M)) := by
    apply AddMonoidHom.ext
    intro x
    apply AddMonoidHom.ext
    intro y
    change form J (D x) (T M y) - form J (D (T M x)) y =
      form J (T M (D x) - D (T M x)) y
    rw [map_sub, AddMonoidHom.sub_apply, ho.adjoint]
  have hb := ho.bound B hB
  rw [he, AddMonoidHom.range_comp, AddSubgroup.card_map_of_injective
    (form_perfect J M H).injective] at hb
  exact hb

end Four.Layers

#print axioms Four.Layers.form_nondegenerate
#print axioms Four.Layers.form_perfect
#print axioms Four.Layers.commutator_bound
