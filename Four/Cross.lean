import Four.LocalForms
import Four.Gauss

/-! The two cross restrictions use the same ordered arguments. The defect is
read from two rows, hence at most the square of the number of global rows. -/
noncomputable section
namespace Four
open scoped BigOperators Classical
variable {A : Type} [AddCommGroup A] {d : ℕ} {T : A →+ A} {ω : Bi A}
    {b : Fin 4 → Bi A} {Q : A × A → Ang} {α : Fin 4 → A → ℂ}

theorem cross_id (T : A →+ A) (b : Fin 4 → Bi A) (x y : A) :
    defect (b 3) T x y =
      total (proj T) b (x,0) (0,y) - total (proj T) b (0,x) (y,0) := by
  simp [defect, total_apply, Fin.sum_univ_succ, proj]

theorem cross_size [Finite A] (T : A →+ A) (b : Fin 4 → Bi A) :
    Nat.card (defect (b 3) T).range ≤ (Nat.card (total (proj T) b).range)^2 := by
  let C := total (proj T) b
  let D := defect (b 3) T
  have : Finite C.range := Finite.of_surjective C.rangeRestrict C.rangeRestrict_surjective
  let u (f : D.range) : A := f.property.choose
  have hu (f : D.range) : D (u f) = f.val := f.property.choose_spec
  let F (f : D.range) : C.range × C.range :=
    (C.rangeRestrict (u f,0), C.rangeRestrict (0,u f))
  have hi : Function.Injective F := by
    intro f g he
    have e1 : C (u f,0) = C (u g,0) := congrArg (fun z : C.range × C.range => z.1.val) he
    have e2 : C (0,u f) = C (0,u g) := congrArg (fun z : C.range × C.range => z.2.val) he
    apply Subtype.ext
    rw [← hu f, ← hu g]
    ext y
    change defect (b 3) T (u f) y = defect (b 3) T (u g) y
    rw [cross_id, cross_id, e1, e2]
  rw [sq, ← Nat.card_prod]
  exact Nat.card_le_card_of_injective F hi

theorem Lift.row_bound [Finite A] (h : Lift T ω b Q α) (H : Obstruction d T ω)
    (B : Fin 4 → Bi A) (hB : ∀ i, IsSymm (B i)) :
    2^d < (Nat.card (total (proj T) (fun i => B i - b i)).range)^192 := by
  let c : Fin 4 → Bi A := fun i => B i - b i
  have sk (x y : A) : (- c 3) x y - (- c 3) y x = ω x y := by
    have e : b 3 x y - b 3 y x = ω x y := h.skew 3 x y
    simp only [c, AddMonoidHom.sub_apply, AddMonoidHom.neg_apply, hB 3 x y]
    rw [← e]
    abel
  have he : defect (-c 3) T = -defect (c 3) T := by
    ext x y
    simp [defect]
    abel
  have hr : (defect (-c 3) T).range = (defect (c 3) T).range := by
    rw [he]
    ext x
    simp only [AddMonoidHom.mem_range, AddMonoidHom.neg_apply]
    constructor <;> rintro ⟨y,rfl⟩ <;> exact ⟨-y, by simp⟩
  have H0 := H.bound _ sk
  rw [hr] at H0
  have h1 := Nat.pow_le_pow_left (cross_size T c) 96
  rw [← pow_mul] at h1
  exact lt_of_lt_of_le H0 h1

theorem Polar.symm {G : Type} [AddCommGroup G] {P : G → Ang} {C : Bi G} (h : Polar P C) :
    IsSymm C := by
  intro x y
  rw [← h x y, ← h y x, add_comm x y]
  abel

theorem Lift.phase_bound [Fintype A] (h : Lift T ω b Q α) (H : Obstruction d T ω)
    (R : Fin 4 → A → Ang) (hR : ∀ i, Quad (R i)) :
    ‖𝔼 v, e (Q v + ∑ j, R j (proj T j v))‖ < (2:ℝ)^(-(d:ℝ)/384) := by
  choose B hB using hR
  apply gauss_exp _ (h.row_bound H B (fun i => (hB i).symm))
  intro v w
  have hq := h.polar v w
  simp only [AddMonoidHom.neg_apply, total_apply] at hq
  simp only [total_apply, AddMonoidHom.sub_apply, Finset.sum_sub_distrib, map_add, map_zero]
  have e : (∑ i, R i (proj T i v + proj T i w)) - (∑ i, R i (proj T i v))
          - (∑ i, R i (proj T i w)) + (∑ i, R i 0) =
      ∑ i, B i (proj T i v) (proj T i w) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hB i _ _
  rw [← e, sub_eq_add_neg _ (∑ i, b i (proj T i v) (proj T i w)), ← hq]
  abel
end Four
