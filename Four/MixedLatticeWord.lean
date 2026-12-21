import Four.LocalForms
import Four.BinaryLiftWords
import Four.BinaryFreeAdjust

/-! The mixed-torsion quadratic angle is trivial on all freely cancelling relations.
The argument uses only the central extensions and the polarization identity. -/

noncomputable section
namespace Four

variable {A : Type} [AddCommGroup A]

namespace MixedLattice
open BinaryFree BinaryLift

abbrev Words (A : Type) [AddCommGroup A] := ∀ i, G (fun _ => A) i

variable (b : Fin 4 → Bi A)

/-- The first two readings recover the point coordinates. -/
def point (x : Words A) : A × A :=
  ((word (W := fun _ => A) b 0 (x 0)).point, (word (W := fun _ => A) b 1 (x 1)).point)

@[simp] theorem point_one : point b 1 = 0 := by simp [point]

theorem point_mul (x y : Words A) : point b (x * y) = point b x + point b y := by
  ext <;> simp [point]

theorem point_reading (T : A →+ A) (w : FreeGroup (A × A)) (i : Fin 4) :
    (word (W := fun _ => A) b i (π (W := fun _ => A) (proj T) w i)).point =
      proj T i (point b (π (W := fun _ => A) (proj T) w)) := by
  obtain ⟨v, hv⟩ := point_clause (W := fun _ => A) (proj T) b w
  rw [hv, point, hv, hv]
  rfl

end MixedLattice

namespace Lift
open BinaryFree MixedLattice

variable {T : A →+ A} {ω : Bi A} {b : Fin 4 → Bi A} {Q : A × A → Ang} {α : Fin 4 → A → ℂ}

/-- The sum of the four twisted phases has a multiplication error equal to the
negative of the polarization of Q, so adding Q of the point gives a character. -/
theorem word_formula (h : Lift T ω b Q α) (w : FreeGroup (A × A)) :
    (FreeGroup.lift fun x => Multiplicative.ofAdd (Q x)) w =
      Multiplicative.ofAdd
        (BinaryLift.total (W := fun _ => A) b (π (W := fun _ => A) (proj T) w) +
          Q (point b (π (W := fun _ => A) (proj T) w))) := by
  let p := π (W := fun _ => A) (proj T)
  let c := BinaryLift.total (W := fun _ => A) b
  let f : FreeGroup (A × A) →* Multiplicative Ang := {
    toFun u := Multiplicative.ofAdd (c (p u) + Q (point b (p u)))
    map_one' := by simp [c, h.zero]
    map_mul' := by
      intro u v
      apply Multiplicative.toAdd.injective
      simp only [map_mul, point_mul, toAdd_mul, toAdd_ofAdd, c, BinaryLift.total_mul]
      have hp := h.polar (point b (p u)) (point b (p v))
      simp only [h.zero, add_zero, AddMonoidHom.neg_apply, total_apply] at hp
      simp only [p, point_reading] at hp ⊢
      rw [← neg_eq_iff_eq_neg.mpr hp]
      abel
  }
  have hf : f = FreeGroup.lift fun x => Multiplicative.ofAdd (Q x) := by
    apply FreeGroup.ext_hom
    intro x
    change Multiplicative.ofAdd (c (p (FreeGroup.of x)) + Q (point b (p (FreeGroup.of x)))) = _
    simp [c, p, BinaryLift.total, point, proj]
  exact (DFunLike.congr_fun hf w).symm

theorem word (h : Lift T ω b Q α) (w : FreeGroup (A × A))
    (hw : ∀ i, raw (W := fun _ => A) (proj T) i w = 1) :
    (FreeGroup.lift fun x => Multiplicative.ofAdd (Q x)) w = 1 := by
  have hp : π (W := fun _ => A) (proj T) w = 1 := by
    funext i
    rw [← read_gen, hw, map_one, Pi.one_apply]
  rw [h.word_formula, hp, BinaryLift.total_one, point_one, h.zero, zero_add]
  rfl

end Lift
end Four
