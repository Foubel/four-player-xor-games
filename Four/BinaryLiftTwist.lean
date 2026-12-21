import Four.Base
import Mathlib.GroupTheory.Commutator.Basic

/-! The central extension defined by a biadditive form. -/

noncomputable section
namespace Four.BinaryLift
open scoped commutatorElement

variable {A : Type} [AddCommGroup A]

@[ext] structure Twist (B : Bi A) where
  point : A
  phase : Ang

namespace Twist
variable {B : Bi A}

instance : One (Twist B) := ⟨⟨0, 0⟩⟩
instance : Mul (Twist B) :=
  ⟨fun x y => ⟨x.point + y.point, x.phase + y.phase + B x.point y.point⟩⟩
instance : Inv (Twist B) :=
  ⟨fun x => ⟨-x.point, -x.phase + B x.point x.point⟩⟩

@[simp] theorem point_one : (1 : Twist B).point = 0 := rfl
@[simp] theorem phase_one : (1 : Twist B).phase = 0 := rfl

@[simp] theorem point_mul (x y : Twist B) : (x * y).point = x.point + y.point := rfl
theorem phase_mul (x y : Twist B) :
    (x * y).phase = x.phase + y.phase + B x.point y.point := rfl

@[simp] theorem point_inv (x : Twist B) : x⁻¹.point = -x.point := rfl
theorem phase_inv (x : Twist B) : x⁻¹.phase = -x.phase + B x.point x.point := rfl

instance : Group (Twist B) where
  one_mul x := by ext <;> simp [phase_mul]
  mul_one x := by ext <;> simp [phase_mul]
  mul_assoc x y z := by ext <;> simp [phase_mul] <;> abel
  inv_mul_cancel x := by ext <;> simp [phase_mul, phase_inv]

def project (B : Bi A) : Twist B →* Multiplicative A where
  toFun x := Multiplicative.ofAdd x.point
  map_one' := rfl
  map_mul' _ _ := rfl

theorem phase_comm (x y : Twist B) :
    (⁅x, y⁆).phase = B x.point y.point - B y.point x.point := by
  rw [commutatorElement_def]
  simp only [phase_mul, phase_inv, point_mul, point_inv, map_add, map_neg,
    AddMonoidHom.add_apply, AddMonoidHom.neg_apply, neg_add, neg_neg]
  abel

end Twist
end Four.BinaryLift
