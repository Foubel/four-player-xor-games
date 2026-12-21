import Four.Base
import Mathlib.Analysis.RCLike.Basic

/-! Complex characters of a finite abelian group as additive circle-valued maps. -/

noncomputable section
namespace Four

variable {A : Type} [AddCommGroup A]

def angChar (l : A →+ Ang) : AddChar A ℂ where
  toFun x := e (l x)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [map_add, e_add]

@[simp] theorem angChar_apply (l : A →+ Ang) (x : A) : angChar l x = e (l x) := rfl

variable [Finite A]

private def charValue (ξ : AddChar A ℂ) (x : A) : Ang :=
  (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).symm
    ⟨ξ x, mem_sphere_zero_iff_norm.mpr (ξ.norm_apply x)⟩

private theorem e_charValue (ξ : AddChar A ℂ) (x : A) : e (charValue ξ x) = ξ x := by
  let w : Circle := ⟨ξ x, mem_sphere_zero_iff_norm.mpr (ξ.norm_apply x)⟩
  let φ := AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)
  rw [e, ← AddCircle.homeomorphCircle_apply one_ne_zero]
  exact congrArg (fun z : Circle => (z : ℂ)) (φ.apply_symm_apply w)

def charAng (ξ : AddChar A ℂ) : A →+ Ang where
  toFun := charValue ξ
  map_zero' := e_injective (by rw [e_charValue, AddChar.map_zero_eq_one, e_zero])
  map_add' x y := e_injective (by
    rw [e_charValue, AddChar.map_add_eq_mul, e_add, e_charValue, e_charValue])

@[simp] theorem e_charAng (ξ : AddChar A ℂ) (x : A) : e (charAng ξ x) = ξ x :=
  e_charValue ξ x

def charAngEquiv : AddChar A ℂ ≃+ (A →+ Ang) where
  toFun := charAng
  invFun := angChar
  left_inv ξ := DFunLike.ext _ _ fun x => e_charAng ξ x
  right_inv l := DFunLike.ext _ _ fun x => e_injective (e_charAng (angChar l) x)
  map_add' ξ χ := DFunLike.ext _ _ fun x => e_injective (by
    rw [AddMonoidHom.add_apply, e_add, e_charAng, e_charAng, e_charAng, AddChar.add_apply])

@[simp] theorem charAng_add (ξ χ : AddChar A ℂ) : charAng (ξ + χ) = charAng ξ + charAng χ :=
  charAngEquiv.map_add ξ χ

@[simp] theorem charAng_zero : charAng (0 : AddChar A ℂ) = 0 := charAngEquiv.map_zero

end Four
