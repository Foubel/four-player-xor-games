import Four.BinaryLiftTwist
import Four.BinaryFreeDef
import Mathlib.GroupTheory.Abelianization.Defs

/-! Evaluation of the four normalized words in the local central extensions. -/

noncomputable section
namespace Four.BinaryLift
open BinaryFree
open scoped commutatorElement

variable {E : Type} [AddCommGroup E] {W : Fin 4 → Type} [∀ i, AddCommGroup (W i)]
  (P : ∀ i, E →+ W i) (b : ∀ i, Bi (W i))

def word (i : Fin 4) : G W i →* Twist (b i) :=
  FreeGroup.lift fun x => ⟨x.val, 0⟩

@[simp] theorem word_gen (i : Fin 4) (x : W i) :
    word b i (gen (W := W) i x) = ⟨x, 0⟩ := by
  by_cases hx : x = 0
  · subst x
    rw [gen_zero, map_one]
    rfl
  · simp [word, gen, hx]

def total (x : ∀ i, G W i) : Ang := ∑ i, (word b i (x i)).phase

@[simp] theorem total_one : total b 1 = 0 := by simp [total]

theorem total_mul (x y : ∀ i, G W i) :
    total b (x * y) = total b x + total b y +
      ∑ i, b i (word b i (x i)).point (word b i (y i)).point := by
  simp only [total, Pi.mul_apply, map_mul, Twist.phase_mul, Finset.sum_add_distrib]

/-- Every word in the image of the clause homomorphism has a point tuple on
the original linear support. This includes inverses and the zero generators. -/
theorem point_clause (w : FreeGroup E) :
    ∃ v, ∀ i, (word b i (π P w i)).point = P i v := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨0, by simp⟩
  | of x => exact ⟨x, by simp⟩
  | inv_of x ih =>
    obtain ⟨v, hv⟩ := ih
    refine ⟨-v, fun i => ?_⟩
    rw [map_inv, Pi.inv_apply, map_inv, Twist.point_inv, hv, map_neg]
  | mul x y ih ik =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨v, hv⟩ := ik
    refine ⟨u + v, fun i => ?_⟩
    rw [map_mul, Pi.mul_apply, map_mul, Twist.point_mul, hu, hv, map_add]

/-- The cocycle sum vanishes on the clause image, so the phase sum there
is a character. This character is trivial on all generators. -/
theorem total_clause (hb : ∀ v w, ∑ i, b i (P i v) (P i w) = 0)
    (w : FreeGroup E) : total b (π P w) = 0 := by
  let f : FreeGroup E →* Multiplicative Ang :=
    { toFun := fun u => Multiplicative.ofAdd (total b (π P u))
      map_one' := by rw [map_one, total_one]; rfl
      map_mul' := by
        intro u v
        obtain ⟨x, hx⟩ := point_clause P b u
        obtain ⟨y, hy⟩ := point_clause P b v
        rw [map_mul, total_mul]
        simp only [hx, hy, hb, add_zero]
        rfl }
  have hf : f = 1 := by
    apply FreeGroup.ext_hom
    intro x
    apply Multiplicative.toAdd.injective
    change total b (π P (FreeGroup.of x)) = 0
    simp [total]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hf w)

/-- The point projection is a homomorphism to a commutative group. -/
theorem point_derived (x : commutator (∀ i, G W i)) (i : Fin 4) :
    (word b i (x.val i)).point = 0 := by
  let f := (Twist.project (b i)).comp ((word b i).comp (Pi.evalMonoidHom (G W) i))
  have h := MonoidHom.mem_ker.mp (Abelianization.commutator_subset_ker f x.property)
  exact congrArg Multiplicative.toAdd h

end Four.BinaryLift
