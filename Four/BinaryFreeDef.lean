import Four.BinaryGroupDef
import Mathlib.GroupTheory.FreeGroup.Basic

/-! Free groups of normalized question letters and the image of the clause group. -/

noncomputable section
namespace Four.BinaryFree

variable {E : Type} [AddCommGroup E] {W : Fin 4 → Type} [∀ i, AddCommGroup (W i)]

abbrev G (W : Fin 4 → Type) [∀ i, AddCommGroup (W i)] (i : Fin 4) :=
  FreeGroup {x : W i // x ≠ 0}

open scoped Classical in
def gen (i : Fin 4) (x : W i) : G W i :=
  if h : x ≠ 0 then FreeGroup.of ⟨x, h⟩ else 1

@[simp] theorem gen_zero (i : Fin 4) : gen (W := W) i 0 = 1 := by simp [gen]

@[simp] theorem gen_coe (i : Fin 4) (x : {x : W i // x ≠ 0}) :
    gen (W := W) i x.val = FreeGroup.of x := by simp [gen, x.property]

theorem closure_range_gen (W : Fin 4 → Type) [∀ i, AddCommGroup (W i)] (i : Fin 4) :
    Subgroup.closure (Set.range (gen (W := W) i)) = ⊤ := by
  apply top_unique
  rw [← FreeGroup.closure_range_of {x : W i // x ≠ 0}]
  apply Subgroup.closure_mono
  rintro _ ⟨x, rfl⟩
  exact ⟨x.val, gen_coe i x⟩

variable (P : ∀ i, E →+ W i)

/-- Normalized readings omit the zero letter at every coordinate. -/
def π : FreeGroup E →* ∀ i, G W i :=
  FreeGroup.lift fun x i => gen (W := W) i (P i x)

/-- Raw readings keep every letter, including zero. -/
def raw (i : Fin 4) : FreeGroup E →* FreeGroup (W i) :=
  FreeGroup.lift fun x => FreeGroup.of (P i x)

@[simp] theorem π_of (x : E) (i : Fin 4) :
    π P (FreeGroup.of x) i = gen (W := W) i (P i x) := by simp [π]

@[simp] theorem raw_of (x : E) (i : Fin 4) :
    raw P i (FreeGroup.of x) = FreeGroup.of (P i x) := by simp [raw]

variable (hP : ∀ i j : Fin 4, i ≠ j → ∀ x : W i, ∀ y : W j, ∃ v, P i v = x ∧ P j v = y)
include hP

/-- Lift an arbitrary word of coordinate i while forcing coordinate j to be trivial. -/
theorem lift_one (i j : Fin 4) (hij : i ≠ j) (x : G W i) :
    ∃ w : FreeGroup E, π P w i = x ∧ π P w j = 1 := by
  induction x using FreeGroup.induction_on with
  | one => exact ⟨1, by simp⟩
  | of x =>
    obtain ⟨v, hi, hj⟩ := hP i j hij x.val 0
    exact ⟨FreeGroup.of v, by simp [hi, hj]⟩
  | inv_of x ih =>
    obtain ⟨w, hi, hj⟩ := ih
    exact ⟨w⁻¹, by simp [hi, hj]⟩
  | mul x y ih ik =>
    obtain ⟨u, hi, hj⟩ := ih
    obtain ⟨v, hi', hj'⟩ := ik
    exact ⟨u * v, by simp [hi, hj, hi', hj']⟩

theorem pairFull : Four.BinaryGroup.PairFull (π P).range := by
  intro i j hij x y
  obtain ⟨u, hi, hj⟩ := lift_one P hP i j hij x
  obtain ⟨v, hj', hi'⟩ := lift_one P hP j i hij.symm y
  exact ⟨π P (u * v), ⟨u * v, rfl⟩, by simp [hi, hj, hi', hj']⟩

end Four.BinaryFree
