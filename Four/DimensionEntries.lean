import Four.DimensionPure
import Mathlib.LinearAlgebra.UnitaryGroup

/-! Local operator hypotheses implying the entry bound used by dimension_bound. -/

noncomputable section
namespace Four.Dimension
open scoped BigOperators ComplexConjugate Classical

variable {X : Type} [Fintype X] {M : X → X → ℂ}

theorem entry_of_columns (hM : ∀ y, ∑ x, ‖M x y‖ ^ 2 ≤ 1) (x y : X) :
    ‖M x y‖ ≤ 1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [one_pow]
  exact (Finset.single_le_sum (f := fun z => ‖M z y‖ ^ 2)
    (fun z _ => sq_nonneg _) (Finset.mem_univ x)).trans (hM y)

/-- A contraction in the Euclidean norm has all column norms at most one. -/
theorem entry_of_contraction
    (hM : ∀ v : X → ℂ, ∑ x, ‖∑ y, M x y * v y‖ ^ 2 ≤ ∑ y, ‖v y‖ ^ 2)
    (x y : X) : ‖M x y‖ ≤ 1 := by
  apply entry_of_columns _ x y
  intro i
  simpa [mul_ite, apply_ite (fun z : ℂ => ‖z‖), ite_pow] using
    hM (fun j => if j = i then 1 else 0)

theorem entry_of_orthonormal (hM : ∀ y, ∑ x, conj (M x y) * M x y = 1)
    (x y : X) : ‖M x y‖ ≤ 1 :=
  entry_of_columns (fun z => (norm_sq_sum (ψ := fun i => M i z) (hM z)).le) x y

theorem entry_of_unitary [DecidableEq X] (U : Matrix X X ℂ)
    (hU : U ∈ Matrix.unitaryGroup X ℂ) (x y : X) : ‖U x y‖ ≤ 1 := by
  apply entry_of_orthonormal _ x y
  intro i
  have he := congrArg (fun V : Matrix X X ℂ => V i i) (Matrix.mem_unitaryGroup_iff'.mp hU)
  simpa only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Matrix.one_apply_eq] using he

theorem entry_of_qBinary {A : Type} [Fintype A] {U : QMatrix A} (hU : QBinary U)
    (x y : QLocal A) : ‖U x y‖ ≤ 1 := by
  apply entry_of_orthonormal _ x y
  intro i
  simpa only [← hU.1 i, ↓reduceIte] using hU.2 i i

end Four.Dimension
