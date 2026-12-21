import Four.CSMean
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality

/-! The commuting subgroup and the second moment of modulated translations. -/

noncomputable section
namespace Four
open scoped BigOperators ComplexConjugate Classical

variable {A : Type} [AddCommGroup A]

/-- Points of `H` whose modulated translations commute with all points of `H`. -/
def radical (H : AddSubgroup (A × AddChar A ℂ)) : AddSubgroup (A × AddChar A ℂ) where
  carrier := {z | z ∈ H ∧ ∀ w ∈ H, z.2 w.1 = w.2 z.1}
  zero_mem' := ⟨H.zero_mem, by simp⟩
  add_mem' := by
    rintro z t ⟨hz, h⟩ ⟨ht, k⟩
    refine ⟨H.add_mem hz ht, fun w hw => ?_⟩
    simp [AddChar.map_add_eq_mul, h w hw, k w hw]
  neg_mem' := by
    rintro z ⟨hz, h⟩
    refine ⟨H.neg_mem hz, fun w hw => ?_⟩
    simp [AddChar.map_neg_eq_inv, h w hw]

theorem mem_radical {H : AddSubgroup (A × AddChar A ℂ)} {z : A × AddChar A ℂ} :
    z ∈ radical H ↔ z ∈ H ∧ ∀ w ∈ H, z.2 w.1 = w.2 z.1 := Iff.rfl

theorem radical_le (H : AddSubgroup (A × AddChar A ℂ)) : radical H ≤ H :=
  fun _ hz => hz.1

variable [Fintype A]

/-- Mean squared correlation of the translates, with normalized counting measure. -/
def radicalTheta (H : AddSubgroup (A × AddChar A ℂ)) (f g : A → ℂ) : ℝ :=
  𝔼 z : H, ‖𝔼 x, conj (z.val.2 x) * f (x + z.val.1) * conj (g x)‖ ^ 2

end Four
