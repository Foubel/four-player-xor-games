import Four.CertificateDef

/-! Order constraints, triangular particular solution, and a positive control
obtained by replacing the three special coupling matrices by identities. -/

namespace Four.Certificate
open Matrix

/-- Both orders must annihilate each entry of the form. -/
def Compatible (C : Mat) : Prop :=
  ∀ a b, (ord a : R) * C a b = 0 ∧ (ord b : R) * C a b = 0

/-- A matrix respects the cyclic orders if r_a divides t_ab r_b, equivalently
if q_a t_ab r_b vanishes modulo 1024. -/
def Preserves (t : Mat) : Prop :=
  ∀ a b, (weight a : R) * t a b * (ord b : R) = 0

theorem ord_weight : ∀ a : I, 0 < ord a ∧ ord a * weight a = 1024 := by decide +kernel

theorem T_preserves (special : Bool) : Preserves (T special) := by
  cases special <;> unfold Preserves <;> decide +kernel

theorem C₀_compatible : Compatible C₀ := by unfold Compatible; decide +kernel
theorem C₀_skew : C₀ - C₀ᵀ = Ω := by decide +kernel

theorem D₀_preserves : Preserves D₀ := by unfold Preserves; decide +kernel
theorem D₀_commutes : D₀ * T false = T false * D₀ := by
  ext i j
  rw [D₀, diagonal_mul, mul_diagonal]
  exact (show ∀ a b : I, keep a * T false a b = T false a b * keep b from by decide +kernel) i j

theorem D₀_form : D₀ᵀ * Ω = C₀ := by
  ext i j
  rw [D₀, diagonal_transpose, diagonal_mul]
  have h : ∀ a b : I, (keep a * Ω a b == C₀ a b) = true := by decide +kernel
  exact eq_of_beq (h i j)

theorem D₀_split : D₀ᵀ * Ω + Ω * D₀ = Ω := by
  have h : Ω * D₀ = -C₀ᵀ := by
    ext i j
    rw [D₀, mul_diagonal, neg_apply, transpose_apply]
    have hx : ∀ a b : I, (Ω a b * keep b == -C₀ b a) = true := by decide +kernel
    exact eq_of_beq (hx i j)
  rw [D₀_form, h, ← sub_eq_add_neg, C₀_skew]

/-- Every entry of the defect vanishes in the all-identity control. -/
theorem control_defect : F (T false) C₀ = 0 := by decide +kernel

end Four.Certificate
