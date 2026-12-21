import Four.QuantumBorn

/-! Four-outcome projective measurements on the two local copies.
Each player receives one question and measures both copies in that basis. -/

noncomputable section
namespace Four.TwoCopies
open scoped BigOperators ComplexConjugate Classical
open Quantum

abbrev Local (A : Type) := QLocal A × QLocal A
abbrev Bits := Bool × Bool
abbrev Joint := Fin 4 → Bits
abbrev Basis (A : Type) := Fin 4 → Local A

theorem local_card (A : Type) [Fintype A] :
    Fintype.card (Local A) = (2 * Fintype.card A) ^ 2 := by
  rw [Fintype.card_prod, qLocal_card, sq]

variable {A : Type}

/-- Matrix entries of the local spectral projectors on the two tensor factors. -/
def localProjector (U : QMatrix A) (a : Bits) (x y : Local A) : ℂ :=
  projector U a.1 x.1 y.1 * projector U a.2 x.2 y.2

theorem sum_pair {X R : Type} [Fintype X] [Semiring R] (f g : X → R) :
    ∑ p : X × X, f p.1 * g p.2 = (∑ x, f x) * ∑ y, g y := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Finset.mul_sum]

variable [Fintype A]

/-- The projectors are Hermitian, resolve the identity, and satisfy the
projection and orthogonality identities for each pair of outcomes. -/
def Projective (F : Bits → Local A → Local A → ℂ) : Prop :=
  (∀ a x y, conj (F a x y) = F a y x) ∧
  (∀ x y, ∑ a, F a x y = if x = y then 1 else 0) ∧
  ∀ a b x y, ∑ r, F a x r * F b r y = if a = b then F a x y else 0

private theorem binary_product (U : QMatrix A) (hU : QBinary U)
    (a b : Bool) (x y : QLocal A) :
    ∑ r, projector U a x r * projector U b r y =
      if a = b then projector U a x y else 0 := by
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl, projector_square U hU]
  · have h (r : QLocal A) : projector U b r y =
        (if r = y then 1 else 0) - projector U a r y := by
      apply eq_sub_of_add_eq
      have ht := projector_total U r y
      rw [Fintype.sum_bool] at ht
      cases a <;> cases b <;> first | contradiction | exact ht | exact (add_comm _ _).trans ht
    simp only [h, mul_sub, Finset.sum_sub_distrib, projector_square U hU, ite_eq_right hab]
    simp [mul_ite]

theorem local_projective (U : QMatrix A) (hU : QBinary U) :
    Projective (localProjector U) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a x y
    simp only [localProjector, map_mul, projector_hermitian U hU]
  · intro x y
    unfold localProjector
    rw [sum_pair (fun t => projector U t x.1 y.1) (fun t => projector U t x.2 y.2),
      projector_total, projector_total]
    by_cases h : x.1 = y.1 <;> by_cases k : x.2 = y.2 <;> simp [Prod.ext_iff, h, k]
  · intro a b x y
    have e (r : Local A) :
        localProjector U a x r * localProjector U b r y =
          (projector U a.1 x.1 r.1 * projector U b.1 r.1 y.1) *
          (projector U a.2 x.2 r.2 * projector U b.2 r.2 y.2) :=
      mul_mul_mul_comm _ _ _ _
    simp only [e]
    rw [sum_pair (fun r => projector U a.1 x.1 r * projector U b.1 r y.1)
      (fun r => projector U a.2 x.2 r * projector U b.2 r y.2),
      binary_product U hU, binary_product U hU]
    by_cases h : a.1 = b.1 <;> by_cases k : a.2 = b.2 <;>
      simp [Prod.ext_iff, h, k, localProjector]

end Four.TwoCopies
