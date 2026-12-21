import Four.Base

/-! A coordinate model of the four-party tensor product. Each local basis is
`Bool × A`, of size `2 * Fintype.card A`. Matrix arguments are row, then column. -/
noncomputable section
namespace Four
open scoped BigOperators ComplexConjugate Classical

abbrev QLocal (A : Type) := Bool × A
abbrev QBasis (A : Type) := Fin 4 → QLocal A
abbrev QState (A : Type) := QBasis A → ℂ
abbrev QMatrix (A : Type) := QLocal A → QLocal A → ℂ
abbrev QMeasurements (A : Type) := Fin 4 → A → QMatrix A

variable {A : Type} [Fintype A]

theorem qLocal_card (A : Type) [Fintype A] :
    Fintype.card (QLocal A) = 2 * Fintype.card A := by
  simp [QLocal]

/-- The state vector has squared norm one. -/
def QNormalized (ψ : QState A) : Prop :=
  ∑ x, conj (ψ x) * ψ x = 1

/-- Hermitian matrix and square equal to the identity, in coordinates. -/
def QBinary (M : QMatrix A) : Prop :=
  (∀ x y, M x y = conj (M y x)) ∧
  ∀ x y, ∑ z, M x z * M z y = if x = y then 1 else 0

/-- Expectation of the tensor product of the four local observables on input z. -/
def qCorrelation (ψ : QState A) (M : QMeasurements A) (z : Fin 4 → A) : ℂ :=
  ∑ x, conj (ψ x) * ∑ y, (∏ i, M i (z i) (x i) (y i)) * ψ y

variable [AddCommGroup A]

/-- A normalized state and binary local measurements realize the target on every
promised input. No behavior outside the promise is required. -/
def Perfect (P : Fin 4 → A × A →+ A) (s : A × A → ℂ) : Prop :=
  ∃ (ψ : QState A) (M : QMeasurements A),
    QNormalized ψ ∧ (∀ i u, QBinary (M i u)) ∧
    ∀ v, qCorrelation ψ M (fun i => P i v) = s v

/-- A perfect realization whose output parity has zero expectation elsewhere. -/
def PerfectExt (P : Fin 4 → A × A →+ A) (s : A × A → ℂ) : Prop :=
  ∃ (ψ : QState A) (M : QMeasurements A),
    QNormalized ψ ∧ (∀ i u, QBinary (M i u)) ∧
    (∀ v, qCorrelation ψ M (fun i => P i v) = s v) ∧
    ∀ z, (∀ v, (fun i => P i v) ≠ z) → qCorrelation ψ M z = 0

theorem PerfectExt.perfect {P : Fin 4 → A × A →+ A} {s : A × A → ℂ}
    (h : PerfectExt P s) : Perfect P s := by
  obtain ⟨ψ, M, hψ, hM, hcorr, _⟩ := h
  exact ⟨ψ, M, hψ, hM, hcorr⟩

end Four
