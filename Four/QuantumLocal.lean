import Four.QuantumDef

/-! Local two-by-two block observables, expressed as phase-weighted
permutations of the local basis. -/
noncomputable section
namespace Four.Quantum
open scoped BigOperators ComplexConjugate Classical

variable {A : Type} [AddCommGroup A]

/-- The basis permutation of the block observable. -/
def step (u : A) (x : QLocal A) : QLocal A :=
  if x.1 then (false, x.2 + u) else (true, x.2 - u)

/-- Phase of the twisted translation on the upper right block. -/
def phase (b : Bi A) (α : A → ℂ) (u a : A) : ℂ := α u * e (b u a)

/-- The lower left block is the adjoint, so evaluate its phase at the
preimage under translation, then conjugate. -/
def weight (b : Bi A) (α : A → ℂ) (u : A) (x : QLocal A) : ℂ :=
  if x.1 then phase b α u x.2 else conj (phase b α u (x.2 - u))

def obs (b : Bi A) (α : A → ℂ) (u : A) : QMatrix A :=
  fun x y => if x = step u y then weight b α u y else 0

@[simp] theorem step_step (u : A) (x : QLocal A) : step u (step u x) = x := by
  obtain ⟨t,a⟩ := x
  cases t <;> simp [step]

@[simp] theorem weight_step (b : Bi A) (α : A → ℂ) (u : A) (x : QLocal A) :
    weight b α u (step u x) = conj (weight b α u x) := by
  obtain ⟨t,a⟩ := x
  cases t <;> simp [step, weight]

theorem norm_weight (b : Bi A) (α : A → ℂ) (hα : ∀ a, ‖α a‖ = 1)
    (u : A) (x : QLocal A) : ‖weight b α u x‖ = 1 := by
  obtain ⟨t,a⟩ := x
  cases t <;> simp [weight, phase, hα]

theorem conj_mul_of_norm {z : ℂ} (h : ‖z‖ = 1) : conj z * z = 1 := by
  rw [Complex.conj_mul', h]
  simp


theorem obs_binary [Fintype A] (b : Bi A) (α : A → ℂ) (hα : ∀ a, ‖α a‖ = 1)
    (u : A) : QBinary (obs b α u) := by
  constructor
  · intro x y
    by_cases h : x = step u y
    · subst x
      simp [obs]
    · have h' : y ≠ step u x := by
        intro he
        apply h
        rw [he, step_step]
      simp [obs, h, h']
  · intro x y
    rw [Fintype.sum_eq_single (step u y)]
    · by_cases h : x = y
      · subst x
        simpa [obs] using conj_mul_of_norm (norm_weight b α hα u y)
      · simp [obs, h]
    · intro z hz
      simp [obs, hz]

def measurements (b : Fin 4 → Bi A) (α : Fin 4 → A → ℂ) : QMeasurements A :=
  fun i u => obs (b i) (α i) u

def update (z : Fin 4 → A) (y : QBasis A) : QBasis A :=
  fun i => step (z i) (y i)

def amplitude (b : Fin 4 → Bi A) (α : Fin 4 → A → ℂ)
    (z : Fin 4 → A) (y : QBasis A) : ℂ :=
  ∏ i, weight (b i) (α i) (z i) (y i)

/-- In each column of the tensor product, only the updated row contributes. -/
theorem tensor_entry (b : Fin 4 → Bi A) (α : Fin 4 → A → ℂ)
    (z : Fin 4 → A) (x y : QBasis A) :
    (∏ i, measurements b α i (z i) (x i) (y i)) =
      if x = update z y then amplitude b α z y else 0 := by
  by_cases h : x = update z y
  · subst x
    simp [measurements, obs, update, amplitude]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ step (z i) (y i) := by
      by_contra! h'
      exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [measurements, obs, hi])

theorem correlation_eq [Fintype A] (ψ : QState A) (b : Fin 4 → Bi A) (α : Fin 4 → A → ℂ)
    (z : Fin 4 → A) :
    qCorrelation ψ (measurements b α) z =
      ∑ y, (conj (ψ (update z y)) * amplitude b α z y) * ψ y := by
  unfold qCorrelation
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro y
  rw [Fintype.sum_eq_single (update z y)]
  · rw [tensor_entry, ite_eq_left rfl, mul_assoc]
  · intro x hx
    rw [tensor_entry, ite_eq_right hx, zero_mul, mul_zero]

end Four.Quantum
