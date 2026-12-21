import Four.QuantumAction

/-! A perfect, finite-dimensional four-party strategy from a twisted phase.
The same strategy has exactly zero parity expectation outside the promise. -/
noncomputable section
namespace Four
open scoped BigOperators ComplexConjugate Classical

variable {A : Type} [AddCommGroup A] [Fintype A]
  {P : Fin 4 → A × A →+ A} {s : A × A → ℂ}

namespace Quantum

theorem on_promise (hP : PairBij P) (b : Fin 4 → Bi A) (ρ : A × A → ℂ)
    (hρ : ∀ v, ‖ρ v‖ = 1)
    (hmul : ∀ v w, ρ v * ρ w = e (∑ i, b i (P i v) (P i w)) * ρ (v + w))
    (α : Fin 4 → A → ℂ) (hs : ∀ v, s v = ρ v * ∏ i, α i (P i v))
    (hsgn : ∀ v, Sign (s v)) (w : A × A) :
    qCorrelation (state P ρ) (measurements b α) (questions P w) = s w := by
  rw [correlation_state]
  change ∑ k, term P ρ b α w k = s w
  have ht (k : Label A) :
      term P ρ b α w k = (Fintype.card (Label A) : ℂ)⁻¹ * s w := by
    obtain ⟨t, v⟩ := k
    cases t
    · have he : w + (v - w) = v := by abel
      rw [← he, term_reverse hP, term_true hP b ρ hρ hmul α hs,
          map_mul, map_inv₀, Complex.conj_natCast]
      rcases hsgn w with h | h <;> simp [h]
    · exact term_true hP b ρ hρ hmul α hs w v
  simp only [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

end Quantum

/-- A binary realization with zero correlation on every input off the promise. -/
theorem quantum_perfect_ext (hP : PairBij P) (b : Fin 4 → Bi A) (ρ : A × A → ℂ)
    (hρ : ∀ v, ‖ρ v‖ = 1)
    (hmul : ∀ v w, ρ v * ρ w = e (∑ i, b i (P i v) (P i w)) * ρ (v + w))
    (α : Fin 4 → A → ℂ) (hα : ∀ i u, ‖α i u‖ = 1)
    (hs : ∀ v, s v = ρ v * ∏ i, α i (P i v)) (hsgn : ∀ v, Sign (s v)) :
    PerfectExt P s := by
  refine ⟨Quantum.state P ρ, Quantum.measurements b α,
    Quantum.normalized hP ρ hρ, ?_, ?_, ?_⟩
  · intro i u
    exact Quantum.obs_binary (b i) (α i) (hα i) u
  · exact Quantum.on_promise hP b ρ hρ hmul α hs hsgn
  · exact Quantum.off_promise P ρ b α

/-- Exact success on all promised questions with local basis `Bool × A`. -/
theorem quantum_perfect (hP : PairBij P) (b : Fin 4 → Bi A) (ρ : A × A → ℂ)
    (hρ : ∀ v, ‖ρ v‖ = 1)
    (hmul : ∀ v w, ρ v * ρ w = e (∑ i, b i (P i v) (P i w)) * ρ (v + w))
    (α : Fin 4 → A → ℂ) (hα : ∀ i u, ‖α i u‖ = 1)
    (hs : ∀ v, s v = ρ v * ∏ i, α i (P i v)) (hsgn : ∀ v, Sign (s v)) :
    Perfect P s :=
  (quantum_perfect_ext hP b ρ hρ hmul α hα hs hsgn).perfect

end Four
