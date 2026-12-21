import Four.QuantumLocal

/-! The two branches and all question tuples index orthogonal basis states.
The state is supported on exactly these columns of the tensor product. -/
noncomputable section
namespace Four.Quantum
open scoped BigOperators ComplexConjugate Classical

abbrev Label (A : Type) := Bool × A × A

variable {A : Type} [AddCommGroup A]

def ket (P : Fin 4 → A × A →+ A) (k : Label A) : QBasis A :=
  fun i => (k.1, P i k.2)

theorem ket_injective {P : Fin 4 → A × A →+ A} (hP : PairBij P) :
    Function.Injective (ket P) := by
  intro k l h
  have hfst := congrArg Prod.fst (congrFun h 0)
  have h0 := congrArg Prod.snd (congrFun h 0)
  have h1 := congrArg Prod.snd (congrFun h 1)
  apply Prod.ext
  · exact hfst
  · apply (hP 0 1 (by decide)).injective
    exact Prod.ext h0 h1

variable [Fintype A]

def factor (A : Type) [Fintype A] : ℂ :=
  (↑(Real.sqrt (Fintype.card (Label A) : ℝ)) : ℂ)⁻¹

def coeff (ρ : A × A → ℂ) (k : Label A) : ℂ :=
  factor A * conj (ρ k.2)

def state (P : Fin 4 → A × A →+ A) (ρ : A × A → ℂ) : QState A :=
  fun x => ∑ k, if ket P k = x then coeff ρ k else 0

theorem state_ket {P : Fin 4 → A × A →+ A} (hP : PairBij P)
    (ρ : A × A → ℂ) (k : Label A) : state P ρ (ket P k) = coeff ρ k := by
  unfold state
  rw [Fintype.sum_eq_single k]
  · simp
  · intro l hl
    exact ite_eq_right (fun he => hl (ket_injective hP he))

omit [AddCommGroup A] in
theorem factor_norm (A : Type) [Fintype A] :
    conj (factor A) * factor A = (Fintype.card (Label A) : ℂ)⁻¹ := by
  unfold factor
  rw [map_inv₀, Complex.conj_ofReal, ← pow_two, inv_pow, ← Complex.ofReal_pow,
      Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

omit [AddCommGroup A] in
theorem coeff_norm (ρ : A × A → ℂ) (hρ : ∀ v, ‖ρ v‖ = 1) (k : Label A) :
    conj (coeff ρ k) * coeff ρ k = (Fintype.card (Label A) : ℂ)⁻¹ := by
  unfold coeff
  rw [map_mul, mul_mul_mul_comm, factor_norm, conj_mul_of_norm (by simp [hρ]), mul_one]

theorem sum_state (P : Fin 4 → A × A →+ A) (ρ : A × A → ℂ) (F : QBasis A → ℂ) :
    ∑ x, F x * state P ρ x = ∑ k, F (ket P k) * coeff ρ k := by
  simp only [state, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro k
  exact Fintype.sum_ite_eq _ _

theorem normalized {P : Fin 4 → A × A →+ A} (hP : PairBij P)
    (ρ : A × A → ℂ) (hρ : ∀ v, ‖ρ v‖ = 1) : QNormalized (state P ρ) := by
  unfold QNormalized
  rw [sum_state P ρ (fun x => conj (state P ρ x))]
  simp only [state_ket hP, coeff_norm ρ hρ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem correlation_state (P : Fin 4 → A × A →+ A) (ρ : A × A → ℂ)
    (b : Fin 4 → Bi A) (α : Fin 4 → A → ℂ) (z : Fin 4 → A) :
    qCorrelation (state P ρ) (measurements b α) z =
      ∑ k, (conj (state P ρ (update z (ket P k))) *
            amplitude b α z (ket P k)) * coeff ρ k := by
  rw [correlation_eq]
  exact sum_state P ρ (fun y => conj (state P ρ (update z y)) * amplitude b α z y)

end Four.Quantum
