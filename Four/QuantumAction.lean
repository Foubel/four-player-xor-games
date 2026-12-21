import Four.QuantumState

/-! The two translated branches have conjugate contributions. On the promise,
the cocycle gives the desired phase. Outside the promise, both translated
supports are orthogonal to the initial one. -/
noncomputable section
namespace Four.Quantum
open scoped BigOperators ComplexConjugate Classical

variable {A : Type} [AddCommGroup A]

def questions (P : Fin 4 → A × A →+ A) (v : A × A) : Fin 4 → A := fun i => P i v

theorem update_true (P : Fin 4 → A × A →+ A) (w v : A × A) :
    update (questions P w) (ket P (true, v)) = ket P (false, w + v) := by
  funext i
  simp [update, questions, ket, step, map_add, add_comm]

theorem update_twice (z : Fin 4 → A) (x : QBasis A) :
    update z (update z x) = x := by
  funext i
  exact step_step _ _

theorem amplitude_update (b : Fin 4 → Bi A) (α : Fin 4 → A → ℂ)
    (z : Fin 4 → A) (x : QBasis A) :
    amplitude b α z (update z x) = conj (amplitude b α z x) := by
  simp only [amplitude, update, weight_step, map_prod]

theorem prod_e {ι : Type} (s : Finset ι) (f : ι → Ang) :
    (∏ i ∈ s, e (f i)) = e (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, e_add, ih]

theorem amplitude_true (P : Fin 4 → A × A →+ A) (b : Fin 4 → Bi A)
    (α : Fin 4 → A → ℂ) (w v : A × A) :
    amplitude b α (questions P w) (ket P (true, v)) =
      (∏ i, α i (P i w)) * e (∑ i, b i (P i w) (P i v)) := by
  simp only [amplitude, questions, ket, weight, ite_true, phase]
  rw [Finset.prod_mul_distrib, prod_e]

theorem translated_disjoint (P : Fin 4 → A × A →+ A) (z : Fin 4 → A)
    (hz : ∀ v, questions P v ≠ z) (k l : Label A) :
    ket P l ≠ update z (ket P k) := by
  rintro h
  obtain ⟨t, v⟩ := k
  cases t
  · apply hz (v - l.2)
    funext i
    have hi := congrArg Prod.snd (congrFun h i)
    simp [ket, update, step] at hi
    simp [questions, map_sub, hi]
  · apply hz (l.2 - v)
    funext i
    have hi := congrArg Prod.snd (congrFun h i)
    simp [ket, update, step] at hi
    simp [questions, map_sub, hi]

variable [Fintype A]

theorem off_promise (P : Fin 4 → A × A →+ A) (ρ : A × A → ℂ)
    (b : Fin 4 → Bi A) (α : Fin 4 → A → ℂ)
    (z : Fin 4 → A) (hz : ∀ v, questions P v ≠ z) :
    qCorrelation (state P ρ) (measurements b α) z = 0 := by
  rw [correlation_state]
  apply Finset.sum_eq_zero
  intro k _
  have h : state P ρ (update z (ket P k)) = 0 := by
    unfold state
    exact Finset.sum_eq_zero fun l _ => ite_eq_right (translated_disjoint P z hz k l)
  rw [h, map_zero, zero_mul, zero_mul]

/-- Contribution of one column of the initial state. -/
def term (P : Fin 4 → A × A →+ A) (ρ : A × A → ℂ)
    (b : Fin 4 → Bi A) (α : Fin 4 → A → ℂ) (w : A × A) (k : Label A) : ℂ :=
  (conj (state P ρ (update (questions P w) (ket P k))) *
    amplitude b α (questions P w) (ket P k)) * coeff ρ k

theorem term_reverse {P : Fin 4 → A × A →+ A} (hP : PairBij P) (ρ : A × A → ℂ)
    (b : Fin 4 → Bi A) (α : Fin 4 → A → ℂ) (w v : A × A) :
    term P ρ b α w (false, w + v) = conj (term P ρ b α w (true, v)) := by
  unfold term
  rw [← update_true P w v, update_twice, amplitude_update, update_true P w v,
      state_ket hP, state_ket hP, map_mul, map_mul, Complex.conj_conj]
  ring

theorem term_true {P : Fin 4 → A × A →+ A} {s : A × A → ℂ}
    (hP : PairBij P) (b : Fin 4 → Bi A) (ρ : A × A → ℂ)
    (hρ : ∀ v, ‖ρ v‖ = 1)
    (hmul : ∀ v w, ρ v * ρ w = e (∑ i, b i (P i v) (P i w)) * ρ (v + w))
    (α : Fin 4 → A → ℂ) (hs : ∀ v, s v = ρ v * ∏ i, α i (P i v))
    (w v : A × A) :
    term P ρ b α w (true, v) = (Fintype.card (Label A) : ℂ)⁻¹ * s w := by
  unfold term
  rw [update_true, state_ket hP, amplitude_true]
  unfold coeff
  rw [map_mul, Complex.conj_conj]
  calc
    _ = (conj (factor A) * factor A) *
        ((e (∑ i, b i (P i w) (P i v)) * ρ (w + v)) * conj (ρ v)) *
        (∏ i, α i (P i w)) := by ring
    _ = _ := by
      rw [factor_norm, ← hmul, hs, mul_assoc (ρ w), mul_comm (ρ v),
          conj_mul_of_norm (hρ v), mul_one, mul_assoc]

end Four.Quantum
