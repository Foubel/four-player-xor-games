import Four.QuantumDef

/-! From dichotomic observables to their projective measurements. We compute
Born probabilities as squared norms, including positivity, normalization and
the expectation of the product of the four observed signs. -/
noncomputable section
namespace Four.Quantum
open scoped BigOperators ComplexConjugate Classical

abbrev Outcome := Fin 4 → Bool

def bitSign (t : Bool) : ℂ := if t then 1 else -1

def parity (a : Outcome) : ℂ := ∏ i, bitSign (a i)

theorem bitSign_real (t : Bool) : conj (bitSign t) = bitSign t := by
  cases t <;> simp [bitSign]

theorem parity_sign (a : Outcome) : Sign (parity a) := by
  have h : parity a ^ 2 = 1 := by
    unfold parity
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one (fun i _ => by cases a i <;> simp [bitSign])
  exact sq_eq_one_iff.mp h

variable {A : Type}

/-- Matrix entries of the spectral projector for the outcome bit t. -/
def projector (M : QMatrix A) (t : Bool) (x y : QLocal A) : ℂ :=
  ((if x = y then 1 else 0) + bitSign t * M x y) / 2

theorem projector_total (M : QMatrix A) (x y : QLocal A) :
    ∑ t, projector M t x y = if x = y then 1 else 0 := by
  rw [Fintype.sum_bool]
  simp [projector, bitSign]
  ring

theorem projector_signed (M : QMatrix A) (x y : QLocal A) :
    ∑ t, bitSign t * projector M t x y = M x y := by
  rw [Fintype.sum_bool]
  simp [projector, bitSign]
  ring

def tensorProjector (M : QMeasurements A) (z : Fin 4 → A) (a : Outcome) (x y : QBasis A) : ℂ :=
  ∏ i, projector (M i (z i)) (a i) (x i) (y i)

theorem tensor_total (M : QMeasurements A) (z : Fin 4 → A) (x y : QBasis A) :
    ∑ a, tensorProjector M z a x y = if x = y then 1 else 0 := by
  unfold tensorProjector
  rw [← Fintype.prod_sum (κ := fun _ : Fin 4 => Bool)
    (fun i t => projector (M i (z i)) t (x i) (y i))]
  simp only [projector_total]
  by_cases h : x = y
  · subst x
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h'
      exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem tensor_signed (M : QMeasurements A) (z : Fin 4 → A) (x y : QBasis A) :
    ∑ a, parity a * tensorProjector M z a x y = ∏ i, M i (z i) (x i) (y i) := by
  simp only [parity, tensorProjector, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin 4 => Bool)
    (fun i t => bitSign t * projector (M i (z i)) t (x i) (y i))]
  simp only [projector_signed]

variable [Fintype A]

theorem projector_hermitian (M : QMatrix A) (hM : QBinary M)
    (t : Bool) (x y : QLocal A) :
    conj (projector M t x y) = projector M t y x := by
  unfold projector
  rw [map_div₀, map_add, map_mul, bitSign_real, ← hM.1 y x]
  simp [eq_comm, map_ofNat]

theorem projector_square (M : QMatrix A) (hM : QBinary M)
    (t : Bool) (x y : QLocal A) :
    ∑ r, projector M t x r * projector M t r y = projector M t x y := by
  have hexp (r : QLocal A) :
      projector M t x r * projector M t r y =
        (4 : ℂ)⁻¹ * (((if x = r then 1 else 0) * (if r = y then 1 else 0)) +
          bitSign t * ((if x = r then 1 else 0) * M r y) +
          bitSign t * (M x r * (if r = y then 1 else 0)) + M x r * M r y) := by
    unfold projector
    cases t
    · rw [show bitSign false = -1 from rfl]
      ring
    · rw [show bitSign true = 1 from rfl]
      ring
  simp only [hexp, ← Finset.mul_sum, Finset.sum_add_distrib, hM.2]
  simp [ite_mul, mul_ite, projector]
  ring

theorem tensor_square (M : QMeasurements A) (hM : ∀ i u, QBinary (M i u))
    (z : Fin 4 → A) (a : Outcome) (x y : QBasis A) :
    ∑ r, conj (tensorProjector M z a r x) * tensorProjector M z a r y =
      tensorProjector M z a x y := by
  simp only [tensorProjector, map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin 4 => QLocal A)
    (fun i t => conj (projector (M i (z i)) (a i) t (x i)) *
      projector (M i (z i)) (a i) t (y i))]
  simp only [projector_hermitian _ (hM _ _), projector_square _ (hM _ _)]

/-- The probability of a complete outcome tuple, computed by the Born rule. -/
def born (ψ : QState A) (M : QMeasurements A) (z : Fin 4 → A) (a : Outcome) : ℝ :=
  ∑ x, ‖∑ y, tensorProjector M z a x y * ψ y‖ ^ 2

theorem born_nonneg (ψ : QState A) (M : QMeasurements A) (z : Fin 4 → A) (a : Outcome) :
    0 ≤ born ψ M z a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem born_expansion (ψ : QState A) (M : QMeasurements A) (hM : ∀ i u, QBinary (M i u))
    (z : Fin 4 → A) (a : Outcome) :
    (born ψ M z a : ℂ) = ∑ x, conj (ψ x) * ∑ y, tensorProjector M z a x y * ψ y := by
  unfold born
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.conj_mul', map_sum,
    map_mul, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro x
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro y
  rw [← tensor_square M hM z a x y]
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Fintype.sum_congr
  intro r
  ring

theorem born_weight (ψ : QState A) (M : QMeasurements A) (hM : ∀ i u, QBinary (M i u))
    (z : Fin 4 → A) (W : Outcome → ℂ) :
    ∑ a, W a * (born ψ M z a : ℂ) =
      ∑ x, conj (ψ x) * ∑ y, (∑ a, W a * tensorProjector M z a x y) * ψ y := by
  simp only [born_expansion ψ M hM, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro x
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro y
  apply Fintype.sum_congr
  intro a
  ring

theorem born_total (ψ : QState A) (hψ : QNormalized ψ)
    (M : QMeasurements A) (hM : ∀ i u, QBinary (M i u)) (z : Fin 4 → A) :
    ∑ a, born ψ M z a = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_one]
  have h := born_weight ψ M hM z (fun _ => 1)
  simp only [one_mul, tensor_total, ite_mul, zero_mul, Fintype.sum_ite_eq] at h
  exact h.trans hψ

theorem born_signed (ψ : QState A) (M : QMeasurements A) (hM : ∀ i u, QBinary (M i u))
    (z : Fin 4 → A) :
    ∑ a, parity a * (born ψ M z a : ℂ) = qCorrelation ψ M z := by
  rw [born_weight ψ M hM z parity]
  simp only [tensor_signed, qCorrelation]

/-- Probability of disagreeing with a specified sign under an outcome law p. -/
def parityError (p : Outcome → ℝ) (s : ℂ) : ℝ :=
  ∑ a, if parity a = s then 0 else p a

theorem born_bias (ψ : QState A) (hψ : QNormalized ψ)
    (M : QMeasurements A) (hM : ∀ i u, QBinary (M i u))
    (z : Fin 4 → A) (s : ℂ) (hs : Sign s) :
    (parityError (born ψ M z) s : ℂ) = (1 - s * qCorrelation ψ M z) / 2 := by
  have ht : (1 : ℂ) = ∑ a, (born ψ M z a : ℂ) := by
    rw [← Complex.ofReal_sum, born_total ψ hψ M hM, Complex.ofReal_one]
  unfold parityError
  rw [Complex.ofReal_sum, ← born_signed ψ M hM z, ht, Finset.mul_sum,
    ← Finset.sum_sub_distrib, div_eq_mul_inv, Finset.sum_mul]
  apply Fintype.sum_congr
  intro a
  rcases hs with rfl | rfl <;> rcases parity_sign a with ha | ha <;>
    simp [ha, show (1 : ℂ) ≠ -1 by norm_num, show (-1 : ℂ) ≠ 1 by norm_num] <;> ring

/-- Exact correlation with a sign is exact success under the actual Born law. -/
theorem born_exact (ψ : QState A) (hψ : QNormalized ψ)
    (M : QMeasurements A) (hM : ∀ i u, QBinary (M i u))
    (z : Fin 4 → A) (s : ℂ) (hs : Sign s) (h : qCorrelation ψ M z = s) :
    parityError (born ψ M z) s = 0 := by
  apply Complex.ofReal_injective
  rw [born_bias ψ hψ M hM z s hs, h]
  rcases hs with rfl | rfl <;> simp

/-- The probability of a negative parity is (1 - correlation) / 2. -/
theorem born_negative (ψ : QState A) (hψ : QNormalized ψ)
    (M : QMeasurements A) (hM : ∀ i u, QBinary (M i u)) (z : Fin 4 → A) :
    ((∑ a, if parity a = -1 then born ψ M z a else 0 : ℝ) : ℂ) =
      (1 - qCorrelation ψ M z) / 2 := by
  have h := born_bias ψ hψ M hM z 1 (Or.inl rfl)
  rw [one_mul] at h
  rw [← h]
  congr 1
  unfold parityError
  apply Fintype.sum_congr
  intro a
  rcases parity_sign a with ha | ha <;> simp [ha, show (1 : ℂ) ≠ -1 by norm_num, show (-1 : ℂ) ≠ 1 by norm_num]

end Four.Quantum
