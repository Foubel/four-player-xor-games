import Four.DimensionPure

/-! Four independent finite local bases. Tensor products of binary observables
preserve the squared norm and have real expectation in the unit interval [-1,1]. -/

noncomputable section
namespace Four.Entangled
open scoped BigOperators ComplexConjugate Classical
open Dimension

/-- A local binary observable, in row-column coordinates. -/
def Binary {X : Type} [Fintype X] (U : X → X → ℂ) : Prop :=
  (∀ x y, U x y = conj (U y x)) ∧
  ∀ x y, ∑ z, U x z * U z y = if x = y then 1 else 0

variable {A : Type} {D : Fin 4 → Type} [∀ i, Fintype (D i)]
  (M : Measurements A D) (hM : ∀ i u, Binary (M i u)) (z : Fin 4 → A)

def tensor (x y : ∀ i, D i) : ℂ := ∏ i, M i (z i) (x i) (y i)

include hM in
theorem hermitian (x y : ∀ i, D i) : conj (tensor M z x y) = tensor M z y x := by
  rw [tensor, map_prod, tensor]
  exact Finset.prod_congr rfl fun i _ => ((hM i (z i)).1 (y i) (x i)).symm

include hM in
theorem columns (x y : ∀ i, D i) :
    ∑ r, conj (tensor M z r x) * tensor M z r y = if x = y then 1 else 0 := by
  have he (i : Fin 4) :
      ∑ t, conj (M i (z i) t (x i)) * M i (z i) t (y i) =
        if x i = y i then 1 else 0 := by
    simp only [← (hM i (z i)).1 (x i), (hM i (z i)).2]
  simp only [tensor, map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := D)
    (fun i t => conj (M i (z i) t (x i)) * M i (z i) t (y i))]
  simp only [he]
  by_cases h : x = y
  · subst x; simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h'
      exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

def act (ψ : (∀ i, D i) → ℂ) (x : ∀ i, D i) : ℂ := ∑ y, tensor M z x y * ψ y

variable (ψ : (∀ i, D i) → ℂ)

include hM in
theorem norm_preserved :
    ∑ r, conj (act M z ψ r) * act M z ψ r = ∑ x, conj (ψ x) * ψ x := by
  calc
    _ = ∑ x, conj (ψ x) * ∑ y,
        (∑ r, conj (tensor M z r x) * tensor M z r y) * ψ y := by
      simp only [act, map_sum, map_mul, Finset.sum_mul]
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Fintype.sum_congr
      intro x
      rw [Finset.sum_comm]
      apply Fintype.sum_congr
      intro y
      apply Fintype.sum_congr
      intro r
      ring
    _ = _ := by
      simp only [columns M hM, ite_mul, zero_mul, Fintype.sum_ite_eq, one_mul]

include hM in
theorem correlation_real : conj (correlation ψ M z) = correlation ψ M z := by
  change conj (∑ x, conj (ψ x) * ∑ y, tensor M z x y * ψ y) =
    ∑ x, conj (ψ x) * ∑ y, tensor M z x y * ψ y
  simp only [map_sum, map_mul, starRingEnd_self_apply, hermitian M hM, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

include hM in
theorem correlation_bound (hψ : Normalized ψ) : ‖correlation ψ M z‖ ≤ 1 := by
  have hu : Normalized (act M z ψ) := (norm_preserved M hM z ψ).trans hψ
  change ‖∑ x, conj (ψ x) * act M z ψ x‖ ≤ 1
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_conj]
  apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    zero_le_one).mp
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => ‖ψ x‖)
    (fun x => ‖act M z ψ x‖)).trans ?_
  rw [norm_sq_sum hψ, norm_sq_sum hu, one_mul, one_pow]

end Four.Entangled
