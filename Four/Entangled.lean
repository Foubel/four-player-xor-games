import Four.EntangledTensor
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Basic.Complex.BigOperators

/-! The finite-dimensional tensor-product bias is a supremum over all finite local
bases, normalized pure states, and local families of Hermitian involutions. -/

noncomputable section
namespace Four
open scoped BigOperators ComplexConjugate Classical
open Dimension

variable {A : Type} [AddCommGroup A] [Fintype A]
  {P : Fin 4 → A × A →+ A} {s : A × A → ℂ}

namespace Entangled
variable {D : Fin 4 → Type} [∀ i, Fintype (D i)]

/-- The signed mean, with uniform independent hidden inputs. -/
def value (P : Fin 4 → A × A →+ A) (s : A × A → ℂ)
    (ψ : (∀ i, D i) → ℂ) (M : Measurements A D) : ℝ :=
  𝔼 v, (s v * correlation ψ M (fun i => P i v)).re

/-- For real signs and binary observables the signed mean is already real. -/
theorem value_cast (P : Fin 4 → A × A →+ A) (hs : ∀ v, Sign (s v))
    (ψ : (∀ i, D i) → ℂ) (M : Measurements A D) (hM : ∀ i u, Binary (M i u)) :
    (value P s ψ M : ℂ) = 𝔼 v, s v * correlation ψ M (fun i => P i v) := by
  rw [value, Complex.ofReal_expect]
  refine Finset.expect_congr rfl fun v _ => Complex.conj_eq_iff_re.mp ?_
  rw [map_mul, correlation_real M hM]
  rcases hs v with h | h <;> simp [h]

theorem value_le_one (P : Fin 4 → A × A →+ A) (hs : ∀ v, Sign (s v))
    (ψ : (∀ i, D i) → ℂ) (hψ : Normalized ψ)
    (M : Measurements A D) (hM : ∀ i u, Binary (M i u)) :
    value P s ψ M ≤ 1 := by
  apply Finset.expect_le Finset.univ_nonempty
  intro v _
  refine (Complex.re_le_norm _).trans ?_
  have hu : ‖s v‖ = 1 := by rcases hs v with h | h <;> simp [h]
  rw [norm_mul, hu, one_mul]
  exact correlation_bound M hM _ ψ hψ

/-- All attainable signed biases. The four finite sets are chosen independently. -/
def values (P : Fin 4 → A × A →+ A) (s : A × A → ℂ) : Set ℝ :=
  {b | ∃ (D : Fin 4 → Type) (_ : ∀ i, Fintype (D i))
    (ψ : (∀ i, D i) → ℂ) (M : Measurements A D),
    Normalized ψ ∧ (∀ i u, Binary (M i u)) ∧ b = value P s ψ M}

omit [AddCommGroup A] in
/-- Specializing the local basis recovers the binary observables of Perfect. -/
theorem binary_of_qBinary {U : QMatrix A} (h : QBinary U) : Binary U := by
  refine ⟨h.1, fun x y => ?_⟩
  rw [h.2]
  by_cases he : x = y <;> simp [he]

/-- A deterministic constant strategy on four one-dimensional spaces. -/
theorem values_nonempty (P : Fin 4 → A × A →+ A) (s : A × A → ℂ) :
    (values P s).Nonempty := by
  let ψ : (Fin 4 → Unit) → ℂ := fun _ => 1
  let M : Measurements A (fun _ => Unit) := fun _ _ _ _ => 1
  refine ⟨_, fun _ => Unit, inferInstance, ψ, M, ?_, ?_, rfl⟩
  · simp [Normalized, ψ]
  · intro i u
    simp [Binary, M]

theorem upper (hs : ∀ v, Sign (s v)) : 1 ∈ upperBounds (values P s) := by
  rintro _ ⟨D, _, ψ, M, hψ, hM, rfl⟩
  exact value_le_one P hs ψ hψ M hM

end Entangled

/-- Supremal tensor bias β* over arbitrary finite local dimensions. -/
def entangledBias (P : Fin 4 → A × A →+ A) (s : A × A → ℂ) : ℝ :=
  sSup (Entangled.values P s)

theorem entangledBias_le_one (hs : ∀ v, Sign (s v)) : entangledBias P s ≤ 1 :=
  csSup_le (Entangled.values_nonempty P s) (fun _ hb => Entangled.upper hs hb)

/-- The particular local dimension in Perfect supplies an attaining witness. -/
theorem Perfect.attains_one (h : Perfect P s) (hs : ∀ v, Sign (s v)) :
    1 ∈ Entangled.values P s := by
  obtain ⟨ψ, M, hψ, hM, hc⟩ := h
  refine ⟨fun _ => QLocal A, inferInstance, ψ, M, hψ,
    fun i u => Entangled.binary_of_qBinary (hM i u), ?_⟩
  change 1 = 𝔼 v, (s v * qCorrelation ψ M (fun i => P i v)).re
  have he (v : A × A) : (s v * qCorrelation ψ M (fun i => P i v)).re = 1 := by
    rw [hc]
    rcases hs v with hv | hv <;> simp [hv]
  simp only [he, Fintype.expect_one]

theorem Perfect.entangled_eq_one (h : Perfect P s) (hs : ∀ v, Sign (s v)) :
    entangledBias P s = 1 :=
  le_antisymm (entangledBias_le_one hs)
    (le_csSup ⟨1, Entangled.upper hs⟩ (h.attains_one hs))

end Four

#print axioms Four.Entangled.norm_preserved
#print axioms Four.Entangled.value_cast
#print axioms Four.entangledBias_le_one
#print axioms Four.Perfect.entangled_eq_one
