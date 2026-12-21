import Four.ThreeTensorAction

/-! Signed tensor bias over three arbitrary finite local bases. The
weights need not be uniform. The supremum is taken over all dimensions
and no fixed dimension is required along an approximating sequence. -/
noncomputable section
namespace Four.Three.Tensor
open scoped BigOperators ComplexConjugate Classical
open Four.Entangled (Binary)
open Four.Dimension (Normalized)

variable {E X Y Z : Type} [Fintype E]
  {a : E → X} {b : E → Y} {c : E → Z} {s : E → ℂ} {p : E → ℝ}

section Coordinates
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem correlation_real (ψ : I × J × K → ℂ) {A : Mat I} {B : Mat J} {C : Mat K}
    (hA : Binary A) (hB : Binary B) (hC : Binary C) :
    conj (correlation ψ A B C) = correlation ψ A B C := by
  rw [correlation_eq, inner_conj_symm, act_hermitian (kron_binary hA hB hC)]

theorem correlation_bound {ψ : I × J × K → ℂ} (hψ : Normalized ψ)
    {A : Mat I} {B : Mat J} {C : Mat K} (hA : Binary A) (hB : Binary B) (hC : Binary C) :
    ‖correlation ψ A B C‖ ≤ 1 := by
  rw [correlation_eq]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [act_norm (kron_binary hA hB hC), vec_norm hψ, one_mul]

def value (a : E → X) (b : E → Y) (c : E → Z) (s : E → ℂ) (p : E → ℝ)
    (ψ : I × J × K → ℂ) (A : X → Mat I) (B : Y → Mat J) (C : Z → Mat K) : ℝ :=
  ∑ i, p i * (s i * correlation ψ (A (a i)) (B (b i)) (C (c i))).re

variable {ψ : I × J × K → ℂ} {A : X → Mat I} {B : Y → Mat J} {C : Z → Mat K}

theorem value_cast (a : E → X) (b : E → Y) (c : E → Z) (p : E → ℝ)
    (hs : ∀ i, Sign (s i)) (ψ : I × J × K → ℂ)
    (hA : ∀ x, Binary (A x)) (hB : ∀ y, Binary (B y)) (hC : ∀ z, Binary (C z)) :
    (value a b c s p ψ A B C : ℂ) =
      ∑ i, (p i : ℂ) * (s i * correlation ψ (A (a i)) (B (b i)) (C (c i))) := by
  rw [value, Complex.ofReal_sum]
  apply Fintype.sum_congr
  intro i
  rw [Complex.ofReal_mul]
  apply congrArg ((p i : ℂ) * ·)
  apply Complex.conj_eq_iff_re.mp
  rw [map_mul, correlation_real ψ (hA _) (hB _) (hC _)]
  rcases hs i with hi | hi <;> simp [hi]

/-- At uniform weights this is precisely the finite-mean convention. -/
theorem value_uniform (a : E → X) (b : E → Y) (c : E → Z) (s : E → ℂ)
    (ψ : I × J × K → ℂ) (A : X → Mat I) (B : Y → Mat J) (C : Z → Mat K) :
    value a b c s (fun _ => (Fintype.card E : ℝ)⁻¹) ψ A B C =
      𝔼 i, (s i * correlation ψ (A (a i)) (B (b i)) (C (c i))).re := by
  rw [value, ← Finset.mul_sum, Fintype.expect_eq_sum_div_card, div_eq_mul_inv, mul_comm]

theorem value_le_one (a : E → X) (b : E → Y) (c : E → Z)
    (hp : ∀ i, 0 ≤ p i) (hmass : ∑ i, p i = 1) (hs : ∀ i, Sign (s i))
    (hψ : Normalized ψ) (hA : ∀ x, Binary (A x)) (hB : ∀ y, Binary (B y))
    (hC : ∀ z, Binary (C z)) : value a b c s p ψ A B C ≤ 1 := by
  refine le_trans ?_ hmass.le
  apply Finset.sum_le_sum
  intro i _
  refine mul_le_of_le_one_right (hp i) ((Complex.re_le_norm _).trans ?_)
  have hn : ‖s i‖ = 1 := by rcases hs i with hi | hi <;> simp [hi]
  rw [norm_mul, hn, one_mul]
  exact correlation_bound hψ (hA _) (hB _) (hC _)

/-- Conversion of the signed mean to the success criterion of the
commuting-operator theorem. The equality holds for the same state. -/
theorem mean_win (a : E → X) (b : E → Y) (c : E → Z) (s : E → ℂ)
    (hmass : ∑ i, p i = 1) (hψ : Normalized ψ) (hA : ∀ x, Binary (A x))
    (hB : ∀ y, Binary (B y)) (hC : ∀ z, Binary (C z)) :
    ∑ i, p i * (strategy hψ hA hB hC).win a b c s i =
      (1 + value a b c s p ψ A B C) / 2 := by
  conv_rhs => lhs; lhs; rw [← hmass]
  rw [value, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Fintype.sum_congr
  intro i
  rw [Three.Strategy.win, strategy_correlation hψ hA hB hC a b c i]
  ring

end Coordinates

/-- All attainable signed biases in the finite tensor-product model. -/
def values (a : E → X) (b : E → Y) (c : E → Z) (s : E → ℂ) (p : E → ℝ) : Set ℝ :=
  {t | ∃ (I J K : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype K)
    (ψ : I × J × K → ℂ) (A : X → Mat I) (B : Y → Mat J) (C : Z → Mat K),
    Normalized ψ ∧ (∀ x, Binary (A x)) ∧ (∀ y, Binary (B y)) ∧ (∀ z, Binary (C z)) ∧
    t = value a b c s p ψ A B C}

def entangledBias (a : E → X) (b : E → Y) (c : E → Z) (s : E → ℂ) (p : E → ℝ) : ℝ :=
  sSup (values a b c s p)

/-- A different finite tensor strategy may be chosen at every tolerance. -/
def SupOne (a : E → X) (b : E → Y) (c : E → Z) (s : E → ℂ) (p : E → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ t ∈ values a b c s p, 1 - ε ≤ t

theorem values_nonempty (a : E → X) (b : E → Y) (c : E → Z) (s : E → ℂ) (p : E → ℝ) :
    (values a b c s p).Nonempty := by
  refine ⟨_, Unit, Unit, Unit, inferInstance, inferInstance, inferInstance,
    fun _ => 1, fun _ => ident, fun _ => ident, fun _ => ident, ?_, fun _ => ident_binary,
    fun _ => ident_binary, fun _ => ident_binary, rfl⟩
  simp [Normalized]

theorem upper (a : E → X) (b : E → Y) (c : E → Z)
    (hp : ∀ i, 0 ≤ p i) (hmass : ∑ i, p i = 1) (hs : ∀ i, Sign (s i)) :
    1 ∈ upperBounds (values a b c s p) := by
  rintro _ ⟨I,J,K,fi,fj,fk,ψ,A,B,C,hψ,hA,hB,hC,rfl⟩
  exact value_le_one a b c hp hmass hs hψ hA hB hC

theorem entangledBias_le_one (a : E → X) (b : E → Y) (c : E → Z)
    (hp : ∀ i, 0 ≤ p i) (hmass : ∑ i, p i = 1) (hs : ∀ i, Sign (s i)) :
    entangledBias a b c s p ≤ 1 :=
  csSup_le (values_nonempty a b c s p) (upper a b c hp hmass hs)

theorem SupOne.of_eq_one (h : entangledBias a b c s p = 1) : SupOne a b c s p := by
  intro ε hε
  obtain ⟨t, ht, hg⟩ := exists_lt_of_lt_csSup (values_nonempty a b c s p)
    (show 1 - ε < entangledBias a b c s p by rw [h]; exact sub_lt_self _ hε)
  exact ⟨t, ht, hg.le⟩

theorem supOne_iff (hp : ∀ i, 0 ≤ p i) (hmass : ∑ i, p i = 1) (hs : ∀ i, Sign (s i)) :
    SupOne a b c s p ↔ entangledBias a b c s p = 1 := by
  refine ⟨fun h => le_antisymm (entangledBias_le_one a b c hp hmass hs) ?_, SupOne.of_eq_one⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨t,ht,he⟩ := h ε hε
  exact sub_le_iff_le_add.mp (he.trans (le_csSup ⟨1, upper a b c hp hmass hs⟩ ht))

theorem SupOne.commuting (h : SupOne a b c s p) (hmass : ∑ i, p i = 1) :
    Three.SupOne a b c s p := by
  intro δ hδ
  obtain ⟨t, ⟨I,J,K,fi,fj,fk,ψ,A,B,C,hψ,hA,hB,hC,rfl⟩, ht⟩ := h δ hδ
  refine ⟨Space (I × J × K), inferInstance, inferInstance, strategy hψ hA hB hC, ?_⟩
  rw [mean_win a b c s hmass hψ hA hB hC]
  linarith only [ht, hδ]

end Four.Three.Tensor
