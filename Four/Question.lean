import Four.Communication
import Four.Entangled
import Four.Fingerprint
import Four.ThreeBit
import Four.TwoCopies

/-! The original question as a single statement about an infinite sequence.
Both biases are signed suprema. All games are defined on finite groups, and
all tools for the qualitative and quantitative proofs have separate statements. -/
noncomputable section
namespace Four
open scoped BigOperators Classical

section Bias
variable {A : Type} [AddCommGroup A] [Fintype A]
  {P : Fin 4 → A × A →+ A} {s : A × A → ℂ} {b : ℝ}

/-- The signed mean payoffs of deterministic local binary strategies. -/
def classicalValues (P : Fin 4 → A × A →+ A) (s : A × A → ℂ) : Set ℝ :=
  {v | ∃ f : Fin 4 → A → ℂ, (∀ i x, Sign (f i x)) ∧
        v = (𝔼 a, s a * ∏ i : Fin 4, f i (P i a)).re}

def classicalBias (P : Fin 4 → A × A →+ A) (s : A × A → ℂ) : ℝ :=
  sSup (classicalValues P s)

theorem classicalValues_nonneg (P : Fin 4 → A × A →+ A) (s : A × A → ℂ) :
    ∃ r ∈ classicalValues P s, 0 ≤ r := by
  by_cases h : 0 ≤ (𝔼 v, s v).re
  · exact ⟨_,⟨fun _ _ => 1, fun _ _ => Or.inl rfl, by simp⟩,h⟩
  · have hn := neg_nonneg.mpr (le_of_not_ge h)
    refine ⟨_,⟨fun i _ => if i = 0 then -1 else 1, ?_, ?_⟩, hn⟩
    · intro i x
      by_cases hi : i = 0 <;> simp [hi, Sign]
    · simp

theorem BiasBound.upper (h : BiasBound P s b) : b ∈ upperBounds (classicalValues P s) := by
  rintro _ ⟨f,hf,rfl⟩
  apply le_trans (Complex.re_le_norm _)
  apply h
  intro i x
  rcases hf i x with h'|h' <;> simp [h']

theorem BiasBound.classical (h : BiasBound P s b) :
    0 ≤ classicalBias P s ∧ classicalBias P s ≤ b := by
  obtain ⟨r,hr,h0⟩ := classicalValues_nonneg P s
  exact ⟨h0.trans (le_csSup ⟨b,h.upper⟩ hr), csSup_le ⟨r,hr⟩ h.upper⟩

end Bias

/-- All conclusions refer to the same game at each size. -/
def Separation {d : ℕ} (G : Instance d) (c : ℝ) : Prop :=
  entangledBias (proj G.T) G.s = 1 ∧
  0 ≤ classicalBias (proj G.T) G.s ∧
  classicalBias (proj G.T) G.s ≤ (2:ℝ)^(-c * d) ∧
  BiasBound (proj G.T) G.s ((2:ℝ)^(-c * d)) ∧
  PerfectExt (proj G.T) G.s ∧ ThreeBit (proj G.T) G.s ∧ SixBit (proj G.T) G.s ∧
  TensorSixBit (proj G.T) G.s ∧ TwentySevenBit (proj G.T) G.s ∧ ClassicalCost G c

theorem separation : ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 0 < d → Even d →
    ∃ G : Instance d, Separation G c := by
  obtain ⟨c,hc,h⟩ := communication
  refine ⟨c,hc,fun d hd he => ?_⟩
  obtain ⟨G,hB,hext,h6,hcost⟩ := h d hd he
  exact ⟨G, G.perfect.entangled_eq_one G.sign, hB.classical.1, hB.classical.2,
    hB, hext, hext.three_bits G.pairs G.sign, h6, h6.tensor, G.twenty_seven_bits, hcost⟩

open Filter Topology

/-- Bannink, Briët, Buhrman, Labib and Lee, Question 1.1.
A single sequence of four-player XOR games has finite-dimensional entangled
bias one and classical bias tending to zero. -/
theorem question_1_1 :
    ∃ G : ∀ n : ℕ, Instance (2 * (n + 1)),
      (∀ n, entangledBias (proj (G n).T) (G n).s = 1) ∧
      Tendsto (fun n => classicalBias (proj (G n).T) (G n).s) atTop (𝓝 0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ n, Separation (G n) c := by
  obtain ⟨c,hc,h⟩ := separation
  have hex : ∀ n : ℕ, ∃ G : Instance (2 * (n + 1)), Separation G c :=
    fun n => h _ (by omega) (even_two_mul _)
  choose G hG using hex
  refine ⟨G, fun n => (hG n).1, ?_, c, hc, hG⟩
  apply Metric.tendsto_nhds.2
  intro ε hε
  have ht : 0 < c * Real.log 2 := mul_pos hc (Real.log_pos (by norm_num))
  obtain ⟨N,hN⟩ := exists_nat_gt (-Real.log ε / (c * Real.log 2))
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hG n).2.1]
  refine lt_of_le_of_lt (hG n).2.2.1 ?_
  rw [Real.rpow_lt_iff_lt_log (by norm_num) hε]
  have h' := (div_lt_iff₀ ht).mp (hN.trans_le
    (Nat.cast_le.mpr (show N ≤ 2 * (n+1) by omega)))
  linarith

end Four
