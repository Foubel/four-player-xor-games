import Four.InverseAll
import Four.Quantitative

/-! Numerical checks and the precise threshold used in the paper. -/
noncomputable section
namespace Four
open scoped BigOperators Classical

/-- All arithmetic in the large-size threshold and denominator is over ℕ. -/
theorem rate_numbers :
    bsgExponent = 7696581394474 ∧ invExponent = 954376092914828 ∧
    52 + 155 * bsgExponent = 1192970116143522 ∧ 16 * invExponent = 15270017486637248 ∧
    decayLoss = 7645760204489337592397526257399734825918013975710316812240920750 ∧
    decayCutoff = 5871943837047811270961300165682996346305034733345523311801027136000 ∧
    768 * decayPower = 41756045063451352427205071026407978301575346347339005761774354956288 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Eighth-moment threshold with the phase sign and the powers of the manuscript. -/
theorem inverse_paper {A : Type} [AddCommGroup A] [Fintype A]
    (m : ℕ) (hm : 1 ≤ m) (ht : ∀ x : A, (2 ^ m : ℕ) • x = 0)
    (f : A → ℂ) (δ : ℝ) (hf : ∀ x, ‖f x‖ ≤ 1) (hd : 0 < δ) (hu : δ ≤ u3 f) :
    let θ := δ / 2
    let ρ := θ * (θ ^ 4 / 2) ^ InverseAll.cover m
    ∃ Q : A → Ang, Quad Q ∧
      (θ * ρ) ^ (2 * m + 1) * ρ ^ m ≤ ‖𝔼 x : A, f x * e (-Q x)‖ := by
  obtain ⟨Q,hQ,h⟩ := InverseAll.moment m hm ht f δ hf hd hu
  rw [← InverseAll.loss] at h
  refine ⟨fun x => -Q x, hQ.neg, ?_⟩
  simp only [neg_neg]
  simp only [Inverse.density, mul_pow, pow_add, pow_mul, pow_one] at h ⊢
  convert h using 1
  ring

/-- A fully explicit positive rate beyond the cutoff, independently of
the compactness argument for the finitely many remaining chosen games. -/
theorem effective_rate :
    0 < decayRate ∧ ∀ d : ℕ, decayCutoff ≤ d → 0 < d → Even d →
      ∃ G : Instance d, PerfectExt (proj G.T) G.s ∧
        BiasBound (proj G.T) G.s ((2:ℝ)^(-decayRate * d)) := by
  refine ⟨decayRate_pos, fun d hcut hd he => ?_⟩
  obtain ⟨G,hG⟩ := realization d hd he
  exact ⟨G,hG.1,hG.large hcut⟩

end Four
