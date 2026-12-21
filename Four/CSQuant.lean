import Four.CSReplace

/-! Quantitative form of the fourfold replacement. -/
noncomputable section
namespace Four
open scoped BigOperators ComplexConjugate
variable {A : Type} [AddCommGroup A] [Fintype A]
  {P : Fin 4 → A × A →+ A} {Q : A × A → Ang}

lemma CS.polyGain {c : ℝ} {p : ℕ} (hinv : invU3 A c p) :
    CS.Gain A (fun t ↦ c * (1 / 2) ^ p * t ^ (16 * p)) := by
  intro t ht ht1 h hh hu
  have htδ : 1 / 2 * t ^ 16 ≤ 1 / 2 :=
    mul_le_of_le_one_right (by norm_num) (pow_le_one₀ ht.le ht1)
  obtain ⟨S,hS,hb⟩ := hinv h _ hh (by positivity) htδ hu
  refine ⟨S,hS,?_⟩
  rw [mul_pow, ← mul_assoc, ← pow_mul] at hb
  exact hb

lemma CS.fourPowers (a b : ℝ) (q : ℕ) :
    b * (b * (b * (b * a ^ q) ^ q) ^ q) ^ q =
      b ^ (1 + q + q ^ 2 + q ^ 3) * a ^ (q ^ 4) := by
  rw [show q ^ 2 = q * q by ring, show q ^ 3 = q * q * q by ring,
      show q ^ 4 = q * q * q * q by ring]
  simp only [pow_add, pow_mul, mul_pow, pow_one]
  ring

/-- (18), in terms of a polynomial inverse theorem for the eighth moment. -/
theorem four_quad_replace (hP : PairBij P) (hQ : Quad Q)
    (f : Fin 4 → A → ℂ) (hf : ∀ i x, ‖f i x‖ ≤ 1)
    {c : ℝ} {p : ℕ} (hc : 0 < c) (_hp : 0 < p) (hinv : invU3 A c p)
    (ha : 0 < ‖𝔼 v, e (Q v) * ∏ j, f j (P j v)‖) :
    ∃ R : Fin 4 → A → Ang, (∀ i, Quad (R i)) ∧
      (c * (1/2)^p)^(1 + (16*p) + (16*p)^2 + (16*p)^3) *
        ‖𝔼 v, e (Q v) * ∏ j, f j (P j v)‖ ^ ((16*p)^4) ≤
          ‖𝔼 v, e (Q v + ∑ j, R j (P j v))‖ := by
  have hp (t : ℝ) (ht : 0 < t) : 0 < c * (1/2)^p * t ^ (16*p) := by positivity
  obtain ⟨R,hR,hb⟩ := four_quad_replace_gain hP hQ f hf hp (CS.polyGain hinv) ha le_rfl
  refine ⟨R,hR,?_⟩
  rw [← CS.fourPowers]
  exact hb

end Four
