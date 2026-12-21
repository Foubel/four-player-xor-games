import Four.Inverse
import Four.CSQuant
import Four.DecayThreshold
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exponential decay for arbitrary local contractions from the bound
for quadratic tests. All quantities are uniform in the group. -/

noncomputable section
namespace Four
open scoped BigOperators

/-- Exponent on the original correlation after the four replacements. -/
def decayPower : ℕ := (16 * invExponent) ^ 4

/-- Number of factors 1/2 in the constant after the four replacements. -/
def decayLoss : ℕ :=
  (52 + 155 * bsgExponent + invExponent) *
    (1 + (16 * invExponent) + (16 * invExponent) ^ 2 + (16 * invExponent) ^ 3)

def decayRate : ℝ := 1 / (768 * (decayPower : ℝ))
def decayCutoff : ℕ := 768 * decayLoss

theorem decayPower_pos : 0 < decayPower :=
  pow_pos (Nat.mul_pos (by decide) invExponent_pos) _

theorem decayRate_pos : 0 < decayRate := by
  have hp := decayPower_pos
  unfold decayRate
  positivity

private theorem absorb_loss {k n d : ℕ} {a : ℝ} (hn : 0 < n) (hd : 768 * k ≤ d)
    (ha : (1 / 2 : ℝ) ^ k * a ^ n < (2 : ℝ) ^ (-(d : ℝ) / 384)) :
    a ≤ (2 : ℝ) ^ (-(1 / (768 * (n : ℝ))) * d) := by
  have hd' : (768 : ℝ) * k ≤ d := by exact_mod_cast hd
  have hc : (2 : ℝ) ^ (-(d : ℝ) / 768) ≤ (1 / 2 : ℝ) ^ k := by
    calc
      _ ≤ (2 : ℝ) ^ (-(k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast, one_div]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have he : -(1 / (768 * (n : ℝ))) * d * n = -(d : ℝ) / 768 := by field_simp
  apply le_of_not_gt
  intro hlt
  have hp := pow_le_pow_left₀ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le hlt.le n
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), he] at hp
  apply ha.not_ge
  calc
    _ = (2 : ℝ) ^ (-(d : ℝ) / 768) * (2 : ℝ) ^ (-(d : ℝ) / 768) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    _ ≤ _ := mul_le_mul hc hp (Real.rpow_pos_of_pos (by norm_num) _).le (by positivity)

variable {A : Type} [AddCommGroup A] [Fintype A]
  {P : Fin 4 → A × A →+ A} {Q : A × A → Ang} {d : ℕ}

/-- An estimate against all quadratic tests implies exponential decay of the
bias against every tuple of complex contractions beyond a fixed cutoff. -/
theorem quadratic_decay (ht : ∀ x : A, (1024 : ℕ) • x = 0)
    (hP : PairBij P) (hQ : Quad Q)
    (h : ∀ R : Fin 4 → A → Ang, (∀ i, Quad (R i)) →
      ‖𝔼 v, e (Q v + ∑ j, R j (P j v))‖ < (2 : ℝ) ^ (-(d : ℝ) / 384))
    (hd : decayCutoff ≤ d) :
    BiasBound P (fun v => e (Q v)) ((2 : ℝ) ^ (-decayRate * d)) := by
  intro f hf
  by_cases ha : 0 < ‖𝔼 v, e (Q v) * ∏ j, f j (P j v)‖
  · obtain ⟨R, hR, hlow⟩ :=
      four_quad_replace hP hQ f hf invConstant_pos invExponent_pos (polynomial_U3 A ht) ha
    have hb := hlow.trans_lt (h R hR)
    rw [invConstant, ← pow_add, ← pow_mul] at hb
    exact absorb_loss decayPower_pos hd hb
  · exact (le_of_not_gt ha).trans (Real.rpow_pos_of_pos (by norm_num) _).le

/-- The uniform correlation threshold can be used without the explicit rate. -/
theorem qualitative_decay (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (G : Type) [AddCommGroup G] [Fintype G],
      (∀ x : G, (1024 : ℕ) • x = 0) →
      ∀ {P : Fin 4 → G × G →+ G} {Q : G × G → Ang}, PairBij P → Quad Q →
      (∀ R : Fin 4 → G → Ang, (∀ i, Quad (R i)) →
        ‖𝔼 v, e (Q v + ∑ j, R j (P j v))‖ < η) →
      BiasBound P (fun v => e (Q v)) ε :=
  qualitative_decay_of_uniform qualitative_U3 ε hε

end Four
