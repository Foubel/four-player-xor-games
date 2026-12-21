import Four.BSG
import Mathlib.Tactic.Ring

/-! Explicit polynomial losses, keeping the large exponent symbolic in all
algebraic manipulations. Here δ is a threshold for the eighth moment. -/

noncomputable section
namespace Four

def invConstant : ℝ := (1 / 2 : ℝ) ^ (52 + 155 * bsgExponent)
def invExponent : ℕ := 52 + 124 * bsgExponent

theorem invConstant_pos : 0 < invConstant :=
  pow_pos (by norm_num : (0 : ℝ) < 1 / 2) _

theorem invExponent_pos : 0 < invExponent :=
  Nat.add_pos_left (show 0 < 52 by decide) _

theorem invExponent_eq : invExponent = 954376092914828 := by rfl

namespace Inverse

/-- Relative size, in the original group, of the portion of the graph in one coset. -/
def density (δ : ℝ) (p : ℕ) : ℝ := δ / 2 * ((δ / 2) ^ 4 / 2) ^ p

theorem density_pos {δ : ℝ} (hd : 0 < δ) (p : ℕ) : 0 < density δ p := by
  unfold density
  positivity

theorem lower_density {δ n a b : ℝ} {p : ℕ} (hd : 0 < δ)
    (ha : δ / 2 * n ≤ a) (hb : a ≤ (2 * ((δ / 2) ^ 4)⁻¹) ^ p * b) :
    density δ p * n ≤ b := by
  have hh : 0 < (2 * ((δ / 2) ^ 4)⁻¹) ^ p := by positivity
  have hl := (inv_mul_le_iff₀ hh).mpr (ha.trans hb)
  rw [← inv_pow, ← div_eq_mul_inv, inv_div] at hl
  rw [density, mul_assoc, mul_left_comm]
  exact hl

private theorem combine (x y : ℝ) (p : ℕ) :
    let θ := x * y
    let ρ := θ * (θ ^ 4 * y) ^ p
    ((θ * ρ) ^ 2 * ρ) ^ 10 * (θ * ρ) =
      y ^ (52 + 155 * p) * x ^ (52 + 124 * p) := by
  dsimp only
  simp only [pow_add, pow_mul, mul_pow]
  ring

theorem loss (δ : ℝ) (p : ℕ) :
    ((δ / 2 * density δ p) ^ 2 * density δ p) ^ 10 * (δ / 2 * density δ p) =
      (1 / 2 : ℝ) ^ (52 + 155 * p) * δ ^ (52 + 124 * p) := by
  simpa only [density, div_eq_mul_inv, one_mul] using combine δ (2 : ℝ)⁻¹ p

end Inverse
end Four
