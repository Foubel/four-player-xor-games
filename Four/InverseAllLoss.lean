import Four.InverseLoss

/-! Polynomial losses for groups of exponent dividing any power of two.
The expressions specialize to those of InverseLoss at m = 10. -/

noncomputable section
namespace Four.InverseAll
open Inverse

/-- The extra factor 2^m in the covering number costs m powers of 2K. -/
def cover (m : ℕ) := 4 + m + 28 * (256 * (2 ^ m) ^ 3 + 1)

def constantPower (m : ℕ) := 5 * m + 2 + 5 * ((3 * m + 1) * cover m)
def momentPower (m : ℕ) := 5 * m + 2 + 4 * ((3 * m + 1) * cover m)

theorem momentPower_pos (m : ℕ) : 0 < momentPower m :=
  Nat.add_pos_left (Nat.add_pos_right _ (by decide : 0 < 2)) _

theorem at_ten :
    cover 10 = bsgExponent ∧ constantPower 10 = 52 + 155 * bsgExponent ∧
    momentPower 10 = invExponent := ⟨rfl, rfl, rfl⟩

private theorem powers (a b : ℝ) (m : ℕ) :
    ((a * (a * b)) ^ 2 * (a * b)) ^ m * (a * (a * b)) =
      a ^ (5 * m + 2) * b ^ (3 * m + 1) := by
  simp only [pow_add, pow_mul, mul_pow, pow_one]
  ring

private theorem combined (x y : ℝ) (m : ℕ) :
    (x * y) ^ (5 * m + 2) * ((x * y) ^ 4 * y) ^ ((3 * m + 1) * cover m) =
      y ^ constantPower m * x ^ momentPower m := by
  simp only [constantPower, momentPower, mul_pow, pow_add, pow_mul]
  ring

theorem loss (t : ℝ) (m : ℕ) :
    ((t / 2 * density t (cover m)) ^ 2 * density t (cover m)) ^ m *
      (t / 2 * density t (cover m)) =
    (1 / 2 : ℝ) ^ constantPower m * t ^ momentPower m := by
  rw [density, powers, ← pow_mul, Nat.mul_comm (cover m)]
  simpa only [div_eq_mul_inv, one_mul] using combined t (2 : ℝ)⁻¹ m

end Four.InverseAll
