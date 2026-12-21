import Four.XORGame

/-! Literal XOR of Boolean replies and the success probability convention. -/
noncomputable section
namespace Four.XOR
open scoped BigOperators Classical

variable {k : ℕ}

def xorBits (b : Fin k → Bool) : Bool := (List.ofFn b).foldr Bool.xor false

theorem toSign_xor (u v : Bool) : toSign (Bool.xor u v) = toSign u * toSign v := by
  cases u <;> cases v <;> norm_num [toSign]

theorem xorBits_sign (b : Fin k → Bool) : toSign (xorBits b) = ∏ i, toSign (b i) := by
  induction k with
  | zero => simp [xorBits, toSign]
  | succ k ih =>
    rw [Fin.prod_univ_succ, ← ih (fun i => b i.succ)]
    simp only [xorBits, List.ofFn_succ, List.foldr_cons, toSign_xor]

namespace Game
variable (G : Game k)

def success (f : ∀ i, G.X i → Bool) : ℝ :=
  ∑ z, if xorBits (fun i => f i (z i)) = G.target z then G.law z else 0

theorem bias_success (f : ∀ i, G.X i → Bool) :
    G.payoff (fun z => ∏ i, toSign (f i (z i))) = 2 * G.success f - 1 := by
  unfold success payoff
  conv_rhs => rw [← G.mass, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Fintype.sum_congr
  intro z
  dsimp only
  rw [← xorBits_sign (fun i => f i (z i)), sign]
  cases xorBits (fun i => f i (z i)) <;> cases G.target z <;> simp [toSign] <;> ring

theorem classValues_success (b : ℝ) :
    b ∈ G.classValues ↔ ∃ f : ∀ i, G.X i → Bool, b = 2 * G.success f - 1 := by
  simp only [G.classValues_iff, G.bias_success]

end Game
end Four.XOR
