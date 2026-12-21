import Four.XORFour
import Four.XORThree
import Four.XORPad

/-! The exact player threshold for the question of Bannink et al. -/
namespace Four.XOR

theorem Solvable.mono {k l : ℕ} (h : Solvable k) (hk : 0 < k) (hle : k ≤ l) :
    Solvable l := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction r with
  | zero => exact h
  | succ r ih => exact ih.succ (by omega)

/-- For each positive player count, a sequence of finite XOR games with
entangled bias exactly one and classical bias tending to zero exists
if and only if there are at least four players. -/
theorem threshold (k : ℕ) (hk : 0 < k) : Solvable k ↔ 4 ≤ k := by
  refine ⟨fun h => ?_, four.mono (by decide)⟩
  by_contra! hlt
  exact not_three (h.mono hk (by omega))

end Four.XOR
