import Four.ChoiceDef
import Four.Contract
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Prime.Basic

/-! From the residue-level obstruction to the image of the defect
of a biadditive form with prescribed antisymmetrization. -/

noncomputable section
namespace Four
open Matrix

variable {A : Type} [AddCommGroup A] {d : ℕ}
    {T : A →+ A} {ω : Bi A} {J : IntMat d}
    {M : Fin 4 → Fin 4 → IntMat d} {g h : Fin 4 → Fin d → A}

private theorem skew_contract {B : Bi A} (hB : ∀ x y, B x y - B y x = ω x y)
    (u v x y : A) :
    contract B u v x y - contract B x y u v = contract ω u v x y := by
  unfold contract
  rw [← hB u y, ← hB v x, ← hB v y]
  abel

theorem skew_residue {B : Bi A} {C : Fin 4 → Mat₂ d}
    (hω : ∀ i a b, (2 ^ (ordExp i - 1) : ℕ) •
      contract ω (g i a) (h i a) (g i b) (h i b) = tauB (red J a b))
    (hB : ∀ x y, B x y - B y x = ω x y) (hC : Residue B g h C) :
    ∀ i, C i - (C i)ᵀ = red J := by
  intro i
  ext a b
  rw [Matrix.sub_apply, Matrix.transpose_apply]
  apply ZMod.toAddCircle_injective 2
  rw [map_sub]
  change tauB (C i a b) - tauB (C i b a) = tauB (red J a b)
  rw [hC, hC, ← nsmul_sub, skew_contract hB, hω]

/-- Every solution of the skew equation has a defect with large image. -/
theorem skew_bound [Finite A] (H : LayerEq T M g h) (L : Hard J M)
    (hω : ∀ i a b, (2 ^ (ordExp i - 1) : ℕ) •
      contract ω (g i a) (h i a) (g i b) (h i b) = tauB (red J a b))
    (hcard : Nat.card A = 2 ^ (56 * d))
    (B : Bi A) (hB : ∀ x y, B x y - B y x = ω x y) :
    2 ^ d < (Nat.card (defect B T).range) ^ 96 := by
  have hdvd := AddSubgroup.card_range_dvd (defect B T)
  rw [hcard] at hdvd
  obtain ⟨n, _, hn⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
  obtain ⟨C,hC,hr⟩ := contract_bound_two H B (n := n) hn.le
  have hh := L C (skew_residue hω hB hC) (2 * n) hr
  rw [hn, ← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

end Four
