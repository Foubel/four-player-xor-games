import Four.BSGDoubling
import PFR.TorsionEndgame

/-! A large-energy finite set in a group killed by 1024 has a large intersection
with a coset of a subgroup no larger than the original set. -/

noncomputable section
namespace Four
open scoped Classical Pointwise

/-- BSG costs four powers of 2K, then doubling costs 28 per PFR exponent.
The factor 1024 in the PFR covering number costs a further ten powers. -/
def bsgExponent : ℕ := 14 + 28 * (256 * 1024 ^ 3 + 1)

theorem bsgExponent_eq : bsgExponent = 7696581394474 := by rfl

private theorem factor_bound (z : ℝ) (p l : ℕ) :
    z ^ 4 * (z ^ l * (z ^ 28) ^ p) = z ^ (4 + l + 28 * p) := by
  rw [← mul_assoc, ← pow_add, ← pow_mul, ← pow_add]

/-- Extract a popular coset when the PFR factor m costs at most l powers of 2K. -/
theorem energy_coset_aux {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    {m l : ℕ} (hm : 2 ≤ m) (ht : ∀ x : G, m • x = 0) {S : Finset G} {K : ℝ} (hK : 1 ≤ K)
    (hfactor : (m : ℝ) ≤ (2 * K) ^ l)
    (hS : S.Nonempty) (hE : (S.card : ℝ) ^ 3 ≤ K * (Finset.addEnergy S S : ℝ)) :
    ∃ (H : AddSubgroup G) (t : G), Nat.card H ≤ S.card ∧
      (S.card : ℝ) ≤ (2 * K) ^ (4 + l + 28 * (256 * m ^ 3 + 1)) *
        ∑ x ∈ S, if x - t ∈ H then (1 : ℝ) else 0 := by
  obtain ⟨B, hBS, hB, hsize, hd⟩ := EnergyCoset.doubling hK hS hE
  have hset : (Nat.card ((B : Set G) + (B : Set G)) : ℝ) ≤ (2 * K) ^ 28 * (B : Set G).ncard := by
    rw [← Finset.coe_add, Nat.card_coe_set_eq, Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact hd
  obtain ⟨H, C, hC, _, hc, hH, hcover⟩ :=
    torsion_PFR hm ht B.finite_toSet (Finset.coe_nonempty.mpr hB) hset
  obtain ⟨t, hpop⟩ := EnergyCoset.popular hB hBS hC hcover
  refine ⟨H, t, ?_, ?_⟩
  · rw [← Nat.card_coe_set_eq, Set.ncard_coe_finset] at hH
    exact hH.trans (Finset.card_le_card hBS)
  let p : ℕ := 256 * m ^ 3 + 1
  let s := ∑ x ∈ S, if x - t ∈ H then (1 : ℝ) else 0
  have hs : 0 ≤ s := Finset.sum_nonneg fun x _ => by split <;> simp
  have hp : 0 < K := zero_lt_one.trans_le hK
  have hcount : (Nat.card C : ℝ) ≤ (2 * K) ^ l * ((2 * K) ^ 28) ^ p :=
    hc.le.trans (mul_le_mul_of_nonneg_right hfactor (by positivity))
  calc
    (S.card : ℝ) ≤ (2 * K) ^ 4 * (B.card : ℝ) := hsize
    _ ≤ (2 * K) ^ 4 * ((Nat.card C : ℝ) * s) :=
      mul_le_mul_of_nonneg_left hpop (by positivity)
    _ = (2 * K) ^ 4 * (Nat.card C : ℝ) * s := (mul_assoc _ _ _).symm
    _ ≤ (2 * K) ^ 4 * ((2 * K) ^ l * ((2 * K) ^ 28) ^ p) * s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcount (by positivity)) hs
    _ = (2 * K) ^ (4 + l + 28 * p) * s := congrArg (· * s) (factor_bound (2 * K) p l)

theorem energy_coset {G : Type*} [AddCommGroup G] [Finite G] [DecidableEq G]
    (ht : ∀ x : G, (1024 : ℕ) • x = 0) {S : Finset G} {K : ℝ} (hK : 1 ≤ K)
    (hS : S.Nonempty) (hE : (S.card : ℝ) ^ 3 ≤ K * (Finset.addEnergy S S : ℝ)) :
    ∃ (H : AddSubgroup G) (t : G), Nat.card H ≤ S.card ∧
      (S.card : ℝ) ≤ (2 * K) ^ bsgExponent *
        ∑ x ∈ S, if x - t ∈ H then (1 : ℝ) else 0 := by
  have hfactor : ((1024 : ℕ) : ℝ) ≤ (2 * K) ^ 10 := by
    calc
      ((1024 : ℕ) : ℝ) = (2 : ℝ) ^ 10 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) (le_mul_of_one_le_right (by norm_num) hK) _
  exact energy_coset_aux (m := 1024) (l := 10) (by decide) ht hK hfactor hS hE

end Four
