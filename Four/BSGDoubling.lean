import AddCombi.BSG
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Data.Set.Card

/-! From unnormalised additive energy to small doubling.
All cardinality inequalities are converted to real inequalities before applying PFR. -/

noncomputable section
namespace Four
namespace EnergyCoset
open scoped Classical Pointwise

variable {G : Type*} [AddCommGroup G] {S B : Finset G}

/-- A coset in a finite cover of a nonempty subset of S captures many elements of S. -/
theorem popular (hB : B.Nonempty) (hBS : B ⊆ S)
    {H : AddSubgroup G} {C : Set G} (hC : C.Finite) (hcover : (B : Set G) ⊆ C + H) :
    ∃ t : G, (B.card : ℝ) ≤ (Nat.card C : ℝ) *
      ∑ x ∈ S, if x - t ∈ H then (1 : ℝ) else 0 := by
  let f : G → G → ℝ := fun t x => if x - t ∈ H then 1 else 0
  have hn : ∀ t x, 0 ≤ f t x := by
    intro t x
    unfold f
    split <;> simp
  have hne : hC.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hB
    obtain ⟨u, hu, _, _, _⟩ := hcover hx
    exact ⟨u, hC.mem_toFinset.mpr hu⟩
  obtain ⟨t, _, ht⟩ := hC.toFinset.exists_max_image (fun u => ∑ x ∈ S, f u x) hne
  refine ⟨t, ?_⟩
  calc
    (B.card : ℝ) = ∑ _x ∈ B, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ B, ∑ u ∈ hC.toFinset, f u x := by
      refine Finset.sum_le_sum fun x hx => ?_
      obtain ⟨u, hu, v, hv, rfl⟩ := hcover hx
      change v ∈ H at hv
      have hone : f u (u + v) = 1 := by simp [f, hv]
      exact hone.ge.trans (Finset.single_le_sum (fun w _ => hn w (u + v)) (hC.mem_toFinset.mpr hu))
    _ = ∑ u ∈ hC.toFinset, ∑ x ∈ B, f u x := Finset.sum_comm
    _ ≤ ∑ u ∈ hC.toFinset, ∑ x ∈ S, f u x :=
      Finset.sum_le_sum fun u _ => Finset.sum_le_sum_of_subset_of_nonneg hBS fun x _ _ => hn u x
    _ ≤ (Nat.card C : ℝ) * ∑ x ∈ S, f t x := by
      rw [Nat.card_eq_card_finite_toFinset hC, ← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ ht

/-- BSG gives a small difference set. Plünnecke–Ruzsa changes the difference to a sum. -/
theorem doubling [Finite G] [DecidableEq G] {K : ℝ} (hK : 1 ≤ K) (hS : S.Nonempty)
    (hE : (S.card : ℝ) ^ 3 ≤ K * (Finset.addEnergy S S : ℝ)) :
    ∃ B ⊆ S, B.Nonempty ∧ (S.card : ℝ) ≤ (2 * K) ^ 4 * (B.card : ℝ) ∧
      ((B + B).card : ℝ) ≤ (2 * K) ^ 28 * (B.card : ℝ) := by
  let _ := Fintype.ofFinite G
  have hp : 0 < K := zero_lt_one.trans_le hK
  have hn : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hE' : K⁻¹ * (S.dens : ℝ) ^ 3 ≤ (S.addEnergy' S : ℝ) := by
    simp only [Finset.dens, Finset.addEnergy', NNRat.cast_div, NNRat.cast_pow,
      NNRat.cast_natCast, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((inv_mul_le_iff₀ hp).mpr hE) (by positivity)
  obtain ⟨B, hBS, hsize, hdiff⟩ := BSG_self' hp.le hS hE'
  simp only [Finset.dens, NNRat.cast_div, NNRat.cast_natCast,
    ← mul_div_assoc, div_le_div_iff_of_pos_right hn] at hsize hdiff
  rw [← mul_inv] at hsize
  have hs : (S.card : ℝ) ≤ (2 ^ 4 * K) * (B.card : ℝ) :=
    (inv_mul_le_iff₀ (by positivity)).mp hsize
  have hb : (0 : ℝ) < B.card := by
    have hc : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
    exact pos_of_mul_pos_right (hc.trans_le hs) (by positivity)
  have hB := Finset.card_pos.mp (Nat.cast_pos.mp hb)
  refine ⟨B, hBS, hB, hs.trans ?_, ?_⟩
  · rw [mul_pow]
    have h : K ≤ K ^ 4 := by simpa using pow_le_pow_right₀ hK (show 1 ≤ 4 by decide)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) hb.le
  · have hpr := (NNRat.cast_le (K := ℝ)).mpr
      (Finset.pluennecke_ruzsa_inequality_nsmul_sub hB B 2)
    simp only [two_nsmul, NNRat.cast_mul, NNRat.cast_pow, NNRat.cast_div,
      NNRat.cast_natCast] at hpr
    have hd : ((B - B).card : ℝ) / B.card ≤ (2 * K) ^ 14 := by
      rw [mul_pow]
      exact ((div_le_iff₀ hb).mpr hdiff).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (by decide)) (by positivity))
    refine hpr.trans (mul_le_mul_of_nonneg_right ?_ hb.le)
    rw [show (28 : ℕ) = 14 * 2 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hd _

end EnergyCoset
end Four
