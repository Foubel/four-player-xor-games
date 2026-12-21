import Four.Inverse
import Four.InverseAllEnd
import Four.InverseAllLoss

/-! Polynomial U³ inverse theorem, uniform in all finite abelian groups
annihilated by 2^m. The integer m is fixed before the choice of constants. -/

noncomputable section
namespace Four
open scoped BigOperators Classical
open InverseAll

namespace InverseAll
variable {A : Type} [AddCommGroup A] [Fintype A]

theorem moment (m : ℕ) (hm : 1 ≤ m) (ht : ∀ x : A, (2 ^ m : ℕ) • x = 0)
    (f : A → ℂ) (t : ℝ) (hf : ∀ x, ‖f x‖ ≤ 1) (hpos : 0 < t) (hu : t ≤ u3 f) :
    ∃ P : A → Ang, Quad P ∧ (1 / 2 : ℝ) ^ constantPower m * t ^ momentPower m ≤
      ‖𝔼 x : A, f x * e (P x)‖ := by
  obtain ⟨S, hc, hS, hlo, hi, he⟩ := u3_energy_sq_card f t hf hpos hu
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hs : (S.card : ℝ) ≤ Fintype.card A := by exact_mod_cast hS
  have hθ : 0 < t / 2 := by positivity
  have hθ₁ : t / 2 ≤ 1 :=
    (mul_le_mul_iff_left₀ hn).mp ((hlo.trans hs).trans_eq (one_mul _).symm)
  have hne : S.Nonempty := by
    have hp : (0 : ℝ) < S.card := (mul_pos hθ hn).trans_le hlo
    exact Finset.card_pos.mp (by exact_mod_cast hp)
  have hK : 1 ≤ ((t / 2) ^ 4)⁻¹ :=
    (one_le_inv₀ (pow_pos hθ _)).mpr (pow_le_one₀ hθ.le hθ₁)
  have hE : (S.card : ℝ) ^ 3 ≤ ((t / 2) ^ 4)⁻¹ * (Finset.addEnergy S S : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hs 3).trans ((le_inv_mul_iff₀ (pow_pos hθ _)).mpr he)
  have hM : 2 ≤ 2 ^ m := (show 2 ≤ 2 ^ 1 from le_rfl).trans (Nat.pow_le_pow_right (by decide) hm)
  have hcost : ((2 ^ m : ℕ) : ℝ) ≤ (2 * ((t / 2) ^ 4)⁻¹) ^ m := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_left₀ (by norm_num) (le_mul_of_one_le_right (by norm_num) hK) _
  obtain ⟨H, z, hH, hz⟩ := energy_coset_aux hM (graph_torsion A ht) hK hcost hne hE
  have hρ := (Inverse.density_pos hpos (cover m)).le
  obtain ⟨g, hg, h₁, h₂⟩ :=
    coset_transfer hf hi hθ.le hc (hH.trans hS) hρ (Inverse.lower_density hpos hlo hz)
  obtain ⟨P, hP, hp⟩ := finish ht H f g hf hg (mul_nonneg hθ.le hρ) hρ h₁ h₂
  rw [loss] at hp
  exact ⟨P, hP, hp⟩

/-- At m = 0 the group is trivial and is also annihilated by two. -/
theorem norm (m : ℕ) (ht : ∀ x : A, (2 ^ m : ℕ) • x = 0)
    (f : A → ℂ) (δ : ℝ) (hf : ∀ x, ‖f x‖ ≤ 1) (hd : 0 < δ) (hu : δ ^ 8 ≤ u3 f) :
    ∃ Q : A → Ang, Quad Q ∧
      (1 / 2 : ℝ) ^ constantPower (max m 1) * δ ^ (8 * momentPower (max m 1)) ≤
        ‖𝔼 x : A, f x * e (-Q x)‖ := by
  have hM (x : A) : (2 ^ max m 1 : ℕ) • x = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp
      ((addOrderOf_dvd_of_nsmul_eq_zero (ht x)).trans (Nat.pow_dvd_pow _ (le_max_left _ _)))
  obtain ⟨P, hP, hp⟩ := moment (max m 1) (le_max_right _ _) hM f _ hf (pow_pos hd 8) hu
  refine ⟨fun x => -P x, hP.neg, ?_⟩
  simpa only [neg_neg, pow_mul] using hp

end InverseAll

/-- Lemma 5. The constants depend only on m. The threshold is for the norm,
and the sign in the phase is negative. -/
theorem polynomial_U3_all (m : ℕ) :
    ∃ c : ℝ, ∃ p : ℕ, 0 < c ∧ 0 < p ∧ ∀ (A : Type) [AddCommGroup A] [Fintype A],
      (∀ x : A, (2 ^ m : ℕ) • x = 0) → ∀ (f : A → ℂ) (δ : ℝ), (∀ x, ‖f x‖ ≤ 1) →
      0 < δ → δ ≤ 1 / 2 → δ ^ 8 ≤ u3 f →
      ∃ Q : A → Ang, Quad Q ∧ c * δ ^ p ≤ ‖𝔼 x : A, f x * e (-Q x)‖ := by
  refine ⟨(1 / 2 : ℝ) ^ constantPower (max m 1), 8 * momentPower (max m 1),
    by positivity, Nat.mul_pos (by decide) (momentPower_pos _), ?_⟩
  intro A _ _ ht f δ hf hd _ hu
  exact InverseAll.norm m ht f δ hf hd hu

end Four
