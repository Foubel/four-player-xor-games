import Four.EnergyCard
import Four.InverseLoss
import Four.InverseEnd
import Four.InverseThreshold

/-! A polynomial inverse theorem for the eighth moment of the Gowers U³ norm.
The constants are uniform in finite abelian groups killed by 1024. -/

noncomputable section
namespace Four
open scoped BigOperators ComplexConjugate Classical
open Finset Inverse

variable (A : Type) [AddCommGroup A] [Fintype A]

omit [Fintype A] in
theorem graph_torsion {n : ℕ} (ht : ∀ x : A, n • x = 0)
    (z : A × AddChar A ℂ) : n • z = 0 := by
  refine Prod.ext (ht z.1) ?_
  change n • z.2 = 0
  ext x
  rw [AddChar.nsmul_apply, ← AddChar.map_nsmul_eq_pow, ht, AddChar.map_zero_eq_one]
  rfl

/-- A positive threshold for the eighth moment. No upper bound on the
threshold is needed, since the selected graph has at most |A| points. -/
theorem polynomial_U3_moment (ht : ∀ x : A, (1024 : ℕ) • x = 0)
    (f : A → ℂ) (δ : ℝ) (hf : ∀ x, ‖f x‖ ≤ 1) (hd : 0 < δ) (hu : δ ≤ u3 f) :
    ∃ P : A → Ang, Quad P ∧ invConstant * δ ^ invExponent ≤ ‖𝔼 x : A, f x * e (P x)‖ := by
  obtain ⟨S, hc, hS, hlo, hi, he⟩ := u3_energy_sq_card f δ hf hd hu
  have hn : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hs : (S.card : ℝ) ≤ Fintype.card A := by exact_mod_cast hS
  have hθ : 0 < δ / 2 := by positivity
  have hθ₁ : δ / 2 ≤ 1 :=
    (mul_le_mul_iff_left₀ hn).mp ((hlo.trans hs).trans_eq (one_mul _).symm)
  have hne : S.Nonempty := by
    have hp : (0 : ℝ) < S.card := (mul_pos hθ hn).trans_le hlo
    exact card_pos.mp (by exact_mod_cast hp)
  have hK : 1 ≤ ((δ / 2) ^ 4)⁻¹ :=
    (one_le_inv₀ (pow_pos hθ _)).mpr (pow_le_one₀ hθ.le hθ₁)
  have hE : (S.card : ℝ) ^ 3 ≤ ((δ / 2) ^ 4)⁻¹ * (addEnergy S S : ℝ) :=
    (pow_le_pow_left₀ (by positivity) hs 3).trans ((le_inv_mul_iff₀ (pow_pos hθ _)).mpr he)
  obtain ⟨H, t, hH, htS⟩ := energy_coset (graph_torsion A ht) hK hne hE
  have hρ := (density_pos hd bsgExponent).le
  obtain ⟨g, hg, h₁, h₂⟩ :=
    coset_transfer hf hi hθ.le hc (hH.trans hS) hρ (lower_density hd hlo htS)
  obtain ⟨P, hP, hp⟩ := inverse_end H f g ht hf hg _ _ hθ.le hρ h₁ h₂
  rw [loss] at hp
  exact ⟨P, hP, hp⟩

/-- The version used by fourfold quadratic replacement. -/
theorem polynomial_U3 (ht : ∀ x : A, (1024 : ℕ) • x = 0) :
    invU3 A invConstant invExponent := by
  intro f δ hf hd _ hu
  exact polynomial_U3_moment A ht f δ hf hd hu

/-- With a threshold for the norm itself and the negative sign in the phase. -/
theorem polynomial_U3_norm (ht : ∀ x : A, (1024 : ℕ) • x = 0)
    (f : A → ℂ) (δ : ℝ) (hf : ∀ x, ‖f x‖ ≤ 1) (hd : 0 < δ) (hu : δ ^ 8 ≤ u3 f) :
    ∃ Q : A → Ang, Quad Q ∧
      invConstant * δ ^ (8 * invExponent) ≤ ‖𝔼 x : A, f x * e (-Q x)‖ := by
  obtain ⟨P, hP, hp⟩ := polynomial_U3_moment A ht f _ hf (pow_pos hd 8) hu
  refine ⟨fun x => -P x, hP.neg, ?_⟩
  simpa only [neg_neg, pow_mul] using hp

/-- A strictly positive correlation threshold chosen before the group and the test. -/
theorem qualitative_U3 (δ : ℝ) (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (G : Type) [AddCommGroup G] [Fintype G],
      (∀ x : G, (1024 : ℕ) • x = 0) → ∀ f : G → ℂ, (∀ x, ‖f x‖ ≤ 1) →
      δ ^ 8 ≤ u3 f → ∃ Q : G → Ang, Quad Q ∧ ε < ‖𝔼 x : G, f x * e (-Q x)‖ := by
  have hp := mul_pos invConstant_pos (pow_pos hd (8 * invExponent))
  refine ⟨_, half_pos hp, ?_⟩
  intro G _ _ ht f hf hu
  obtain ⟨Q, hQ, hq⟩ := polynomial_U3_norm G ht f δ hf hd hu
  exact ⟨Q, hQ, (half_lt_self hp).trans_le hq⟩

end Four
