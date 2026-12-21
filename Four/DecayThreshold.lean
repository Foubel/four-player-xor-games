import Four.InverseThreshold
import Four.CSReplace
import Mathlib.Tactic.Choose

/-! A purely qualitative transfer. The argument uses no polynomial bound
or monotonicity of the inverse function. -/

noncomputable section
namespace Four
open scoped BigOperators

private theorem gain_of_uniform (hInv : UniformInverseU3) :
    ∃ r : ℝ → ℝ, (∀ t, 0 < t → 0 < r t) ∧ ∀ (A : Type) [AddCommGroup A] [Fintype A],
      (∀ x : A, (1024 : ℕ) • x = 0) → CS.Gain A r := by
  let δ (t : ℝ) := if 0 < t then t ^ 2 / 2 else 1
  have hd (t : ℝ) : 0 < δ t := by unfold δ; split <;> positivity
  choose r hr h using fun t => hInv (δ t) (hd t)
  refine ⟨r, fun t _ => hr t, ?_⟩
  intro A _ _ ht t hp _ f hf hu
  have hl : δ t ^ 8 ≤ 1 / 2 * t ^ 16 := by
    simp only [δ, hp, ↓reduceIte]
    rw [div_pow, ← pow_mul, show 2 * 8 = 16 by rfl, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨Q, hQ, hq⟩ := h t A ht f hf (hl.trans hu)
  exact ⟨fun x => -Q x, hQ.neg, hq.le⟩

/-- Each desired bias bound requires just one positive threshold for all
quadratic tests, uniform in the group and the projections. -/
theorem qualitative_decay_of_uniform (hInv : UniformInverseU3) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (A : Type) [AddCommGroup A] [Fintype A],
      (∀ x : A, (1024 : ℕ) • x = 0) →
      ∀ {P : Fin 4 → A × A →+ A} {Q : A × A → Ang}, PairBij P → Quad Q →
      (∀ R : Fin 4 → A → Ang, (∀ i, Quad (R i)) →
        ‖𝔼 v, e (Q v + ∑ j, R j (P j v))‖ < η) →
      BiasBound P (fun v => e (Q v)) ε := by
  obtain ⟨r, hr, hg⟩ := gain_of_uniform hInv
  refine ⟨r (r (r (r ε))), hr _ (hr _ (hr _ (hr _ hε))), ?_⟩
  intro A _ _ ht P Q hP hQ h f hf
  apply le_of_not_gt
  intro hlt
  obtain ⟨R, hR, hlow⟩ := four_quad_replace_gain hP hQ f hf hr (hg A ht) hε hlt.le
  exact (h R hR).not_ge hlow

end Four
