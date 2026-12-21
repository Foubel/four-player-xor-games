import Four.CSEquality
import Four.CSReplace

/-! Compactness and the strict bound at each finite size. -/
noncomputable section
namespace Four
open scoped BigOperators ComplexConjugate

variable {A : Type} [AddCommGroup A] [Fintype A]
  {P : Fin 4 → A × A →+ A} {Q : A × A → Ang}

namespace CS

omit [AddCommGroup A] [Fintype A] in
lemma compactTests : IsCompact {f : Fin 4 → A → ℂ | ∀ i x, ‖f i x‖ ≤ 1} := by
  have hc : IsCompact {z : ℂ | ‖z‖ ≤ 1} := by
    simpa only [Metric.closedBall, dist_zero_right] using isCompact_closedBall (0 : ℂ) 1
  have hA : IsCompact {g : A → ℂ | ∀ x, ‖g x‖ ≤ 1} :=
    isCompact_pi_infinite (s := fun _ : A ↦ {z : ℂ | ‖z‖ ≤ 1}) (fun _ ↦ hc)
  exact isCompact_pi_infinite (s := fun _ : Fin 4 ↦ {g : A → ℂ | ∀ x, ‖g x‖ ≤ 1})
    (fun _ ↦ hA)

lemma continuousGame (P : Fin 4 → A × A →+ A) (Q : A × A → Ang) :
    Continuous (fun f ↦ ‖game P Q f‖) := by
  apply Continuous.norm
  unfold game
  simp only [Fintype.expect_eq_sum_div_card]
  apply Continuous.div_const
  refine continuous_finsetSum _ fun v _ ↦ ?_
  apply Continuous.mul continuous_const
  refine continuous_finsetProd _ fun j _ ↦ ?_
  exact (continuous_apply (P j v)).comp (continuous_apply j)

lemma strictPoint (hP : PairBij P) (hQ : Quad Q)
    (h : ∀ R : Fin 4 → A → Ang, (∀ i, Quad (R i)) →
      ‖𝔼 v, e (Q v + ∑ j, R j (P j v))‖ < 1)
    (f : Fin 4 → A → ℂ) (hf : ∀ i x, ‖f i x‖ ≤ 1) : ‖game P Q f‖ < 1 := by
  by_contra! hbad
  have hs (i : Fin 4) : 1 ≤ u3 (f i) := by
    have h8 := pow_le_pow_left₀ zero_le_one hbad 8
    rw [one_pow] at h8
    exact h8.trans (cs_u3 hP hQ f hf i)
  choose R hR he using fun i ↦ quad_of_u3_ge_one (f i) (hf i) (hs i)
  have he' : f = fun i ↦ phase (R i) := funext he
  rw [he', phaseGame] at hbad
  exact not_lt_of_ge hbad (h R hR)

end CS

/-- A strict upper bound on quadratic corrections implies a uniform strict upper bound
on all four local tests in the complex closed unit disc. -/
theorem strict_bias_of_quad (hP : PairBij P) (hQ : Quad Q)
    (h : ∀ R : Fin 4 → A → Ang, (∀ i, Quad (R i)) →
      ‖𝔼 v, e (Q v + ∑ j, R j (P j v))‖ < 1) :
    ∃ b : ℝ, b < 1 ∧ BiasBound P (fun v ↦ e (Q v)) b := by
  have hn : {f : Fin 4 → A → ℂ | ∀ i x, ‖f i x‖ ≤ 1}.Nonempty :=
    ⟨fun _ _ ↦ 0, fun _ _ ↦ (norm_zero.trans_le zero_le_one)⟩
  obtain ⟨f,hf,hm⟩ := CS.compactTests.exists_isMaxOn hn (CS.continuousGame P Q).continuousOn
  exact ⟨_, CS.strictPoint hP hQ h f hf, fun g hg ↦ hm hg⟩

end Four
