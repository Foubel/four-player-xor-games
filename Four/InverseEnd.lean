import Four.SharpRadical
import Four.Coset
import Four.Complement
import Four.Integrate

/-! From a large correlation on a subgroup with dense first projection
to a global quadratic correlation. -/

noncomputable section
namespace Four
open scoped BigOperators ComplexConjugate Classical
open Finset

variable {A : Type} [AddCommGroup A] [Fintype A]

theorem radicalTheta_le_one (H : AddSubgroup (A × AddChar A ℂ)) (f g : A → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    radicalTheta H f g ≤ 1 := by
  refine expect_le univ_nonempty fun z _ => pow_le_one₀ (norm_nonneg _) ?_
  apply CS.normOne
  intro x
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj, z.val.2.norm_apply, one_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hg _)

lemma radical_index (H : AddSubgroup (A × AddChar A ℂ)) (u ρ : ℝ)
    (hρ : 0 ≤ ρ) (hr : u ^ 2 * (Nat.card H : ℝ) ≤ Nat.card (radical H))
    (h2 : ρ * ((H.map (AddMonoidHom.fst _ _)).index : ℝ) ≤ 1) :
    u ^ 2 * ρ * (((radical H).map (AddMonoidHom.fst _ _)).index : ℝ) ≤ 1 := by
  let n : ℝ := ((radical H).map (AddMonoidHom.fst _ _)).index
  let m : ℝ := (H.map (AddMonoidHom.fst _ _)).index
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hs : n * Nat.card (radical H) ≤ m * Nat.card H := by
    dsimp [n, m]
    exact_mod_cast projection_index_le (radical_le H)
  have hc : (0 : ℝ) < Nat.card H := by exact_mod_cast (Nat.card_pos (α := H))
  apply (mul_le_mul_iff_left₀ hc).mp
  calc
    _ = ρ * (n * (u ^ 2 * Nat.card H)) := by change u ^ 2 * ρ * n * _ = _; ring
    _ ≤ ρ * (m * Nat.card H) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hr hn).trans hs) hρ
    _ = ρ * m * Nat.card H := (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 hc.le

/-- The factor indexed by the tenth power comes from the direct summand in
the first projection of the radical. This argument also covers zero correlation. -/
theorem inverse_end (H : AddSubgroup (A × AddChar A ℂ)) (f g : A → ℂ)
    (hA : ∀ a : A, (1024 : ℕ) • a = 0)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1)
    (θ ρ : ℝ) (hθ : 0 ≤ θ) (hρ : 0 ≤ ρ)
    (h1 : θ * ρ ≤ radicalTheta H f g)
    (h2 : ρ * ((H.map (AddMonoidHom.fst _ _)).index : ℝ) ≤ 1) :
    ∃ P : A → Ang, Quad P ∧
      ((θ * ρ) ^ 2 * ρ) ^ 10 * (θ * ρ) ≤ ‖𝔼 x : A, f x * e (P x)‖ := by
  have hu := mul_nonneg hθ hρ
  have hr := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu h1 2)
    (Nat.cast_nonneg (α := ℝ) (Nat.card H))).trans (radical_bound_sharp H f g hf hg)
  have hd := radical_index H (θ * ρ) ρ hρ hr h2
  obtain ⟨K, hK, hki, p, hp⟩ :=
    bounded_complement A hA ((radical H).map (AddMonoidHom.fst _ _))
  have hk : ((θ * ρ) ^ 2 * ρ) ^ 10 * (K.index : ℝ) ≤ 1 := by
    have hi : (K.index : ℝ) ≤
        (((radical H).map (AddMonoidHom.fst _ _)).index : ℝ) ^ 10 := by exact_mod_cast hki
    apply (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ ((θ * ρ) ^ 2 * ρ) ^ 10)).trans
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) hd
  obtain ⟨P, hP, hcorr⟩ := integrate_radical H K p hp hK f g hf hg
  refine ⟨P, hP, ?_⟩
  have hsmall : (θ * ρ) ^ 2 ≤ θ * ρ := by
    rw [sq]
    exact mul_le_of_le_one_left hu (h1.trans (radicalTheta_le_one H f g hf hg))
  have hbound := (sq_le_sq₀ hu (by positivity)).mp (hsmall.trans (h1.trans hcorr))
  refine (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ ((θ * ρ) ^ 2 * ρ) ^ 10)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) hk

end Four
