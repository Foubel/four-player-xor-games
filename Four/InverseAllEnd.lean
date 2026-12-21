import Four.InverseEnd
import Four.ComplementAll

/-! The loss at the radical, for an arbitrary power-of-two torsion bound. -/

noncomputable section
namespace Four.InverseAll
open scoped BigOperators Classical

variable {A : Type} [AddCommGroup A] [Fintype A]

theorem finish {m : ℕ} (ht : ∀ a : A, (2 ^ m : ℕ) • a = 0)
    (H : AddSubgroup (A × AddChar A ℂ)) (f g : A → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1)
    {u ρ : ℝ} (hu : 0 ≤ u) (hρ : 0 ≤ ρ) (h : u ≤ radicalTheta H f g)
    (hi : ρ * ((H.map (AddMonoidHom.fst _ _)).index : ℝ) ≤ 1) :
    ∃ P : A → Ang, Quad P ∧
      (u ^ 2 * ρ) ^ m * u ≤ ‖𝔼 x : A, f x * e (P x)‖ := by
  have hr := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu h 2)
    (Nat.cast_nonneg (α := ℝ) (Nat.card H))).trans (radical_bound_sharp H f g hf hg)
  have hd := radical_index H u ρ hρ hr hi
  let L := (radical H).map (AddMonoidHom.fst _ _)
  obtain ⟨K, hK, hk, p, hp⟩ := bounded_complement_all m A ht L
  have hki : (K.index : ℝ) ≤ (L.index : ℝ) ^ m := by exact_mod_cast hk
  have hcost : (u ^ 2 * ρ) ^ m * (K.index : ℝ) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left hki (by positivity : 0 ≤ (u ^ 2 * ρ) ^ m)).trans
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) hd
  obtain ⟨P, hP, hcorr⟩ := integrate_radical H K p hp hK f g hf hg
  have hsq : u ^ 2 ≤ u := by
    rw [sq]
    exact mul_le_of_le_one_left hu (h.trans (radicalTheta_le_one H f g hf hg))
  have hb := (sq_le_sq₀ hu (by positivity)).mp (hsq.trans (h.trans hcorr))
  refine ⟨P, hP, (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (u ^ 2 * ρ) ^ m)).trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) hcost

end Four.InverseAll
