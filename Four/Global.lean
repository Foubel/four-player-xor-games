import Four.GlobalQuad
import Four.Primitive

/-! Integrate the symmetric form on a subgroup and extract one global phase. -/

noncomputable section
namespace Four
open scoped BigOperators ComplexConjugate Classical
open Finset

variable {A : Type} [AddCommGroup A] [Fintype A]

lemma Global.phase_cancel (K : AddSubgroup A) (f : A → ℂ) (u : A)
    (G : K → ℂ) (C : Bi K) (hC : IsSymm C)
    (Q : K → Ang) (h0 : Q 0 = 0) (hQ : Polar Q (-C)) (h : K) :
    ‖𝔼 t : K, conj (e (C h t)) * f (u + ↑(t+h)) * conj (G t)‖ =
      ‖𝔼 t : K, (f (u + ↑(t+h)) * e (Q (t+h))) * conj (G t * e (Q t))‖ := by
  have hd (t : K) : Q (t+h) - Q t = Q h - C h t := by
    have hc := hQ t h
    rw [h0, add_zero, AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, hC t h] at hc
    exact (sub_eq_iff_eq_add.mp hc).trans (by abel)
  have he : e (Q h) * (𝔼 t : K, conj (e (C h t)) * f (u + ↑(t+h)) * conj (G t)) =
      𝔼 t : K, (f (u + ↑(t+h)) * e (Q (t+h))) * conj (G t * e (Q t)) := by
    rw [mul_expect]
    refine expect_congr rfl fun t _ => ?_
    have hphase : e (Q (t+h)) * conj (e (Q t)) = e (Q h) * conj (e (C h t)) := by
      rw [← e_sub, hd, e_sub]
    rw [map_mul]
    calc
      _ = (e (Q h) * conj (e (C h t))) * (f (u + ↑(t+h)) * conj (G t)) := by ring
      _ = _ := by rw [← hphase]; ring
  rw [← he, norm_mul, norm_e, one_mul]

theorem global_of_symm (K : AddSubgroup A) (p : A →+ K) (hp : ∀ k : K, p k = k)
    (f : A → ℂ) (_hf : ∀ x, ‖f x‖ ≤ 1) (u : A)
    (G : K → ℂ) (hG : ∀ t, ‖G t‖ ≤ 1) (C : Bi K) (hC : IsSymm C) :
    ∃ P : A → Ang, Quad P ∧
      (𝔼 h : K, ‖𝔼 t : K, conj (e (C h t)) * f (u + ↑(t+h)) * conj (G t)‖ ^ 2) ≤
        ((K.index : ℝ) * ‖𝔼 x : A, f x * e (P x)‖) ^ 2 := by
  have hn : IsSymm (-C) := by
    intro x y
    simp only [AddMonoidHom.neg_apply, hC x y]
  obtain ⟨Q, h0, hQ⟩ := polar_exists (-C) hn
  let g := fun t => G t * e (Q t)
  have hg (t : K) : ‖g t‖ ≤ 1 := by simpa [g, norm_mul] using hG t
  obtain ⟨P, hP, h⟩ := global_of_quad K p hp f u Q ⟨-C, hQ⟩ g hg
  refine ⟨P, hP, ?_⟩
  simp_rw [Global.phase_cancel K f u G C hC Q h0 hQ]
  exact h

end Four
