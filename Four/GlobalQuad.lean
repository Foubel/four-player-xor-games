import Four.GlobalMean

/-! Extension of a local quadratic correlation along an additive retraction. -/

noncomputable section
namespace Four
open scoped BigOperators ComplexConjugate Classical
open Finset Energy

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

namespace Global

lemma quad_translate (Q : A → Ang) (hQ : Quad Q) (u : A) :
    Quad (fun x => Q (x - u)) := by
  obtain ⟨C, hC⟩ := hQ
  have hd (x : A) : Q (x - u) = Q x + Q (-u) - Q 0 + C x (-u) := by
    rw [sub_eq_add_neg, ← hC]
    abel
  refine ⟨C, fun x y => ?_⟩
  dsimp only
  rw [hd, hd, hd, hd, map_add C, AddMonoidHom.add_apply, map_zero C,
    AddMonoidHom.zero_apply, ← hC x y]
  abel

lemma quad_pull (p : A →+ B) (Q : B → Ang) (hQ : Quad Q) (l : A →+ Ang) :
    Quad (fun x => Q (p x) + l x) := by
  obtain ⟨C, hC⟩ := hQ
  let D : Bi A :=
    { toFun := fun x => (C (p x)).comp p
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  refine ⟨D, fun x y => ?_⟩
  change Q (p (x+y)) + l (x+y) - (Q (p x) + l x) - (Q (p y) + l y) +
    (Q (p 0) + l 0) = C (p x) (p y)
  rw [← hC, map_add, map_add, map_zero, map_zero]
  abel

variable [Fintype A]

lemma global_of_coef (K : AddSubgroup A) (p : A →+ K) (hp : ∀ k : K, p k = k)
    (f : A → ℂ) (u : A) (Q : K → Ang) (hQ : Quad Q) (ξ : AddChar K ℂ) :
    ∃ P : A → Ang, Quad P ∧
      ‖coef (fun t : K => f (u + ↑t) * e (Q t)) ξ‖ ≤
        (K.index : ℝ) * ‖𝔼 x : A, f x * e (P x)‖ := by
  let F : A → ℂ := fun y => f (u+y) * e (Q (p y) - charAng ξ (p y))
  have he : coef (fun t : K => f (u + ↑t) * e (Q t)) ξ = 𝔼 t : K, F t := by
    refine expect_congr rfl fun t _ => ?_
    simp only [F, hp, e_sub, e_charAng, mul_assoc]
  obtain ⟨l, hl⟩ := subgroup_mean_le K F
  let L := l - (charAng ξ).comp p
  let P := fun x => Q (p (x - u)) + L (x - u)
  have he' : (𝔼 y, F y * e (l y)) = 𝔼 x, f x * e (P x) := by
    refine Fintype.expect_equiv (Equiv.addLeft u) _ _ fun y => ?_
    simp only [P, F, L, Equiv.coe_addLeft, add_sub_cancel_left,
      AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, mul_assoc, ← e_add]
    congr 2
    abel
  refine ⟨P, quad_translate _ (quad_pull p Q hQ L) u, ?_⟩
  rw [he, ← he']
  exact hl

end Global

variable [Fintype A]

theorem global_of_quad (K : AddSubgroup A) (p : A →+ K) (hp : ∀ k : K, p k = k)
    (f : A → ℂ) (u : A) (Q : K → Ang) (hQ : Quad Q)
    (g : K → ℂ) (hg : ∀ t, ‖g t‖ ≤ 1) :
    ∃ P : A → Ang, Quad P ∧
      (𝔼 h : K, ‖𝔼 t : K, (f (u + ↑(t+h)) * e (Q (t+h))) * conj (g t)‖ ^ 2) ≤
        ((K.index : ℝ) * ‖𝔼 x : A, f x * e (P x)‖) ^ 2 := by
  obtain ⟨ξ, hξ⟩ := exists_coef_ge_corr (fun t : K => f (u + ↑t) * e (Q t)) g hg
  obtain ⟨P, hP, h⟩ := Global.global_of_coef K p hp f u Q hQ ξ
  exact ⟨P, hP, hξ.trans (pow_le_pow_left₀ (norm_nonneg _) h 2)⟩

end Four
