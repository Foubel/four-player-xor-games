import Four.CSDef

/-! The qualitative input for quadratic replacement. The correlation threshold
is uniform in all finite abelian groups of exponent dividing 1024. -/

noncomputable section
namespace Four
open scoped BigOperators

def UniformInverseU3 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧ ∀ (G : Type) [AddCommGroup G] [Fintype G],
    (∀ x : G, (1024 : ℕ) • x = 0) → ∀ f : G → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    δ ^ 8 ≤ u3 f → ∃ Q : G → Ang, Quad Q ∧ ε < ‖𝔼 x : G, f x * e (-Q x)‖

theorem Quad.neg {A : Type} [AddCommGroup A] {P : A → Ang} (hp : Quad P) :
    Quad (fun x => -P x) := by
  obtain ⟨B, hB⟩ := hp
  refine ⟨-B, fun x y => ?_⟩
  rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, ← hB]
  simp only [sub_eq_add_neg, neg_add, neg_neg]

end Four
