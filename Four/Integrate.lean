import Four.IntegrateLocal
import Four.Global

/-! From the mean on the commuting radical to a global quadratic correlation. -/
noncomputable section
namespace Four
open scoped BigOperators ComplexConjugate Classical

variable {A : Type} [AddCommGroup A] [Fintype A]

/-- A direct factor K in the projection of the radical suffices. No section of the
projection as a group homomorphism, and no lost factor depending on |A|, is required. -/
theorem integrate_radical (H : AddSubgroup (A × AddChar A ℂ)) (K : AddSubgroup A)
    (p : A →+ K) (hp : ∀ k : K, p k = k)
    (hK : K ≤ (radical H).map (AddMonoidHom.fst _ _)) (f g : A → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    ∃ P : A → Ang, Quad P ∧
      radicalTheta H f g ≤ ((K.index : ℝ) * ‖𝔼 x : A, f x * e (P x)‖) ^ 2 := by
  obtain ⟨u,G,C,hG,hC,hlocal⟩ := local_of_radical H K hK f g hg
  obtain ⟨P,hP,hglobal⟩ := global_of_symm K p hp f hf u G hG C hC
  exact ⟨P,hP,hlocal.trans hglobal⟩

end Four
