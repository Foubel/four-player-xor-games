import Four.Targets
import Four.Cross
import Four.Quantum

/-! The finite-dimensional strategy and the obstruction for quadratic tests
are proved together, before using any inverse theorem. -/
noncomputable section
namespace Four
open scoped BigOperators Classical

variable {d : ℕ}

def Structured (G : Instance d) : Prop :=
  PerfectExt (proj G.T) G.s ∧
  ∃ Q : G.A × G.A → Ang, Quad Q ∧
    (∀ R : Fin 4 → G.A → Ang, (∀ i, Quad (R i)) →
      ‖𝔼 v, e (Q v + ∑ j, R j (proj G.T j v))‖ < (2:ℝ)^(-(d:ℝ)/384)) ∧
    (∀ b : ℝ, BiasBound (proj G.T) (fun v => e (Q v)) b → BiasBound (proj G.T) G.s b)

theorem absorb {A : Type} [AddCommGroup A] [Fintype A]
    {P : Fin 4 → A × A →+ A} {ρ : A × A → ℂ} {b : ℝ}
    (α : Fin 4 → A → ℂ) (hα : ∀ i u, ‖α i u‖ = 1)
    (h : BiasBound P ρ b) :
    BiasBound P (fun v => ρ v * ∏ i, α i (P i v)) b := by
  intro f hf
  have he := h (fun i u => α i u * f i u)
    (fun i x => by rw [norm_mul, hα, one_mul]; exact hf i x)
  simpa only [Finset.prod_mul_distrib, mul_assoc] using he

theorem realization (d : ℕ) (hd : 0 < d) (he : Even d) :
    ∃ G : Instance d, Structured G := by
  obtain ⟨T,ω,H⟩ := Layers.obstruction_exists d hd he
  obtain ⟨b,Q,α,h⟩ := H.lift
  let s := fun v => e (Q v) * ∏ i, α i (proj T i v)
  have hext : PerfectExt (proj T) s :=
    quantum_perfect_ext H.pairs b (fun v => e (Q v)) (fun v => norm_e _) h.cocycle
      α h.unit (fun _ => rfl) h.sign
  let G : Instance d := ⟨Layers.A d, inferInstance, inferInstance, Layers.card_A d,
    Layers.exp_A, Layers.order_A hd,T,s,h.sign,H.pairs,hext.perfect⟩
  exact ⟨G,hext,Q,⟨_,h.polar⟩,h.phase_bound H, fun _ => absorb α h.unit⟩

end Four
