import Four.PerfectForm
import Four.MixedLattice
import Four.Power
import Four.Realization

/-! All algebraic requirements hold simultaneously, on the four prescribed
layers. This result is independent of the analytic inverse theorem. -/
noncomputable section
namespace Four.Layers
open BinaryFree
open scoped BigOperators Classical

variable {d : ℕ}

theorem invertible (M : Fin 4 → Fin 4 → IntMat d) :
    Function.Bijective (T M) ∧ Function.Bijective (T M - AddMonoidHom.id (A d)) := by
  constructor
  · apply Finite.injective_iff_bijective.mp
    exact (injective_iff_map_eq_zero _).mpr fun x hx => ker_or_fixed M x (Or.inl hx)
  · apply Finite.injective_iff_bijective.mp
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact ker_or_fixed M x (Or.inr (sub_eq_zero.mp hx))

theorem proposition_two (d : ℕ) (hd : 0 < d) (he : Even d) :
    ∃ (J : IntMat d) (M : Fin 4 → Fin 4 → IntMat d),
      Coeff J M ∧ Hard J M ∧
      Function.Bijective (T M) ∧ Function.Bijective (T M - AddMonoidHom.id (A d)) ∧
      Function.Bijective (form J) ∧ Obstruction d (T M) (form J) ∧
      (∀ x y, form J (T M x) y = form J x (T M y)) ∧
      (∀ D : A d →+ A d, (∀ x y, form J (D x) y + form J x (D y) = form J x y) →
        2 ^ d < (Nat.card ((T M).comp D - D.comp (T M)).range) ^ 96) ∧
      tEnd M ^ 4096 = Z ∧ orderOf (Z : AddMonoid.End (A d)) = 3 ∧
      O (W := fun _ => A d) (proj (T M)) < K (W := fun _ => A d) (proj (T M)) ∧
      ∃ (s : A d × A d → ℂ), (∀ v, Sign (s v)) ∧ PerfectExt (proj (T M)) s ∧
        ∃ Q : A d × A d → Ang, Quad Q ∧
          (∀ R : Fin 4 → A d → Ang, (∀ i, Quad (R i)) →
            ‖𝔼 v, e (Q v + ∑ j, R j (proj (T M) j v))‖ < (2:ℝ)^(-(d:ℝ)/384)) ∧
          (∀ b : ℝ, BiasBound (proj (T M)) (fun v => e (Q v)) b →
            BiasBound (proj (T M)) s b) := by
  obtain ⟨J,M,hJ,hM⟩ := coeff_exists d hd he
  have H := obstruction J M hJ hM
  obtain ⟨b,Q,α,h⟩ := H.lift
  refine ⟨J,M,hJ,hM,(invertible M).1,(invertible M).2,form_perfect J M hJ,
    H,H.adjoint,commutator_bound J M hJ hM,T_pow_4096 M,Z_order hd,h.lattice_lt H,
    fun v => e (Q v) * ∏ i, α i (proj (T M) i v), h.sign, ?_,
    Q,⟨_,h.polar⟩,h.phase_bound H,fun _ => absorb α h.unit⟩
  exact quantum_perfect_ext H.pairs b (fun v => e (Q v)) (fun v => norm_e _) h.cocycle
    α h.unit (fun _ => rfl) h.sign

end Four.Layers
