import Four.MixedLatticeWord
import Four.BinaryFreePhase
import Four.Cross
import Four.CSStrict

/-! Strictness of the inclusion of the ordered relations in the signed marginal
kernel for every lift of a mixed-torsion obstruction. -/

namespace Four.Lift
open BinaryFree
open scoped BigOperators

variable {A : Type} [AddCommGroup A] [Fintype A] {d : ℕ} {T : A →+ A} {ω : Bi A}
  {b : Fin 4 → Bi A} {Q : A × A → Ang} {α : Fin 4 → A → ℂ}

/-- If Q were a sum of local angles, their negatives would give bias one.
The strict bound applies to these tests even though they need not be quadratic. -/
theorem no_local_sum (h : Lift T ω b Q α) (H : Obstruction d T ω)
    (u : Fin 4 → A → Ang) (hu : ∀ v, ∑ i, u i (proj T i v) = Q v) : False := by
  have he : (2 : ℝ) ^ (-(d : ℝ) / 384) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) d])
  obtain ⟨r, hr, hbound⟩ := strict_bias_of_quad H.pairs (show Quad Q from ⟨_, h.polar⟩)
    (fun R hR => (h.phase_bound H R hR).trans_le he)
  let R : Fin 4 → A → Ang := fun i x => -u i x
  have hcancel (v : A × A) : Q v + ∑ i, R i (proj T i v) = 0 := by
    simp only [R, Finset.sum_neg_distrib, hu, add_neg_cancel]
  have htest := hbound (fun i => CS.phase (R i)) (fun _ _ => (norm_e _).le)
  change ‖CS.game (proj T) Q (fun i => CS.phase (R i))‖ ≤ r at htest
  rw [CS.phaseGame] at htest
  simp only [hcancel, e_zero, Fintype.expect_const, norm_one] at htest
  exact hr.not_ge htest

/-- A mixed-torsion lift enforces all ordered relations, yet it rules out equality
with the lattice of zero signed margins. -/
theorem lattice_strict (h : Lift T ω b Q α) (H : Obstruction d T ω) :
    O (W := fun _ => A) (proj T) ≠ K (W := fun _ => A) (proj T) := by
  intro heq
  obtain ⟨u, hu⟩ := phase_of_relation (W := fun _ => A) (proj T) heq
    (fun v => Multiplicative.ofAdd (Q v)) h.word
  exact h.no_local_sum H u hu

theorem lattice_lt (h : Lift T ω b Q α) (H : Obstruction d T ω) :
    O (W := fun _ => A) (proj T) < K (W := fun _ => A) (proj T) :=
  lt_of_le_of_ne (O_le_K _) (h.lattice_strict H)

end Four.Lift
