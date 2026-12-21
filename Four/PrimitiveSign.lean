import Four.Base

/-! Local phase corrections converting the complex four-party target into a sign. -/
noncomputable section
namespace Four

variable {A : Type} [AddCommGroup A]

/-- Every angle has a half. No additive choice of halves is needed. -/
private theorem angle_halves : ∃ f : Ang → Ang, ∀ t, f t + f t = t := by
  let : DivisibleBy Ang ℕ := AddGroup.divisibleByNatOfDivisibleByInt Ang
  refine ⟨fun t => DivisibleBy.div t (2 : ℕ), fun t => ?_⟩
  rw [← two_nsmul]
  exact DivisibleBy.div_cancel _ (by decide)

private theorem exp_sum_four (f : Fin 4 → Ang) :
    e (∑ i, f i) = ∏ i, e (f i) := by
  simp [Fin.sum_univ_succ, Fin.prod_univ_succ, e_add]

/-- Choose unit local multipliers whose product with the global phase is real
and has square one, using only the two coordinate questions to absorb a character. -/
theorem obtain_sign (T : A →+ A) (b : Fin 4 → Bi A) (Q : A × A → Ang)
    (hQ0 : Q 0 = 0)
    (hQ : ∀ v w, Q (v + w) - Q v - Q w = -(∑ i, b i (proj T i v) (proj T i w))) :
    ∃ α : Fin 4 → A → ℂ, (∀ i x, ‖α i x‖ = 1) ∧
      ∀ v, Sign (e (Q v) * ∏ i, α i (proj T i v)) := by
  let B (v w : A × A) := ∑ i, b i (proj T i v) (proj T i w)
  have hsym (v w : A × A) : B v w = B w v := by
    apply neg_injective
    rw [show -B v w = _ from (hQ v w).symm, show -B w v = _ from (hQ w v).symm, add_comm v w]
    abel
  have hadd (v w : A × A) : B (v + w) (v + w) =
      B v v + B v w + (B w v + B w w) := by
    simp only [B, map_add, AddMonoidHom.add_apply, Finset.sum_add_distrib]
    abel
  have hQadd (v w : A × A) : Q (v + w) = Q v + Q w - B v w := by
    rw [sub_eq_add_neg, show -B v w = _ from (hQ v w).symm]
    abel
  let L : A × A →+ Ang :=
    { toFun := fun v => Q v + Q v + B v v
      map_zero' := by simp [hQ0, B]
      map_add' := by
        intro v w
        rw [hadd, hQadd, hsym w v]
        abel }
  let l : Fin 4 → A → Ang := ![fun x => L (x, 0), fun y => L (0, y), 0, 0]
  have hl (v : A × A) : ∑ i, l i (proj T i v) = L v := by
    simp [Fin.sum_univ_succ, l, proj, ← map_add]
  obtain ⟨f, hf⟩ := angle_halves
  let r (i : Fin 4) (x : A) := f (b i x x - l i x)
  refine ⟨fun i x => e (r i x), fun _ _ => norm_e _, fun v => ?_⟩
  apply sq_eq_one_iff.mp
  rw [← exp_sum_four, ← e_add, sq, ← e_add, add_add_add_comm,
    ← Finset.sum_add_distrib]
  simp only [r, hf, Finset.sum_sub_distrib, hl]
  change e (Q v + Q v + (B v v - (Q v + Q v + B v v))) = 1
  rw [show Q v + Q v + (B v v - (Q v + Q v + B v v)) = 0 by abel, e_zero]

end Four
