import Four.QuantumThreeDef

/-! A sequence of strategies whose success tends to one has arbitrarily
small simultaneous clause residuals, for any strictly positive distribution
on the finite support. -/
noncomputable section
namespace Four.Three
open scoped BigOperators Classical InnerProductSpace

variable {E X Y Z : Type}
  {a : E → X} {b : E → Y} {c : E → Z} {s : E → ℂ}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Strategy.residual_sq (D : Strategy X Y Z H) (a : E → X) (b : E → Y)
    (c : E → Z) (s : E → ℂ) (e : E) (hs : Sign (s e)) :
    D.residual a b c s e ^ 2 = 4 * (1 - D.win a b c s e) := by
  unfold residual win
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), (D.clause a b c e).norm_map, D.norm_ψ]
  rcases hs with hs | hs <;> simp [hs, D.norm_ψ] <;> ring

variable [Fintype E] {p : E → ℝ}

theorem Strategy.mean_residual_sq (D : Strategy X Y Z H) (a : E → X) (b : E → Y)
    (c : E → Z) (s : E → ℂ) (hmass : ∑ e, p e = 1) (hs : ∀ e, Sign (s e)) :
    ∑ e, p e * D.residual a b c s e ^ 2 = 4 * (1 - ∑ e, p e * D.win a b c s e) := by
  conv_rhs => rhs; lhs; rw [← hmass]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Fintype.sum_congr
  intro e
  rw [D.residual_sq a b c s e (hs e)]
  ring

theorem SupOne.approx (h : SupOne a b c s p) (hp : ∀ e, 0 < p e)
    (hmass : ∑ e, p e = 1) (hs : ∀ e, Sign (s e)) : Approx a b c s := by
  intro ε hε
  have hn : (Finset.univ : Finset E).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hmass
    exact zero_ne_one hmass
  obtain ⟨e₀, _, hmin⟩ := Finset.exists_min_image Finset.univ p hn
  have hδ : 0 < p e₀ * ε^2 / 4 :=
    div_pos (mul_pos (hp e₀) (sq_pos_of_pos hε)) (by norm_num)
  obtain ⟨H, q, i, D, hD⟩ := h _ hδ
  refine ⟨H, q, i, D, ?_⟩
  intro e
  have hsingle : p e * D.residual a b c s e ^ 2 ≤ ∑ t, p t * D.residual a b c s t ^ 2 :=
    Finset.single_le_sum (fun t _ => mul_nonneg (hp t).le (sq_nonneg _)) (Finset.mem_univ e)
  rw [D.mean_residual_sq a b c s hmass hs] at hsingle
  have hmul := mul_le_mul_of_nonneg_right (hmin e (Finset.mem_univ e)) (sq_nonneg ε)
  apply (sq_le_sq₀ (norm_nonneg _) hε.le).mp
  apply le_of_mul_le_mul_left _ (hp e)
  exact hsingle.trans ((show 4 * (1 - ∑ t, p t * D.win a b c s t) ≤ p e₀ * ε^2 by
    linarith only [hD]).trans hmul)

end Four.Three
