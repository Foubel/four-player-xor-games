import Four.BinaryQuantumWord

/-! Simultaneous residual control from a supremum of one on a finite
support with strictly positive clause weights. -/
noncomputable section
namespace Four.BinaryQuantum

variable {E : Type} [AddCommGroup E] [Fintype E] {W : Fin 4 → Type}
  [∀ i, AddCommGroup (W i)] {P : ∀ i, E →+ W i} {s : E → ℂ} {p : E → ℝ}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Strategy.mean_residual_sq (D : Strategy W H)
    (P : ∀ i, E →+ W i) (s : E → ℂ) (hmass : ∑ e, p e = 1) (hs : ∀ e, Sign (s e)) :
    ∑ e, p e * D.residual P s e ^ 2 = 4 * (1 - ∑ e, p e * D.win P s e) :=
  D.triple.mean_residual_sq (P 0) (P 1) (fun e => (P 2 e, P 3 e)) s hmass hs

theorem SupOne.approx (h : SupOne P s p) (hp : ∀ e, 0 < p e)
    (hmass : ∑ e, p e = 1) (hs : ∀ e, Sign (s e)) : Approx P s := by
  intro ε hε
  obtain ⟨e₀, _, hmin⟩ := Finset.exists_min_image Finset.univ p Finset.univ_nonempty
  have hδ : 0 < p e₀ * ε^2 / 4 :=
    div_pos (mul_pos (hp e₀) (sq_pos_of_pos hε)) (by norm_num)
  obtain ⟨H, q, i, D, hD⟩ := h _ hδ
  refine ⟨H, q, i, D, ?_⟩
  intro e
  have hsingle : p e * D.residual P s e ^ 2 ≤ ∑ t, p t * D.residual P s t ^ 2 :=
    Finset.single_le_sum (fun t _ => mul_nonneg (hp t).le (sq_nonneg _)) (Finset.mem_univ e)
  rw [D.mean_residual_sq P s hmass hs] at hsingle
  have hmul := mul_le_mul_of_nonneg_right (hmin e (Finset.mem_univ e)) (sq_nonneg ε)
  apply (sq_le_sq₀ (norm_nonneg _) hε.le).mp
  apply le_of_mul_le_mul_left _ (hp e)
  exact hsingle.trans ((show 4 * (1 - ∑ t, p t * D.win P s t) ≤ p e₀ * ε^2 by
    linarith only [hD]).trans hmul)

end Four.BinaryQuantum
