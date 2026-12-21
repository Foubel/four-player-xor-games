import Four.Energy

/-! The selected second moment also gives a lower bound for the graph size. -/

noncomputable section
namespace Four
open scoped BigOperators ComplexConjugate Classical
open Finset Energy

variable {A : Type} [AddCommGroup A] [Fintype A]

lemma Energy.selected_le_card (H : Finset A) (ξ : A → AddChar A ℂ)
    (f : A → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    selected H ξ f * (Fintype.card A : ℝ) ≤ ((graph H ξ).card : ℝ) := by
  have hi : Function.Injective (fun h => (h, ξ h)) := fun _ _ he => congrArg Prod.fst he
  rw [graph, card_image_of_injective H hi, mul_comm, selected, Fintype.card_mul_expect]
  calc
    _ ≤ ∑ h : A, if h ∈ H then (1 : ℝ) else 0 := by
      refine sum_le_sum fun h _ => ?_
      split
      · exact pow_le_one₀ (norm_nonneg _) (norm_coef_le_one (norm_deriv_le hf h) _)
      · exact le_rfl
    _ = _ := by simp

theorem u3_energy_sq_card (f : A → ℂ) (δ : ℝ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hδ : 0 < δ) (hu : δ ≤ u3 f) :
    ∃ S : Finset (A × AddChar A ℂ),
      (∀ z ∈ S, δ / 2 ≤ ‖𝔼 x, dMul z.1 f x * conj (z.2 x)‖ ^ 2) ∧
      S.card ≤ Fintype.card A ∧ (δ / 2) * Fintype.card A ≤ (S.card : ℝ) ∧
      Set.InjOn Prod.fst (↑S : Set (A × AddChar A ℂ)) ∧
      (δ / 2) ^ 4 * (Fintype.card A : ℝ) ^ 3 ≤ (addEnergy S S : ℝ) := by
  obtain ⟨ξ, hξ⟩ := exists_freq f hf
  obtain ⟨H, hH, hc⟩ := selected_lower f ξ δ hδ (hu.trans hξ)
  refine ⟨graph H ξ, ?_, ?_, ?_, graph_inj H ξ, ?_⟩
  · intro z hz
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hz
    exact hH h hh
  · exact card_image_le.trans (card_le_univ H)
  · exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans (selected_le_card H ξ f hf)
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 4)
      (by positivity)).trans (selected_le_energy H ξ f hf)

end Four
