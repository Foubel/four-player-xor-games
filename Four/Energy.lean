import Four.EnergyFourier
import Four.EnergyGraph

/-!
# Many additive quadruples in the graph of derivative frequencies

The parameter `δ` bounds the eighth moment from below. Keeping the average of the
selected squared coefficients gives an energy factor `(δ / 2) ^ 4`, which also
implies the factor in Green–Tao, Proposition 5.1.
-/

noncomputable section
namespace Four
open scoped BigOperators ComplexConjugate Classical
open Finset Energy

variable {A : Type} [AddCommGroup A] [Fintype A]

theorem u3_energy_sq (f : A → ℂ) (δ : ℝ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hδ : 0 < δ) (hu : δ ≤ u3 f) :
    ∃ S : Finset (A × AddChar A ℂ),
      (∀ z ∈ S, δ / 2 ≤ ‖𝔼 x, dMul z.1 f x * conj (z.2 x)‖ ^ 2) ∧
      S.card ≤ Fintype.card A ∧ Set.InjOn Prod.fst (↑S : Set (A × AddChar A ℂ)) ∧
      (δ / 2) ^ 4 * (Fintype.card A : ℝ) ^ 3 ≤ (addEnergy S S : ℝ) := by
  obtain ⟨ξ, hξ⟩ := exists_freq f hf
  obtain ⟨H, hH, hc⟩ := selected_lower f ξ δ hδ (hu.trans hξ)
  refine ⟨graph H ξ, ?_, ?_, graph_inj H ξ, ?_⟩
  · intro z hz
    obtain ⟨h, hh, rfl⟩ := mem_image.mp hz
    exact hH h hh
  · exact card_image_le.trans (card_le_univ H)
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hc 4)
      (by positivity)).trans (selected_le_energy H ξ f hf)

theorem u3_energy_strong (f : A → ℂ) (δ : ℝ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hδ : 0 < δ) (hu : δ ≤ u3 f) :
    ∃ S : Finset (A × AddChar A ℂ),
      (∀ z ∈ S, δ / 2 ≤ ‖𝔼 x, dMul z.1 f x * conj (z.2 x)‖) ∧
      S.card ≤ Fintype.card A ∧ Set.InjOn Prod.fst (↑S : Set (A × AddChar A ℂ)) ∧
      (δ / 2) ^ 4 * (Fintype.card A : ℝ) ^ 3 ≤ (addEnergy S S : ℝ) := by
  obtain ⟨S, hS, hcard, hinj, he⟩ := u3_energy_sq f δ hf hδ hu
  refine ⟨S, ?_, hcard, hinj, he⟩
  intro z hz
  refine (hS z hz).trans ?_
  rw [sq]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_coef_le_one (norm_deriv_le hf z.1) z.2)

theorem u3_energy (f : A → ℂ) (δ : ℝ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hu : δ ≤ u3 f) :
    ∃ S : Finset (A × AddChar A ℂ),
      (∀ z ∈ S, δ / 2 ≤ ‖𝔼 x, dMul z.1 f x * conj (z.2 x)‖) ∧
      S.card ≤ Fintype.card A ∧ Set.InjOn Prod.fst (↑S : Set (A × AddChar A ℂ)) ∧
      (δ ^ 8 / 256) * (Fintype.card A : ℝ) ^ 3 ≤ (addEnergy S S : ℝ) := by
  obtain ⟨S, hS, hcard, hinj, he⟩ := u3_energy_strong f δ hf hδ hu
  refine ⟨S, hS, hcard, hinj, le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) he⟩
  rw [show δ ^ 8 / 256 = (δ / 2) ^ 4 * (δ / 2) ^ 4 by ring]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by linarith))

end Four
