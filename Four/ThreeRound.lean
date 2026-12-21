import Four.ThreeFreeGlobal
import Four.ThreeRoundTable

/-! Classical rounding for arbitrary finite clause distributions. The
sixteen deterministic strategies have exactly half the total mass as
their mean signed score. In particular one is at least that good. -/
noncomputable section
namespace Four.Three
open Round

variable {E X Y Z : Type} [Fintype E] {a : E → X} {b : E → Y} {c : E → Z}
  {p : E → ℝ} {s : E → ℂ}

/-- For phases factoring the signs, a deterministic local strategy with
bias at least one half exists for every distribution of the clauses. -/
theorem phase_classical (p : E → ℝ) (hmass : ∑ i, p i = 1) (hs : ∀ i, Sign (s i))
    (u : X → Ang) (v : Y → Ang) (w : Z → Ang)
    (hp : ∀ i, Four.e (u (a i) + v (b i) + w (c i)) = s i) :
    ∃ (f : X → ℝ) (g : Y → ℝ) (k : Z → ℝ),
      (∀ x, f x = 1 ∨ f x = -1) ∧ (∀ y, g y = 1 ∨ g y = -1) ∧
      (∀ z, k z = 1 ∨ k z = -1) ∧
      (1 : ℝ) / 2 ≤ ∑ i, p i * ((s i).re * f (a i) * g (b i) * k (c i)) := by
  let f (d : ZMod 4 × ZMod 4) (x : X) := out (lower (u x) + d.1)
  let g (d : ZMod 4 × ZMod 4) (y : Y) := out (lower (v y) + d.2)
  let k (d : ZMod 4 × ZMod 4) (z : Z) := out (strictLower (w z) - d.1 - d.2)
  let score (d : ZMod 4 × ZMod 4) (i : E) :=
    (s i).re * f d (a i) * g d (b i) * k d (c i)
  have he (i : E) : ∑ d, score d i = 8 :=
    signed_sum (u (a i)) (v (b i)) (w (c i)) (s i) (hs i) (hp i)
  have hsum : ∑ _d : ZMod 4 × ZMod 4, (1 : ℝ) / 2 ≤ ∑ d, ∑ i, p i * score d i := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, he]
    rw [← Finset.sum_mul, hmass]
    norm_num [Finset.sum_const, Fintype.card_prod, ZMod.card]
  obtain ⟨d, _, hd⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨f d, g d, k d, fun _ => out_sign _, fun _ => out_sign _, fun _ => out_sign _, hd⟩

/-- Supremal quantum value one forces classical bias at least one half. -/
theorem SupOne.classical (h : SupOne a b c s p) (hp : ∀ i, 0 < p i)
    (hmass : ∑ i, p i = 1) (hs : ∀ i, Sign (s i)) :
    ∃ (f : X → ℝ) (g : Y → ℝ) (k : Z → ℝ),
      (∀ x, f x = 1 ∨ f x = -1) ∧ (∀ y, g y = 1 ∨ g y = -1) ∧
      (∀ z, k z = 1 ∨ k z = -1) ∧
      (1 : ℝ) / 2 ≤ ∑ i, p i * ((s i).re * f (a i) * g (b i) * k (c i)) := by
  obtain ⟨u, v, w, hu⟩ := (h.approx hp hmass hs).phase hs
  exact phase_classical p hmass hs u v w hu

end Four.Three
