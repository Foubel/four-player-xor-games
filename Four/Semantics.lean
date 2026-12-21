import Four.Question
import Four.EnergyBasic

/-! Pairwise independence, binary classical strategies and the real
eighth moment. These lemmas keep the conventions of the paper explicit. -/
noncomputable section
namespace Four
open scoped BigOperators Classical
open Quantum
variable {A : Type} [AddCommGroup A] [Fintype A]
  {P : Fin 4 → A × A →+ A} {s : A × A → ℂ}

/-- This is independence and uniformity for arbitrary tests on a pair. -/
theorem PairBij.uniform (h : PairBij P) {i j : Fin 4} (hij : i ≠ j) (F : A → A → ℝ) :
    (𝔼 v, F (P i v) (P j v)) = 𝔼 x, 𝔼 y, F x y := by
  let e := Equiv.ofBijective _ (h i j hij)
  calc
    _ = 𝔼 z : A × A, F z.1 z.2 :=
      Fintype.expect_equiv e _ _ (fun _ => rfl)
    _ = _ := Finset.expect_product _ _ (fun z : A × A => F z.1 z.2)

theorem PairBij.independence (h : PairBij P) {i j : Fin 4} (hij : i ≠ j) (f g : A → ℝ) :
    (𝔼 v, f (P i v) * g (P j v)) = (𝔼 x, f x) * 𝔼 y, g y := by
  rw [h.uniform hij (fun x y => f x * g y)]
  simp_rw [← Finset.mul_expect, ← Finset.expect_mul]

def payoff (P : Fin 4 → A × A →+ A) (s : A × A → ℂ) (t : Fin 4 → A → Bool) : ℝ :=
  (𝔼 v, s v * ∏ i : Fin 4, bitSign (t i (P i v))).re

/-- No relaxation to complex outputs is hidden in the definition of the bias. -/
theorem classicalValues_eq_range (P : Fin 4 → A × A →+ A) (s : A × A → ℂ) :
    classicalValues P s = Set.range (payoff P s) := by
  ext r
  constructor
  · rintro ⟨f,hf,rfl⟩
    let t := fun i x => decide (f i x = 1)
    have ht (i x) : bitSign (t i x) = f i x := by
      rcases hf i x with h|h <;> norm_num [t,bitSign,h]
    exact ⟨t,by simp only [payoff, ht]⟩
  · rintro ⟨t,rfl⟩
    exact ⟨fun i x => bitSign (t i x), fun i x => by
      change Sign (bitSign (t i x))
      cases t i x <;> simp [bitSign,Sign], rfl⟩

theorem classical_max (P : Fin 4 → A × A →+ A) (s : A × A → ℂ) :
    (∃ t, payoff P s t = classicalBias P s) ∧ (∀ t, payoff P s t ≤ classicalBias P s) := by
  unfold classicalBias
  rw [classicalValues_eq_range]
  have hs := Set.finite_range (payoff P s)
  exact ⟨(Set.range_nonempty _).csSup_mem hs,
    fun t => le_csSup hs.bddAbove (Set.mem_range_self t)⟩

theorem shared_randomness {ι : Type} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1) (t : ι → Fin 4 → A → Bool) :
    ∑ i, p i * payoff P s (t i) ≤ classicalBias P s :=
  calc
    _ ≤ ∑ i, p i * classicalBias P s := Finset.sum_le_sum
      (fun i _ => mul_le_mul_of_nonneg_left ((classical_max P s).2 _) (hp i))
    _ = _ := by rw [← Finset.sum_mul, hm, one_mul]

theorem u3_real_nonneg (f : A → ℂ) :
    0 ≤ u3 f ∧ (u3 f : ℂ) =
      𝔼 h, 𝔼 k, 𝔼 l, 𝔼 x, dMul l (dMul k (dMul h f)) x := by
  rw [Energy.u3_eq]
  constructor
  · unfold Energy.u2
    positivity
  · simp_rw [Complex.ofReal_expect, Energy.u2_eq]

end Four
