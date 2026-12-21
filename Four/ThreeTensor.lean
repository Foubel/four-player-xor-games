import Four.ThreeTensorBias
import Four.ThreeRound

/-! Three finite tensor factors cannot yield entangled bias one and
arbitrarily small classical bias. Both biases are signed suprema.
Zero-probability clauses may be retained in the indexing set. -/
noncomputable section
namespace Four.Three.Tensor
open scoped BigOperators Classical

variable {E X Y Z : Type} [Fintype E]
  {a : E → X} {b : E → Y} {c : E → Z} {s : E → ℂ} {p : E → ℝ}

/-- Discarding zero-weight indices preserves every weighted sum. -/
private theorem support_sum (hp : ∀ i, 0 ≤ p i) (g : E → ℝ) (hg : ∀ i, p i = 0 → g i = 0) :
    ∑ i : {i // 0 < p i}, g i.val = ∑ i, g i := by
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
  intro i hi
  apply hg i
  exact le_antisymm (le_of_not_gt (fun h => hi ⟨⟨i,h⟩,rfl⟩)) (hp i)

/-- The finite array hypotheses alone imply the classical bound; the
state and the three dimensions may vary with the requested precision. -/
theorem SupOne.classical (h : SupOne a b c s p) (hp : ∀ i, 0 ≤ p i)
    (hmass : ∑ i, p i = 1) (hs : ∀ i, Sign (s i)) :
    ∃ (f : X → ℝ) (g : Y → ℝ) (k : Z → ℝ),
      (∀ x, f x = 1 ∨ f x = -1) ∧ (∀ y, g y = 1 ∨ g y = -1) ∧
      (∀ z, k z = 1 ∨ k z = -1) ∧
      (1 : ℝ) / 2 ≤ ∑ i, p i * ((s i).re * f (a i) * g (b i) * k (c i)) := by
  let L := {i // 0 < p i}
  let j : L → E := Subtype.val
  have hm : ∑ i, (p ∘ j) i = 1 := (support_sum hp p fun _ hi => hi).trans hmass
  have hL : Three.SupOne (a ∘ j) (b ∘ j) (c ∘ j) (s ∘ j) (p ∘ j) := by
    intro δ hδ
    obtain ⟨H,n,m,D,hD⟩ := h.commuting hmass δ hδ
    refine ⟨H,n,m,D,?_⟩
    exact hD.trans_eq (support_sum hp (fun i => p i * D.win a b c s i)
      (fun i hi => by rw [hi, zero_mul])).symm
  obtain ⟨f,g,k,hf,hg,hk,he⟩ := hL.classical (fun i => i.property) hm (fun i => hs (j i))
  refine ⟨f,g,k,hf,hg,hk,he.trans_eq ?_⟩
  exact support_sum hp (fun i => p i * ((s i).re * f (a i) * g (b i) * k (c i)))
    fun i hi => by rw [hi, zero_mul]

/-- The signed mean of a given classical strategy, with real part
taken after summation as in the four-player convention. -/
def classicalValue (a : E → X) (b : E → Y) (c : E → Z) (s : E → ℂ) (p : E → ℝ)
    (f : X → ℂ) (g : Y → ℂ) (k : Z → ℂ) : ℝ :=
  (∑ i, (p i : ℂ) * (s i * f (a i) * g (b i) * k (c i))).re

theorem classicalValue_uniform (a : E → X) (b : E → Y) (c : E → Z) (s : E → ℂ)
    (f : X → ℂ) (g : Y → ℂ) (k : Z → ℂ) :
    classicalValue a b c s (fun _ => (Fintype.card E : ℝ)⁻¹) f g k =
      (𝔼 i, s i * f (a i) * g (b i) * k (c i)).re := by
  rw [classicalValue, ← Finset.mul_sum, Fintype.expect_eq_sum_div_card, div_eq_mul_inv,
      Complex.ofReal_inv, Complex.ofReal_natCast, mul_comm]

def classicalValues (a : E → X) (b : E → Y) (c : E → Z) (s : E → ℂ) (p : E → ℝ) : Set ℝ :=
  {t | ∃ (f : X → ℂ) (g : Y → ℂ) (k : Z → ℂ),
    (∀ x, Sign (f x)) ∧ (∀ y, Sign (g y)) ∧ (∀ z, Sign (k z)) ∧
    t = classicalValue a b c s p f g k}

def classicalBias (a : E → X) (b : E → Y) (c : E → Z) (s : E → ℂ) (p : E → ℝ) : ℝ :=
  sSup (classicalValues a b c s p)

private theorem norm_sign {z : ℂ} (hz : Sign z) : ‖z‖ = 1 := by
  rcases hz with rfl | rfl <;> simp

theorem classical_upper (a : E → X) (b : E → Y) (c : E → Z)
    (hp : ∀ i, 0 ≤ p i) (hmass : ∑ i, p i = 1) (hs : ∀ i, Sign (s i)) :
    1 ∈ upperBounds (classicalValues a b c s p) := by
  rintro _ ⟨f,g,k,hf,hg,hk,rfl⟩
  rw [classicalValue, Complex.re_sum]
  refine le_trans ?_ hmass.le
  apply Finset.sum_le_sum
  intro i _
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hp i), norm_sign (hs i), norm_sign (hf _), norm_sign (hg _),
      norm_sign (hk _), one_mul, one_mul, one_mul, mul_one]

private theorem cast_sign {x : ℝ} (h : x = 1 ∨ x = -1) : Sign (x : ℂ) := by
  rcases h with rfl | rfl <;> simp [Sign]

/-- The explicit signs furnished by rounding are witnesses in the
signed classical value set. -/
theorem SupOne.witness (h : SupOne a b c s p) (hp : ∀ i, 0 ≤ p i)
    (hmass : ∑ i, p i = 1) (hs : ∀ i, Sign (s i)) :
    ∃ t ∈ classicalValues a b c s p, (1 : ℝ) / 2 ≤ t := by
  obtain ⟨f,g,k,hf,hg,hk,he⟩ := h.classical hp hmass hs
  refine ⟨_, ⟨fun x => f x, fun y => g y, fun z => k z,
    fun x => cast_sign (hf x), fun y => cast_sign (hg y), fun z => cast_sign (hk z), rfl⟩,
    he.trans_eq ?_⟩
  rw [classicalValue, Complex.re_sum]
  apply Fintype.sum_congr
  intro i
  simp [Complex.mul_re]

/-- In the finite tensor convention, entangled bias one forces a
classical signed supremum of at least one half. -/
theorem classicalBias_ge_half (h : entangledBias a b c s p = 1) (hp : ∀ i, 0 ≤ p i)
    (hmass : ∑ i, p i = 1) (hs : ∀ i, Sign (s i)) :
    (1 : ℝ) / 2 ≤ classicalBias a b c s p := by
  obtain ⟨t,ht,he⟩ := (SupOne.of_eq_one h).witness hp hmass hs
  exact he.trans (le_csSup ⟨1, classical_upper a b c hp hmass hs⟩ ht)

open Filter Topology

/-- Even if the clauses, their distribution and all three question sets
change with n, no sequence of these games has supremal entangled bias one
at each n and a classical bias tending to zero. -/
theorem no_separation {L U V W : ℕ → Type} [∀ n, Fintype (L n)]
    {a : ∀ n, L n → U n} {b : ∀ n, L n → V n} {c : ∀ n, L n → W n}
    {s : ∀ n, L n → ℂ} {p : ∀ n, L n → ℝ}
    (h : ∀ n, entangledBias (a n) (b n) (c n) (s n) (p n) = 1)
    (hp : ∀ n i, 0 ≤ p n i) (hmass : ∀ n, ∑ i, p n i = 1) (hs : ∀ n i, Sign (s n i)) :
    ¬ Tendsto (fun n => classicalBias (a n) (b n) (c n) (s n) (p n)) atTop (𝓝 0) := by
  intro hlim
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hlim ((1 : ℝ) / 2) (by norm_num)).exists
  rw [Real.dist_eq, sub_zero] at hn
  exact (not_lt_of_ge ((classicalBias_ge_half (h n) (hp n) (hmass n) (hs n)).trans
    (le_abs_self _))) hn

end Four.Three.Tensor
