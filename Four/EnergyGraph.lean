import Four.EnergyBasic
import Mathlib.Combinatorics.Additive.Energy

/-! Counting additive quadruples by averaging the character on a parallelogram. -/

noncomputable section
namespace Four.Energy
open scoped BigOperators ComplexConjugate Classical
open Finset

variable {A : Type} [AddCommGroup A]

def graph (H : Finset A) (ξ : A → AddChar A ℂ) : Finset (A × AddChar A ℂ) :=
  H.image (fun h => (h, ξ h))

lemma graph_mem {H : Finset A} {ξ : A → AddChar A ℂ} {h : A} (hh : h ∈ H) :
    (h, ξ h) ∈ graph H ξ :=
  mem_image.mpr ⟨h, hh, rfl⟩

lemma graph_inj (H : Finset A) (ξ : A → AddChar A ℂ) :
    Set.InjOn Prod.fst (↑(graph H ξ) : Set (A × AddChar A ℂ)) := by
  intro p hp q hq he
  obtain ⟨h, _, rfl⟩ := mem_image.mp hp
  obtain ⟨k, _, rfl⟩ := mem_image.mp hq
  change h = k at he
  rw [he]

def good (H : Finset A) (ξ : A → AddChar A ℂ) (h k x : A) : Prop :=
  x+k+h ∈ H ∧ x+k ∈ H ∧ x+h ∈ H ∧ x ∈ H ∧
  ξ (x+k) + ξ (x+h) = ξ (x+k+h) + ξ x

def masked (H : Finset A) (ξ : A → AddChar A ℂ) (t h : A) : ℂ :=
  if h ∈ H then conj (ξ h t) else 0

variable [Fintype A]

lemma good_card (H : Finset A) (ξ : A → AddChar A ℂ) :
    #{p : A × A × A | good H ξ p.1 p.2.1 p.2.2} ≤ addEnergy (graph H ξ) (graph H ξ) := by
  let z := fun a => (a, ξ a)
  let q := fun p : A × A × A =>
    let h := p.1
    let k := p.2.1
    let x := p.2.2
    ((z (x+k), z (x+k+h)), (z (x+h), z x))
  refine card_le_card_of_injOn q ?_ ?_
  · rintro ⟨h, k, x⟩ hp
    obtain ⟨h1, h2, h3, h4, he⟩ := (mem_filter.mp hp).2
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_product.mpr ⟨graph_mem h2, graph_mem h1⟩,
      mem_product.mpr ⟨graph_mem h3, graph_mem h4⟩⟩, ?_⟩
    exact Prod.ext (show x+k+(x+h) = x+k+h+x by abel) he
  · rintro ⟨h, k, x⟩ _ ⟨h', k', x'⟩ _ he
    have hx : x = x' := congrArg (fun t => t.2.2.1) he
    have hk : x+k = x'+k' := congrArg (fun t => t.1.1.1) he
    have hh : x+h = x'+h' := congrArg (fun t => t.2.1.1) he
    subst x'
    rw [add_left_cancel hk, add_left_cancel hh]

lemma orthog (ψ : AddChar A ℂ) : (𝔼 t, ψ t) = if ψ = 0 then 1 else 0 := by
  simp [Fintype.expect_eq_sum_div_card, AddChar.sum_eq_ite, ite_div]

lemma masked_good (H : Finset A) (ξ : A → AddChar A ℂ) (h k x : A) :
    (𝔼 t, dMul k (dMul h (masked H ξ t)) x).re = if good H ξ h k x then 1 else 0 := by
  by_cases h1 : x+k+h ∈ H
  swap
  · simp [good, dMul, masked, h1]
  by_cases h2 : x+k ∈ H
  swap
  · simp [good, dMul, masked, h2]
  by_cases h3 : x+h ∈ H
  swap
  · simp [good, dMul, masked, h3]
  by_cases h4 : x ∈ H
  swap
  · simp [good, dMul, masked, h4]
  let ψ := ξ (x+k) + ξ (x+h) - (ξ (x+k+h) + ξ x)
  have he : (𝔼 t, dMul k (dMul h (masked H ξ t)) x) = 𝔼 t, ψ t := by
    refine expect_congr rfl fun t _ => ?_
    simp only [dMul, masked, h1, h2, h3, h4, ite_true, ψ, AddChar.sub_apply,
      AddChar.map_neg_eq_conj, AddChar.add_apply, map_mul, starRingEnd_apply, star_star]
    ring
  rw [he, orthog]
  simp [good, h1, h2, h3, h4, ψ, sub_eq_zero, apply_ite Complex.re]

lemma mean_masked (H : Finset A) (ξ : A → AddChar A ℂ) :
    (𝔼 t, u2 (masked H ξ t)) =
      𝔼 h, 𝔼 k, 𝔼 x, if good H ξ h k x then (1 : ℝ) else 0 := by
  have he : (𝔼 t, u2 (masked H ξ t)) =
      (𝔼 t, 𝔼 h, 𝔼 k, 𝔼 x, dMul k (dMul h (masked H ξ t)) x).re := by
    simp only [← u2_eq, ← Complex.ofReal_expect, Complex.ofReal_re]
  rw [he, expect_comm, Complex.re_expect]
  refine expect_congr rfl fun h _ => ?_
  rw [expect_comm, Complex.re_expect]
  refine expect_congr rfl fun k _ => ?_
  rw [expect_comm, Complex.re_expect]
  exact expect_congr rfl fun x _ => masked_good H ξ h k x

lemma masked_le_energy (H : Finset A) (ξ : A → AddChar A ℂ) :
    (𝔼 t, u2 (masked H ξ t)) * (Fintype.card A : ℝ)^3 ≤
      (addEnergy (graph H ξ) (graph H ξ) : ℝ) := by
  simp_rw [mean_masked, ← expect_product']
  have hA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  rw [
    univ_product_univ, univ_product_univ, Fintype.expect_eq_sum_div_card,
    Fintype.card_prod, Fintype.card_prod, sum_boole]
  rw [Nat.cast_mul, Nat.cast_mul, ← mul_assoc, ← pow_two, ← pow_succ,
    div_mul_cancel₀ _ (by positivity)]
  exact_mod_cast good_card H ξ

/-- Keep the full mean square on the selected set of directions. -/
def selected (H : Finset A) (ξ : A → AddChar A ℂ) (f : A → ℂ) : ℝ :=
  𝔼 h, if h ∈ H then ‖coef (dMul h f) (ξ h)‖ ^ 2 else 0

lemma selected_eq (H : Finset A) (ξ : A → AddChar A ℂ) (f : A → ℂ) :
    (selected H ξ f : ℂ) =
      𝔼 t, 𝔼 h, (𝔼 x, dMul h (dMul t f) x) * masked H ξ t h := by
  rw [selected, expect_comm, Complex.ofReal_expect]
  refine expect_congr rfl fun h _ => ?_
  by_cases hh : h ∈ H
  · rw [ite_eq_left hh, ← deriv_coef]
    unfold coef
    refine expect_congr rfl fun t _ => ?_
    simp only [masked, ite_eq_left hh, deriv_comm f h t]
  · simp [hh, masked]

lemma selected_le_energy (H : Finset A) (ξ : A → AddChar A ℂ)
    (f : A → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    (selected H ξ f) ^ 4 * (Fintype.card A : ℝ) ^ 3 ≤
      (addEnergy (graph H ξ) (graph H ξ) : ℝ) := by
  have hn : 0 ≤ selected H ξ f := by
    refine expect_nonneg fun h _ => ?_
    split <;> positivity
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (masked_le_energy H ξ)
  rw [← abs_of_nonneg hn, ← Real.norm_eq_abs, ← Complex.norm_real, selected_eq]
  refine le_trans (pow_four_mean_le _) (expect_le_expect fun t _ => ?_)
  exact trilinear_le (dMul t f) (masked H ξ t) (norm_deriv_le hf t)

lemma selected_lower (f : A → ℂ) (ξ : A → AddChar A ℂ) (δ : ℝ)
    (hδ : 0 < δ) (hξ : δ ≤ 𝔼 h, ‖coef (dMul h f) (ξ h)‖ ^ 2) :
    ∃ H : Finset A, (∀ h ∈ H, δ / 2 ≤ ‖coef (dMul h f) (ξ h)‖ ^ 2) ∧
        δ / 2 ≤ selected H ξ f := by
  let c := fun h => ‖coef (dMul h f) (ξ h)‖ ^ 2
  let H := univ.filter (fun h => δ / 2 ≤ c h)
  refine ⟨H, fun h hh => (mem_filter.mp hh).2, ?_⟩
  have hc : (𝔼 h, c h) ≤ (𝔼 h, ((if h ∈ H then c h else 0) + δ / 2)) := by
    refine expect_le_expect fun h _ => ?_
    by_cases hh : h ∈ H
    · rw [ite_eq_left hh]
      exact le_add_of_nonneg_right (by positivity)
    · rw [ite_eq_right hh, zero_add]
      exact le_of_not_ge (fun h' => hh (mem_filter.mpr ⟨mem_univ _, h'⟩))
  rw [expect_add_distrib, Fintype.expect_const] at hc
  change δ / 2 ≤ 𝔼 h, if h ∈ H then c h else 0
  linarith only [hξ.trans hc]

end Four.Energy
