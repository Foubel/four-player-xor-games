import Four.Realization
import Four.CSStrict
import Four.Decay

/-! A uniform exponential estimate. The effective large-size bound and
the finite compactness argument are intentionally distinct. -/
noncomputable section
namespace Four
open scoped BigOperators Classical

variable {d : ℕ}

theorem Structured.large {G : Instance d} (h : Structured G) (hd : decayCutoff ≤ d) :
    BiasBound (proj G.T) G.s ((2:ℝ)^(-decayRate * d)) := by
  obtain ⟨_,Q,hQ,hR,hα⟩ := h
  exact hα _ (quadratic_decay G.kills G.pairs hQ hR hd)

theorem Structured.strict {G : Instance d} (h : Structured G) :
    ∃ b : ℝ, b < 1 ∧ BiasBound (proj G.T) G.s b := by
  obtain ⟨_,Q,hQ,hR,hα⟩ := h
  have he : (2:ℝ) ^ (-(d:ℝ)/384) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith [(Nat.cast_nonneg (α:=ℝ) d)])
  obtain ⟨b,hb,hb'⟩ := strict_bias_of_quad G.pairs hQ (fun R h => lt_of_lt_of_le (hR R h) he)
  exact ⟨b, hb, hα b hb'⟩

def AtRate (d : ℕ) (r : ℝ) : Prop :=
  0 < d → Even d → ∃ G : Instance d, Structured G ∧ BiasBound (proj G.T) G.s ((2:ℝ)^(-r * d))

theorem AtRate.mono {r t : ℝ} (h : AtRate d r) (ht : t ≤ r) : AtRate d t := by
  intro hd he
  obtain ⟨G,hG,hB⟩ := h hd he
  refine ⟨G,hG,fun f hf => le_trans (hB f hf) ?_⟩
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_right (neg_le_neg ht) (Nat.cast_nonneg d)

theorem point_rate (d : ℕ) : ∃ c : ℝ, 0 < c ∧ AtRate d c := by
  by_cases h : 0 < d ∧ Even d
  · obtain ⟨G,hG⟩ := realization d h.1 h.2
    obtain ⟨b,hb,hs⟩ := hG.strict
    let a := max b (1/2)
    have ha : 0 < a := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1/2) (le_max_right _ _)
    have ha1 : a < 1 := max_lt hb (by norm_num)
    have ha0 := Real.log_neg ha ha1
    have hd : (0:ℝ) < d := by exact_mod_cast h.1
    have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let c := -Real.log a / ((d:ℝ) * Real.log 2)
    refine ⟨c, div_pos (neg_pos.mpr ha0) (mul_pos hd ht),fun _ _ => ?_⟩
    refine ⟨G,hG,fun f hf => (hs f hf).trans ((le_max_left b (1/2:ℝ)).trans ?_)⟩
    change a ≤ _
    rw [Real.le_rpow_iff_log_le ha (by norm_num)]
    unfold c
    apply le_of_eq
    field_simp
  · exact ⟨1,one_pos,fun hd he => False.elim (h ⟨hd,he⟩)⟩

theorem finite_rates (n : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ d < n, AtRate d c := by
  induction n with
  | zero => exact ⟨1,one_pos,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨r,hr,h⟩ := ih
    obtain ⟨t,ht,ht'⟩ := point_rate n
    refine ⟨min r t,lt_min hr ht,?_⟩
    intro d hd
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hd) with hl | rfl
    · exact (h _ hl).mono (min_le_left _ _)
    · exact ht'.mono (min_le_right _ _)

theorem exponential_family : ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, AtRate d c := by
  obtain ⟨r,hr,h⟩ := finite_rates decayCutoff
  refine ⟨min r decayRate, lt_min hr decayRate_pos, ?_⟩
  intro d
  rcases lt_or_ge d decayCutoff with hd|hd
  · exact (h d hd).mono (min_le_left _ _)
  · apply AtRate.mono (r:=decayRate) _ (min_le_right _ _)
    intro hpos he
    obtain ⟨G,hG⟩ := realization d hpos he
    exact ⟨G,hG,hG.large hd⟩

theorem quantitative : Quantitative := by
  obtain ⟨c,hc,h⟩ := exponential_family
  refine ⟨c,hc,fun d hd he => ?_⟩
  obtain ⟨G,_,hb⟩ := h d hd he
  exact ⟨G,hb⟩

end Four
