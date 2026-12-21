import Four.CSGame

/-! Conditional means and the inverse argument for changing one local test at a time. -/
noncomputable section
namespace Four
open scoped BigOperators ComplexConjugate
variable {A : Type} [AddCommGroup A] [Fintype A]
  {P : Fin 4 → A × A →+ A} {Q : A × A → Ang}

namespace CS

lemma highDual (hP : PairBij P) (hQ : Quad Q) (f : Fin 4 → A → ℂ)
    (hf : ∀ i x, ‖f i x‖ ≤ 1) (i : Fin 4) :
    ∃ h : A → ℂ, (∀ x, ‖h x‖ ≤ 1) ∧ ‖game P Q f‖ ^ 16 ≤ u3 h ∧
      ∀ g : A → ℂ, game P Q (Function.update f i g) = 𝔼 x, h x * g x := by
  obtain ⟨h,hh,hd⟩ := dual hP Q f hf i
  refine ⟨h,hh,?_,hd⟩
  let g := fun x ↦ conj (h x)
  have hg (x) : ‖g x‖ ≤ 1 := by rw [show g x = conj (h x) from rfl, Complex.norm_conj]; apply hh
  have ha : ‖game P Q f‖ ^ 2 ≤ ‖game P Q (Function.update f i g)‖ := by
    have hu := hd (f i)
    rw [Function.update_eq_self] at hu
    have hprod (x : A) : h x * f i x = f i x * h x := mul_comm _ _
    rw [hu, hd g]
    simp_rw [hprod]
    apply (normWeighted (f i) h (hf i)).trans
    apply le_trans _ (Complex.re_le_norm _)
    rw [reMean]
    simp only [g, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, le_refl]
  have hi := cs_u3 hP hQ _ (updateBound f hf i g hg) i
  rw [Function.update_self, show g = (fun x ↦ conj (h x)) from rfl, u3_conj] at hi
  rw [show 16 = 2 * 8 from rfl, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) ha 8).trans hi

/-- Only one threshold is needed at each replacement. No monotonicity of the inverse
correlation function is assumed. -/
def Gain (A : Type) [AddCommGroup A] [Fintype A] (r : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ h : A → ℂ, (∀ x, ‖h x‖ ≤ 1) →
    1 / 2 * t ^ 16 ≤ u3 h → ∃ S : A → Ang, Quad S ∧ r t ≤ ‖𝔼 x, h x * e (S x)‖

def phase (S : A → Ang) : A → ℂ := fun x ↦ e (S x)

omit [AddCommGroup A] [Fintype A] in
lemma updated (f : Fin 4 → A → ℂ) (hf : ∀ i x, ‖f i x‖ ≤ 1) (i : Fin 4)
    (S : A → Ang) : ∀ j x, ‖Function.update f i (phase S) j x‖ ≤ 1 :=
  updateBound f hf i _ (fun x ↦ (norm_e (S x)).le)

lemma replace (hP : PairBij P) (hQ : Quad Q) {r : ℝ → ℝ} (hr : Gain A r)
    (f : Fin 4 → A → ℂ) (hf : ∀ i x, ‖f i x‖ ≤ 1)
    (i : Fin 4) (t : ℝ) (ht : 0 < t) (ha : t ≤ ‖game P Q f‖) :
    ∃ S : A → Ang, Quad S ∧ r t ≤ ‖game P Q (Function.update f i (phase S))‖ := by
  obtain ⟨h,hh,hu3,hd⟩ := highDual hP hQ f hf i
  have ht1 := ha.trans (game_bound f hf)
  have hh3 : 1 / 2 * t ^ 16 ≤ u3 h := by
    apply le_trans _ hu3
    apply le_trans _ (pow_le_pow_left₀ ht.le ha 16)
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  obtain ⟨S,hS,hb⟩ := hr t ht ht1 h hh hh3
  exact ⟨S,hS, by rw [hd]; exact hb⟩

omit [AddCommGroup A] [Fintype A] in
lemma allPhases (f : Fin 4 → A → ℂ) (a b c d : A → Ang) :
    Function.update (Function.update (Function.update (Function.update f 0
      (phase a)) 1 (phase b)) 2 (phase c)) 3 (phase d) =
      fun i : Fin 4 ↦ phase (![a,b,c,d] i) := by
  funext i
  fin_cases i <;> simp [Function.update]

lemma phaseGame (P : Fin 4 → A × A →+ A) (Q : A × A → Ang) (R : Fin 4 → A → Ang) :
    game P Q (fun i ↦ phase (R i)) = 𝔼 v, e (Q v + ∑ j, R j (P j v)) := by
  unfold game
  refine Finset.expect_congr rfl fun v _ ↦ ?_
  simp only [phase, Fin.sum_univ_four, Fin.prod_univ_four, e_add]

end CS

open CS

/-- Replace all tests. The thresholds are iterated, so this applies to qualitative inverse
theorems even if the supplied positive lower bound is not monotone. -/
theorem four_quad_replace_gain (hP : PairBij P) (hQ : Quad Q)
    (f : Fin 4 → A → ℂ) (hf : ∀ i x, ‖f i x‖ ≤ 1)
    {r : ℝ → ℝ} (hpos : ∀ t, 0 < t → 0 < r t) (hr : Gain A r)
    {t : ℝ} (ht : 0 < t) (ha : t ≤ ‖𝔼 v, e (Q v) * ∏ j, f j (P j v)‖) :
    ∃ R : Fin 4 → A → Ang, (∀ i, Quad (R i)) ∧
      r (r (r (r t))) ≤ ‖𝔼 v, e (Q v + ∑ j, R j (P j v))‖ := by
  obtain ⟨S₀,h₀,hb₀⟩ := CS.replace hP hQ hr f hf 0 t ht ha
  have hf₀ := updated f hf 0 S₀
  have ht₀ := hpos _ ht
  obtain ⟨S₁,h₁,hb₁⟩ := CS.replace hP hQ hr _ hf₀ 1 _ ht₀ hb₀
  have hf₁ := updated _ hf₀ 1 S₁
  have ht₁ := hpos _ ht₀
  obtain ⟨S₂,h₂,hb₂⟩ := CS.replace hP hQ hr _ hf₁ 2 _ ht₁ hb₁
  have hf₂ := updated _ hf₁ 2 S₂
  have ht₂ := hpos _ ht₁
  obtain ⟨S₃,h₃,hb₃⟩ := CS.replace hP hQ hr _ hf₂ 3 _ ht₂ hb₂
  refine ⟨![S₀,S₁,S₂,S₃],?_,?_⟩
  · intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
  · rw [allPhases, phaseGame] at hb₃
    exact hb₃

end Four
