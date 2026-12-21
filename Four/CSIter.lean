import Four.CSMean

/-! Three independent Cauchy–Schwarz eliminations and cancellation of the quadratic weight. -/
noncomputable section
namespace Four.CS
open scoped BigOperators ComplexConjugate

variable {V A : Type} [AddCommGroup V] [AddCommGroup A]

lemma dMul_mul (s : V) (f g : V → ℂ) :
    dMul s (fun v ↦ f v * g v) = fun v ↦ dMul s f v * dMul s g v := by
  funext v
  simp only [dMul, map_mul]
  ring

lemma dMul_comp (s : V) (p : V →+ A) (f : A → ℂ) :
    dMul s (fun v ↦ f (p v)) = fun v ↦ dMul (p s) f (p v) := by
  funext v
  simp only [dMul, map_add]

lemma dMul_conj (s : V) (f : V → ℂ) :
    dMul s (fun v ↦ conj (f v)) = fun v ↦ conj (dMul s f v) := by
  funext v
  simp only [dMul, map_mul]

lemma dMul_e (s : V) (Q : V → Ang) :
    dMul s (fun v ↦ e (Q v)) = fun v ↦ e (Q (v + s) - Q v) := by
  funext v
  rw [dMul, e_sub]

lemma quadThird (Q : V → Ang) (hQ : Quad Q) (h k l : V) :
    dMul l (dMul k (dMul h (fun v ↦ e (Q v)))) = fun _ ↦ 1 := by
  obtain ⟨B,hB⟩ := hQ
  have hh (v : V) : Q (v + h) - Q v = B v h + (Q h - Q 0) := by
    rw [← hB v h]
    abel
  have hk (v : V) : B (v + k) h + (Q h - Q 0) - (B v h + (Q h - Q 0)) = B k h := by
    rw [map_add, AddMonoidHom.add_apply]
    abel
  simp only [dMul_e, hh, hk, sub_self, e_zero]

def Stable (d : A →+ V) (u : V → ℂ) : Prop :=
  (∀ v, ‖u v‖ ≤ 1) ∧ (∀ v h, u (v + d h) = u v)

lemma Stable.diff {d : A →+ V} {u : V → ℂ} (hu : Stable d u) (s : V) :
    Stable d (dMul s u) := by
  constructor
  · intro v
    rw [dMul, norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hu.1 _)).trans (hu.1 _)
  · intro v h
    rw [dMul, dMul, add_right_comm v (d h) s, hu.2, hu.2]

variable [Fintype V] [Fintype A]

lemma eliminate2 (d₁ d₂ : A →+ V) (u₁ u₂ F : V → ℂ)
    (hu₁ : Stable d₁ u₁) (hu₂ : Stable d₂ u₂) :
    ‖𝔼 v, u₁ v * (u₂ v * F v)‖ ^ 4 ≤
      (𝔼 h, 𝔼 k, 𝔼 v, dMul (d₂ k) (dMul (d₁ h) F) v).re := by
  have h₁ := (eliminate d₁ u₁ (fun v ↦ u₂ v * F v) hu₁.1 hu₁.2).trans (Complex.re_le_norm _)
  rw [show 4 = 2 * 2 from rfl, pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) h₁ 2).trans
  apply (normMeanSq _).trans
  rw [reMean]
  refine Finset.expect_le_expect fun h _ ↦ ?_
  rw [dMul_mul]
  exact eliminate d₂ _ _ (hu₂.diff _).1 (hu₂.diff _).2

lemma eliminate3 (d₁ d₂ d₃ : A →+ V) (u₁ u₂ u₃ F : V → ℂ)
    (hu₁ : Stable d₁ u₁) (hu₂ : Stable d₂ u₂) (hu₃ : Stable d₃ u₃) :
    ‖𝔼 v, u₁ v * (u₂ v * (u₃ v * F v))‖ ^ 8 ≤
      (𝔼 h, 𝔼 k, 𝔼 l, 𝔼 v, dMul (d₃ l) (dMul (d₂ k) (dMul (d₁ h) F)) v).re := by
  have h₁ := (eliminate d₁ u₁ (fun v ↦ u₂ v * (u₃ v * F v)) hu₁.1 hu₁.2).trans
    (Complex.re_le_norm _)
  rw [show 8 = 2 * 4 from rfl, pow_mul]
  apply (pow_le_pow_left₀ (sq_nonneg _) h₁ 4).trans
  apply (normMeanFourth _).trans
  rw [reMean]
  refine Finset.expect_le_expect fun h _ ↦ ?_
  rw [dMul_mul, dMul_mul]
  exact eliminate2 d₂ d₃ _ _ _ (hu₂.diff _) (hu₃.diff _)

lemma meanProj (p : V →+ A) (d : A →+ V) (hd : ∀ a, p (d a) = a) (f : A → ℂ) :
    (𝔼 v, f (p v)) = 𝔼 a, f a := by
  have ha (a : A) : (𝔼 v, f (p v + a)) = 𝔼 v, f (p v) := by
    simpa only [map_add, hd] using meanShift (fun v ↦ f (p v)) (d a)
  have hv (v : V) : (𝔼 a, f (p v + a)) = 𝔼 a, f a :=
    Fintype.expect_equiv (Equiv.addLeft (p v)) _ _ (fun _ ↦ rfl)
  calc
    _ = 𝔼 a, 𝔼 v, f (p v + a) := by simp_rw [ha, Fintype.expect_const]
    _ = 𝔼 a, f a := by rw [Finset.expect_comm]; simp_rw [hv, Fintype.expect_const]

lemma eliminateQuad (p : V →+ A) (d₁ d₂ d₃ : A →+ V) (u₁ u₂ u₃ : V → ℂ)
    (hd₁ : ∀ a, p (d₁ a) = a) (hd₂ : ∀ a, p (d₂ a) = a) (hd₃ : ∀ a, p (d₃ a) = a)
    (hu₁ : Stable d₁ u₁) (hu₂ : Stable d₂ u₂) (hu₃ : Stable d₃ u₃)
    (Q : V → Ang) (hQ : Quad Q) (f : A → ℂ) :
    ‖𝔼 v, u₁ v * (u₂ v * (u₃ v * (e (Q v) * f (p v))))‖ ^ 8 ≤ u3 f := by
  apply (eliminate3 d₁ d₂ d₃ u₁ u₂ u₃ (fun v ↦ e (Q v) * f (p v)) hu₁ hu₂ hu₃).trans
  simp only [dMul_mul, dMul_comp, hd₁, hd₂, hd₃, quadThird Q hQ, one_mul]
  exact le_of_eq (by simp_rw [meanProj p d₁ hd₁]; rfl)

lemma u3_conj (f : A → ℂ) : u3 (fun x ↦ conj (f x)) = u3 f := by
  simp only [u3, dMul_conj, ← conjMean, Complex.conj_re]

end Four.CS
