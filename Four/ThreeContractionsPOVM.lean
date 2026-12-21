import Four.ThreeContractions

/-! Binary positive operator-valued measurements. Polarization suffices
to prove contractivity of the signed observable. -/
noncomputable section
namespace Four.Three.Contractions

structure BinaryPOVM (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  effect : Bool → Module.End ℂ H
  total : effect true + effect false = 1
  symmetric : ∀ t v w, inner ℂ (effect t v) w = inner ℂ v (effect t w)
  positive : ∀ t v, 0 ≤ (inner ℂ v (effect t v)).re

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace BinaryPOVM

def obs (P : BinaryPOVM H) : Module.End ℂ H := P.effect true - P.effect false

theorem hermitian (P : BinaryPOVM H) (v w : H) :
    inner ℂ (P.obs v) w = inner ℂ v (P.obs w) := by
  simp only [obs, LinearMap.sub_apply, inner_sub_left, inner_sub_right, P.symmetric]

theorem quadratic (P : BinaryPOVM H) (v : H) :
    -‖v‖^2 ≤ (inner ℂ v (P.obs v)).re ∧ (inner ℂ v (P.obs v)).re ≤ ‖v‖^2 := by
  have he : (inner ℂ v ((P.effect true + P.effect false) v)).re = ‖v‖^2 := by
    rw [P.total, Module.End.one_apply]
    exact inner_self_eq_norm_sq (𝕜 := ℂ) v
  rw [LinearMap.add_apply, inner_add_right, Complex.add_re] at he
  rw [obs, LinearMap.sub_apply, inner_sub_right, Complex.sub_re]
  constructor <;> linarith only [he, P.positive true v, P.positive false v]

/-- Apply the upper and lower quadratic bounds at v+w and v-w, then
specialize w to the image of v. -/
theorem contractive (P : BinaryPOVM H) (v : H) : ‖P.obs v‖ ≤ ‖v‖ := by
  have hb (w : H) : 4 * (inner ℂ (P.obs v) w).re ≤ 2 * (‖v‖^2 + ‖w‖^2) := by
    have hu := (P.quadratic (v+w)).2
    have hl := (P.quadratic (v-w)).1
    have hs : (inner ℂ w (P.obs v)).re = (inner ℂ v (P.obs w)).re := by
      rw [← P.hermitian v w]
      exact inner_re_symm (𝕜 := ℂ) w (P.obs v)
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, Complex.add_re, Complex.sub_re] at hu hl
    rw [P.hermitian v w]
    linarith only [hu, hl, hs, parallelogram_law_with_norm ℂ v w]
  have h := hb (P.obs v)
  have he : (inner ℂ (P.obs v) (P.obs v)).re = ‖P.obs v‖^2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [h, he])

def Compatible (P Q : BinaryPOVM H) : Prop :=
  ∀ t u, Commute (P.effect t) (Q.effect u)

theorem Compatible.comm {P Q : BinaryPOVM H} (h : Compatible P Q) : Commute P.obs Q.obs :=
  ((h true true).sub_right (h true false)).sub_left
    ((h false true).sub_right (h false false))

def bit (b : Bool) : ℂ := if b then 1 else -1

/-- Sum of the Born weights of exactly the outcomes with the required parity. -/
def win (ψ : H) (P Q R : BinaryPOVM H) (s : ℂ) : ℝ :=
  ∑ x, ∑ y, ∑ z, if bit x * bit y * bit z = s then
    (inner ℂ ψ ((P.effect x * Q.effect y * R.effect z) ψ)).re else 0

/-- The probability formula agrees with the signed-observable expression.
The algebraic identity itself does not need commutation of the effects. -/
theorem win_eq (ψ : H) (hψ : ‖ψ‖ = 1) (P Q R : BinaryPOVM H) {s : ℂ} (hs : Sign s) :
    win ψ P Q R s = (1 + (s * inner ℂ ψ ((P.obs * Q.obs * R.obs) ψ)).re) / 2 := by
  have ht : (inner ℂ ψ (((P.effect true + P.effect false) * (Q.effect true + Q.effect false) *
      (R.effect true + R.effect false)) ψ)).re = 1 := by
    rw [P.total, Q.total, R.total, one_mul, one_mul, Module.End.one_apply]
    have hn : (inner ℂ ψ ψ).re = ‖ψ‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hn, hψ, one_pow]
  simp only [add_mul, mul_add, LinearMap.add_apply, inner_add_right, Complex.add_re] at ht
  simp only [Module.End.mul_apply] at ht
  rcases hs with rfl | rfl <;>
    norm_num [win, Fintype.sum_bool, bit, obs, sub_mul, mul_sub, LinearMap.sub_apply,
      inner_sub_right] <;> linarith only [ht]

end BinaryPOVM

variable {E X Y Z : Type}

/-- Turn cross-commuting measurements into a contraction strategy on the
same space with the same vector. -/
def Model.ofPOVM (ψ : H) (hψ : ‖ψ‖ = 1)
    (P : X → BinaryPOVM H) (Q : Y → BinaryPOVM H) (R : Z → BinaryPOVM H)
    (hab : ∀ x y, (P x).Compatible (Q y)) (hac : ∀ x z, (P x).Compatible (R z))
    (hbc : ∀ y z, (Q y).Compatible (R z)) : Model X Y Z where
  H := H
  normed := inferInstance
  ip := inferInstance
  ψ := ψ
  norm_ψ := hψ
  A x := (P x).obs
  B y := (Q y).obs
  C z := (R z).obs
  boundA x := (P x).contractive
  boundB y := (Q y).contractive
  boundC z := (R z).contractive
  symmA x := (P x).hermitian
  symmB y := (Q y).hermitian
  symmC z := (R z).hermitian
  ab x y := (hab x y).comm
  ac x z := (hac x z).comm
  bc y z := (hbc y z).comm

variable [Fintype E] {a : E → X} {b : E → Y} {c : E → Z} {s : E → ℂ} {p : E → ℝ}

/-- The supremal success criterion stated directly in terms of normalized
positive effects and the sum over winning outcomes. -/
def POVMSupOne (a : E → X) (b : E → Y) (c : E → Z) (s : E → ℂ) (p : E → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (ψ : H) (P : X → BinaryPOVM H) (Q : Y → BinaryPOVM H) (R : Z → BinaryPOVM H),
    ‖ψ‖ = 1 ∧ (∀ x y, (P x).Compatible (Q y)) ∧ (∀ x z, (P x).Compatible (R z)) ∧
    (∀ y z, (Q y).Compatible (R z)) ∧
    1 - δ < ∑ i, p i * BinaryPOVM.win ψ (P (a i)) (Q (b i)) (R (c i)) (s i)

theorem POVMSupOne.contractions (h : POVMSupOne a b c s p) (hs : ∀ i, Sign (s i)) :
    SupOne a b c s p := by
  intro δ hδ
  obtain ⟨H,n,m,ψ,P,Q,R,hψ,hab,hac,hbc,hw⟩ := h δ hδ
  refine ⟨Model.ofPOVM ψ hψ P Q R hab hac hbc, ?_⟩
  simp_rw [BinaryPOVM.win_eq ψ hψ _ _ _ (hs _)] at hw
  exact hw

theorem POVMSupOne.classical (h : POVMSupOne a b c s p) (hp : ∀ i, 0 < p i)
    (hmass : ∑ i, p i = 1) (hs : ∀ i, Sign (s i)) :
    ∃ (f : X → ℝ) (g : Y → ℝ) (k : Z → ℝ),
      (∀ x, f x = 1 ∨ f x = -1) ∧ (∀ y, g y = 1 ∨ g y = -1) ∧
      (∀ z, k z = 1 ∨ k z = -1) ∧
      (1 : ℝ) / 2 ≤ ∑ i, p i * ((s i).re * f (a i) * g (b i) * k (c i)) :=
  (h.contractions hs).classical hp hmass hs

end Four.Three.Contractions
