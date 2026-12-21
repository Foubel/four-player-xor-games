import Four.BinaryPOVMDef

/-! Binary measurements on the same common space. The expectation of
the product of the four differences of effects gives the winning sum. -/
noncomputable section
namespace Four.BinaryPOVM
open Three.Contractions (BinaryPOVM)
open Three.Contractions.BinaryPOVM (bit obs)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Sum of the weights of the winning outcomes among the sixteen possibilities. -/
def win (ψ : H) (A B C D : BinaryPOVM H) (s : ℂ) : ℝ :=
  ∑ x, ∑ y, ∑ z, ∑ t, if bit x * bit y * (bit z * bit t) = s then
    (inner ℂ ψ ((A.effect x * B.effect y * (C.effect z * D.effect t)) ψ)).re else 0

/-- Only expansion and normalization are needed for the parity identity. -/
theorem win_eq (ψ : H) (hψ : ‖ψ‖ = 1) (A B C D : BinaryPOVM H) {s : ℂ} (hs : Sign s) :
    win ψ A B C D s =
    (1 + (s * inner ℂ ψ ((A.obs * B.obs * (C.obs * D.obs)) ψ)).re) / 2 := by
  have ht : (inner ℂ ψ (((A.effect true + A.effect false) * (B.effect true + B.effect false) *
      ((C.effect true + C.effect false) * (D.effect true + D.effect false))) ψ)).re = 1 := by
    rw [A.total, B.total, C.total, D.total, one_mul, one_mul, Module.End.one_apply]
    have hn : (inner ℂ ψ ψ).re = ‖ψ‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hn, hψ, one_pow]
  simp only [add_mul, mul_add, LinearMap.add_apply, inner_add_right, Complex.add_re] at ht
  simp only [Module.End.mul_apply] at ht
  rcases hs with rfl | rfl <;>
    norm_num [win, Fintype.sum_bool, bit, obs, sub_mul, mul_sub, LinearMap.sub_apply,
      inner_sub_right] <;> linarith only [ht]

variable {E : Type} [AddCommGroup E] {W : Fin 4 → Type} [∀ i, AddCommGroup (W i)]

/-- Construct the contractions directly from normalized positive effects
without changing the original vector or the representation space. -/
def Model.ofPOVM (ψ : H) (hψ : ‖ψ‖ = 1) (Q : ∀ i, W i → BinaryPOVM H)
    (hc : ∀ i j, i ≠ j → ∀ x y, (Q i x).Compatible (Q j y)) : Model W where
  H := H
  normed := inferInstance
  ip := inferInstance
  ψ := ψ
  norm_ψ := hψ
  A i x := (Q i x).obs
  bound i x := (Q i x).contractive
  hermitian i x := (Q i x).hermitian
  commute i j hij x y := (hc i j hij x y).comm

variable [Fintype E] {P : ∀ i, E →+ W i} {s : E → ℂ} {p : E → ℝ}

/-- The winning sum can be made arbitrarily close to one by four
families of binary POVMs, with commutation between distinct players. -/
def POVMSupOne (P : ∀ i, E →+ W i) (s : E → ℂ) (p : E → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (ψ : H) (Q : ∀ i, W i → BinaryPOVM H), ‖ψ‖ = 1 ∧
    (∀ i j, i ≠ j → ∀ x y, (Q i x).Compatible (Q j y)) ∧
    1 - δ < ∑ e, p e * win ψ (Q 0 (P 0 e)) (Q 1 (P 1 e)) (Q 2 (P 2 e)) (Q 3 (P 3 e)) (s e)

theorem POVMSupOne.contractions (h : POVMSupOne P s p) (hs : ∀ e, Sign (s e)) :
    SupOne P s p := by
  intro δ hδ
  obtain ⟨H,n,m,ψ,Q,hψ,hc,hw⟩ := h δ hδ
  refine ⟨Model.ofPOVM ψ hψ Q hc, ?_⟩
  simp_rw [win_eq ψ hψ _ _ _ _ (hs _)] at hw
  exact hw

end Four.BinaryPOVM
