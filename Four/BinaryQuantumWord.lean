import Four.BinaryFree
import Four.QuantumThree

/-! Four independent families of commuting binary observables. A joint
free relation between the four readings is respected by the signs even
if the supremal quantum success is approached on varying state spaces. -/
noncomputable section
namespace Four.BinaryQuantum

/-- Each player's observable only uses that player's question. -/
structure Strategy (W : Fin 4 → Type) (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  ψ : H
  norm_ψ : ‖ψ‖ = 1
  A : ∀ i, W i → H ≃ₗᵢ[ℂ] H
  binary : ∀ i x, A i x * A i x = 1
  commute : ∀ i j, i ≠ j → ∀ x y, Commute (A i x) (A j y)

variable {E : Type} [AddCommGroup E] {W : Fin 4 → Type} [∀ i, AddCommGroup (W i)]
  {P : ∀ i, E →+ W i} {s : E → ℂ}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Strategy.clause (D : Strategy W H) (P : ∀ i, E →+ W i) (e : E) : H ≃ₗᵢ[ℂ] H :=
  D.A 0 (P 0 e) * D.A 1 (P 1 e) * (D.A 2 (P 2 e) * D.A 3 (P 3 e))

def Strategy.residual (D : Strategy W H) (P : ∀ i, E →+ W i) (s : E → ℂ) (e : E) : ℝ :=
  ‖D.clause P e D.ψ - s e • D.ψ‖

def Strategy.win (D : Strategy W H) (P : ∀ i, E →+ W i) (s : E → ℂ) (e : E) : ℝ :=
  (1 + (s e * inner ℂ D.ψ (D.clause P e D.ψ)).re) / 2

def Approx (P : ∀ i, E →+ W i) (s : E → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (D : Strategy W H), ∀ e, D.residual P s e ≤ ε

def SupOne [Fintype E] (P : ∀ i, E →+ W i) (s : E → ℂ) (p : E → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (D : Strategy W H), 1 - δ < ∑ e, p e * D.win P s e

theorem Strategy.exact_approx (D : Strategy W H)
    (h : ∀ e, D.clause P e D.ψ = s e • D.ψ) : Approx P s := by
  intro ε hε
  refine ⟨H, inferInstance, inferInstance, D, ?_⟩
  intro e
  simpa [Strategy.residual, h] using hε.le

/-- Group the last two factors for the metric estimates only. The
commutation argument below still uses all four readings separately. -/
def Strategy.triple (D : Strategy W H) : Three.Strategy (W 0) (W 1) (W 2 × W 3) H where
  ψ := D.ψ
  norm_ψ := D.norm_ψ
  A := D.A 0
  B := D.A 1
  C := fun z => D.A 2 z.1 * D.A 3 z.2
  binaryA := D.binary 0
  binaryB := D.binary 1
  binaryC := by
    intro z
    rw [(D.commute 3 2 (by decide) z.2 z.1).mul_mul_mul_comm,
        D.binary, D.binary, one_mul]
  ab := D.commute 0 1 (by decide)
  ac := fun x z => (D.commute 0 2 (by decide) x z.1).mul_right
    (D.commute 0 3 (by decide) x z.2)
  bc := fun x z => (D.commute 1 2 (by decide) x z.1).mul_right
    (D.commute 1 3 (by decide) x z.2)

theorem Strategy.relation (D : Strategy W H) (w : FreeGroup E)
    (hw : ∀ i, BinaryFree.raw P i w = 1) : FreeGroup.lift (D.clause P) w = 1 := by
  let f (i : Fin 4) (e : E) := D.A i (P i e)
  have hc (i j : Fin 4) (hij : i ≠ j) (x y : E) : Commute (f i x) (f j y) :=
    D.commute i j hij _ _
  have ht (x y : E) : Commute (f 0 x * f 1 x) (f 2 y * f 3 y) :=
    ((hc 0 2 (by decide) x y).mul_right (hc 0 3 (by decide) x y)).mul_left
      ((hc 1 2 (by decide) x y).mul_right (hc 1 3 (by decide) x y))
  have hl (i : Fin 4) : FreeGroup.lift (f i) w = 1 := by
    have he : FreeGroup.lift (f i) = (FreeGroup.lift (D.A i)).comp (BinaryFree.raw P i) := by
      apply FreeGroup.ext_hom
      intro x
      simp [f]
    rw [he, MonoidHom.comp_apply, hw, map_one]
  change FreeGroup.lift (fun e => f 0 e * f 1 e * (f 2 e * f 3 e)) w = 1
  rw [Three.lift_product _ _ ht,
      Three.lift_product (f 0) (f 1) (hc 0 1 (by decide)),
      Three.lift_product (f 2) (f 3) (hc 2 3 (by decide)), hl, hl, hl, hl]
  simp

/-- The product of clause signs on any jointly cancelling word equals one. -/
theorem Approx.word (h : Approx P s) (hs : ∀ e, Sign (s e)) (w : FreeGroup E)
    (hw : ∀ i, BinaryFree.raw P i w = 1) :
    (FreeGroup.lift fun e => Three.signUnit (s e) (hs e)) w = 1 := by
  let σ := FreeGroup.lift fun e => Three.signUnit (s e) (hs e)
  let z : ℂ := ↑(σ w)
  obtain ⟨_, K, hK, hb⟩ :=
    Three.word_bound (P 0) (P 1) (fun e => (P 2 e, P 3 e)) s hs w
  have he : ‖1 - z‖ ≤ 0 := by
    refine le_of_forall_pos_le_add ?_
    intro ε hε
    have hδ := div_pos hε hK
    obtain ⟨H, q, i, D, hD⟩ := h _ hδ
    have hh := hb _ hδ D.triple hD
    change ‖FreeGroup.lift (D.clause P) w D.ψ - z • D.ψ‖ ≤ K * (ε / K) at hh
    rw [D.relation w hw, mul_div_cancel₀ _ hK.ne'] at hh
    calc
      _ = ‖(1 - z) • D.ψ‖ := by rw [norm_smul, D.norm_ψ, mul_one]
      _ ≤ _ := by rw [sub_smul, one_smul, zero_add]; exact hh
  exact Units.ext (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))).symm

end Four.BinaryQuantum
