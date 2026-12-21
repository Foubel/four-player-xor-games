import Four.ThreeContractionsPOVM
import Four.BinaryQuantumWord

/-! Four families of Hermitian contractions. Two different regroupings
into three players let us use the three-player estimates separately for
each of the four original readings. -/
noncomputable section
namespace Four.BinaryPOVM

structure Model (W : Fin 4 → Type) where
  H : Type
  normed : NormedAddCommGroup H
  ip : InnerProductSpace ℂ H
  ψ : H
  norm_ψ : ‖ψ‖ = 1
  A : ∀ i, W i → Module.End ℂ H
  bound : ∀ i x v, ‖A i x v‖ ≤ ‖v‖
  hermitian : ∀ i x v w, inner ℂ (A i x v) w = inner ℂ v (A i x w)
  commute : ∀ i j, i ≠ j → ∀ x y, Commute (A i x) (A j y)

attribute [instance] Model.normed Model.ip

variable {E : Type} [AddCommGroup E] {W : Fin 4 → Type} [∀ i, AddCommGroup (W i)]
  {P : ∀ i, E →+ W i} {s : E → ℂ}

def Model.clause (M : Model W) (P : ∀ i, E →+ W i) (e : E) : Module.End ℂ M.H :=
  M.A 0 (P 0 e) * M.A 1 (P 1 e) * (M.A 2 (P 2 e) * M.A 3 (P 3 e))

def Model.win (M : Model W) (P : ∀ i, E →+ W i) (s : E → ℂ) (e : E) : ℝ :=
  (1 + (s e * inner ℂ M.ψ (M.clause P e M.ψ)).re) / 2

def SupOne [Fintype E] (P : ∀ i, E →+ W i) (s : E → ℂ) (p : E → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : Model W, 1 - δ < ∑ e, p e * M.win P s e

def Good (P : ∀ i, E →+ W i) (s : E → ℂ) (M : Model W) (ε : ℝ) : Prop :=
  ∀ e, 4 * (1 - M.win P s e) ≤ ε^2

def Approx (P : ∀ i, E →+ W i) (s : E → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M, Good P s M ε

/-- Two commuting Hermitian contractions form another Hermitian
contraction on the same space. -/
def Model.triple (M : Model W) (i j k l : Fin 4)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    Three.Contractions.Model (W i) (W j) (W k × W l) where
  H := M.H
  normed := M.normed
  ip := M.ip
  ψ := M.ψ
  norm_ψ := M.norm_ψ
  A := M.A i
  B := M.A j
  C z := M.A k z.1 * M.A l z.2
  boundA := M.bound i
  boundB := M.bound j
  boundC z v := (M.bound k z.1 _).trans (M.bound l z.2 v)
  symmA := M.hermitian i
  symmB := M.hermitian j
  symmC := by
    intro z v w
    rw [Module.End.mul_apply, M.hermitian, M.hermitian,
        (M.commute k l hkl z.1 z.2).eq]
    rfl
  ab := M.commute i j hij
  ac x z := (M.commute i k hik x z.1).mul_right (M.commute i l hil x z.2)
  bc y z := (M.commute j k hjk y z.1).mul_right (M.commute j l hjl y z.2)

def Model.front (M : Model W) : Three.Contractions.Model (W 0) (W 1) (W 2 × W 3) :=
  M.triple 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def Model.back (M : Model W) : Three.Contractions.Model (W 2) (W 3) (W 0 × W 1) :=
  M.triple 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def pair (P : ∀ i, E →+ W i) (i j : Fin 4) (e : E) := (P i e, P j e)

theorem Model.back_win (M : Model W) (P : ∀ i, E →+ W i) (s : E → ℂ) (e : E) :
    M.back.win (P 2) (P 3) (pair P 0 1) s e = M.win P s e := by
  have hc : Commute (M.A 2 (P 2 e) * M.A 3 (P 3 e)) (M.A 0 (P 0 e) * M.A 1 (P 1 e)) :=
    ((M.commute 2 0 (by decide) _ _).mul_right (M.commute 2 1 (by decide) _ _)).mul_left
      ((M.commute 3 0 (by decide) _ _).mul_right (M.commute 3 1 (by decide) _ _))
  change (1 + (s e * inner ℂ M.ψ ((M.A 2 (P 2 e) * M.A 3 (P 3 e) *
    (M.A 0 (P 0 e) * M.A 1 (P 1 e))) M.ψ)).re) / 2 = _
  rw [hc.eq]
  rfl

theorem Good.front {M : Model W} {ε : ℝ} (h : Good P s M ε) :
    Three.Contractions.Good (P 0) (P 1) (pair P 2 3) s M.front ε := h

theorem Good.back {M : Model W} {ε : ℝ} (h : Good P s M ε) :
    Three.Contractions.Good (P 2) (P 3) (pair P 0 1) s M.back ε := by
  intro e
  rw [M.back_win]
  exact h e

variable [Fintype E] {p : E → ℝ}

theorem SupOne.approx (h : SupOne P s p) (hp : ∀ e, 0 < p e)
    (hmass : ∑ e, p e = 1) (hs : ∀ e, Sign (s e)) : Approx P s := by
  intro ε hε
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image Finset.univ p Finset.univ_nonempty
  have hδ : 0 < p i₀ * ε^2 / 4 :=
    div_pos (mul_pos (hp i₀) (sq_pos_of_pos hε)) (by norm_num)
  obtain ⟨M, hM⟩ := h _ hδ
  refine ⟨M, fun i => ?_⟩
  have hpos (j : E) : 0 ≤ 4 * (1 - M.win P s j) := by
    have hu := Three.Contractions.short_clause (P 0) (P 1) (pair P 2 3) j
    have hh := Three.Contractions.split_error (a := (P 0 : E → W 0)) (b := (P 1 : E → W 1))
      (c := pair P 2 3) M.front j (hs j) (Three.Contractions.short (W 0) (W 1) (W 2 × W 3)).one_mem
      hu (fun _ _ _ => rfl) (one_mul _)
    change 0 ≤ 4 * (1 - M.front.win (P 0) (P 1) (pair P 2 3) s j)
    exact (sq_nonneg _).trans hh
  have hsum : ∑ j, p j * (4 * (1 - M.win P s j)) = 4 * (1 - ∑ j, p j * M.win P s j) := by
    conv_rhs => rhs; lhs; rw [← hmass]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Fintype.sum_congr
    intro j
    ring
  have hsingle : p i * (4 * (1 - M.win P s i)) ≤ ∑ j, p j * (4 * (1 - M.win P s j)) :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hp j).le (hpos j)) (Finset.mem_univ i)
  rw [hsum] at hsingle
  have hmul := mul_le_mul_of_nonneg_right (hmin i (Finset.mem_univ i)) (sq_nonneg ε)
  apply le_of_mul_le_mul_left _ (hp i)
  exact hsingle.trans ((show 4 * (1 - ∑ j, p j * M.win P s j) ≤ p i₀ * ε^2 by
    linarith only [hM]).trans hmul)

end Four.BinaryPOVM
