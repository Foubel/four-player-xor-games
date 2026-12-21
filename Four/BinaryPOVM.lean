import Four.BinaryPOVMWord
import Four.BinaryPOVMEffects
import Four.Binary

/-! Classical bias on pairwise full binary supports, first for arbitrary
Hermitian contractions and then directly for binary positive effects. -/
noncomputable section
namespace Four
variable {E : Type} [AddCommGroup E] [Fintype E] {W : Fin 4 → Type}
  [∀ i, AddCommGroup (W i)] {s : E → ℂ} {p : E → ℝ}

/-- The analytic conclusion on any support satisfying the lattice equality. -/
theorem BinaryPOVM.SupOne.classical {P : ∀ i, E →+ W i} (h : BinaryPOVM.SupOne P s p)
    (hp : ∀ e, 0 < p e) (hmass : ∑ e, p e = 1) (hs : ∀ e, Sign (s e))
    (heq : BinaryFree.O P = BinaryFree.K P) :
    ∃ f : ∀ i, W i → ℝ, (∀ i x, f i x = 1 ∨ f i x = -1) ∧
      (1 : ℝ) / 4 ≤ ∑ e, p e * ((s e).re * ∏ i, f i (P i e)) := by
  obtain ⟨u,hu⟩ := (h.approx hp hmass hs).phase hs heq
  exact BinaryQuantum.phase_classical (fun e => (hp e).le) hmass hs u hu

variable [∀ i, Finite (W i)] (h2 : ∀ i (x : W i), x + x = 0)
  (P : ∀ i, E →+ W i)
  (hP : ∀ i j : Fin 4, i ≠ j → ∀ x : W i, ∀ y : W j, ∃ v, P i v = x ∧ P j v = y)
include h2 hP

/-- Supremal success one for commuting Hermitian contractions on a
pairwise full binary support implies deterministic bias at least 1/4. -/
theorem binary_contractions_classical (hp : ∀ e, 0 < p e) (hmass : ∑ e, p e = 1)
    (hs : ∀ e, Sign (s e)) (h : BinaryPOVM.SupOne P s p) :
    ∃ f : ∀ i, W i → ℝ, (∀ i x, f i x = 1 ∨ f i x = -1) ∧
      (1 : ℝ) / 4 ≤ ∑ e, p e * ((s e).re * ∏ i, f i (P i e)) :=
  h.classical hp hmass hs (binary_lattice h2 P hP)

/-- The same deterministic bound for normalized binary POVMs, formulated
using the sum of outcome weights with the required parity. -/
theorem binary_povm_classical (hp : ∀ e, 0 < p e) (hmass : ∑ e, p e = 1)
    (hs : ∀ e, Sign (s e)) (h : BinaryPOVM.POVMSupOne P s p) :
    ∃ f : ∀ i, W i → ℝ, (∀ i x, f i x = 1 ∨ f i x = -1) ∧
      (1 : ℝ) / 4 ≤ ∑ e, p e * ((s e).re * ∏ i, f i (P i e)) :=
  binary_contractions_classical h2 P hP hp hmass hs (h.contractions hs)

end Four
