import Four.BinaryGroupEnd
import Four.BinaryFreeAlternating
import Four.BinaryQuantum

/-! Binary question groups, pairwise full support. The source group is allowed
to be arbitrary. The exponent-two assumption is used only on the four targets. -/
noncomputable section
namespace Four
open BinaryFree
open scoped Classical

variable {E : Type} [AddCommGroup E] {W : Fin 4 → Type} [∀ i, AddCommGroup (W i)]
  [∀ i, Finite (W i)] (h2 : ∀ i (x : W i), x + x = 0)
  (P : ∀ i, E →+ W i)
  (hP : ∀ i j : Fin 4, i ≠ j → ∀ x : W i, ∀ y : W j, ∃ v, P i v = x ∧ P j v = y)
include h2 hP

theorem binary_lattice : O P = K P :=
  lattice_eq P (BinaryGroup.h19 h2 P hP)

theorem binary_ordered (n : E →₀ ℤ) :
    (∀ i, ∀ q : W i, (∑ x ∈ n.support with P i x = q, n x) = 0) ↔
      ∃ L : List (E × E), pairCounts L = n ∧
        ∀ i, evalPairs (L.map fun p => (P i p.1, P i p.2)) = 1 :=
  alternating_iff P (binary_lattice h2 P hP) n

variable [Fintype E] {s : E → ℂ} {p : E → ℝ}

theorem binary_classical (hp : ∀ e, 0 < p e) (hmass : ∑ e, p e = 1)
    (hs : ∀ e, Sign (s e)) (h : BinaryQuantum.SupOne P s p) :
    ∃ f : ∀ i, W i → ℝ, (∀ i x, f i x = 1 ∨ f i x = -1) ∧
      (1 : ℝ) / 4 ≤ ∑ e, p e * ((s e).re * ∏ i, f i (P i e)) :=
  h.classical hp hmass hs (binary_lattice h2 P hP)

end Four
