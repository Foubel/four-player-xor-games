import Four.BinaryQuantumSup
import Four.BinaryQuantumTable
import Four.BinaryFreePhase

/-! Classical rounding on four-player supports satisfying the lattice
equality O = K. Each candidate is a product of four local signs. -/
noncomputable section
namespace Four.BinaryQuantum
open Round

variable {E : Type} [AddCommGroup E] [Fintype E] {W : Fin 4 → Type}
  [∀ i, AddCommGroup (W i)] {P : ∀ i, E →+ W i} {s : E → ℂ} {p : E → ℝ}

def shiftedDigit (t : Shift) : Fin 4 → Ang → ZMod 8 :=
  ![fun w => lower w + t.1, fun x => lower x + t.2.1, fun y => lower y + t.2.2,
    fun z => strictLower z - t.1 - t.2.1 - t.2.2]

/-- Every factorization of the signs by local phases yields a deterministic
classical bias of at least one quarter, even without the lattice equality. -/
theorem phase_classical (hp : ∀ e, 0 ≤ p e) (hmass : ∑ e, p e = 1)
    (hs : ∀ e, Sign (s e)) (u : ∀ i, W i → Ang)
    (hu : ∀ e, Four.e (∑ i, u i (P i e)) = s e) :
    ∃ f : ∀ i, W i → ℝ, (∀ i x, f i x = 1 ∨ f i x = -1) ∧
      (1 : ℝ) / 4 ≤ ∑ e, p e * ((s e).re * ∏ i, f i (P i e)) := by
  let f (t : Shift) (i : Fin 4) (x : W i) := out (shiftedDigit t i (u i x))
  let score (t : Shift) (e : E) := (s e).re * ∏ i, f t i (P i e)
  have he (e : E) : (128 : ℝ) ≤ ∑ t, score t e := by
    have hh := hu e
    rw [Fin.sum_univ_four] at hh
    simp only [score, Fin.prod_univ_four, ← mul_assoc]
    exact signed_sum _ _ _ _ _ (hs e) hh
  have hsum : ∑ _t : Shift, (1 : ℝ) / 4 ≤ ∑ t, ∑ e, p e * score t e := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    calc
      _ = ∑ e, p e * 128 := by
        rw [← Finset.sum_mul, hmass]
        norm_num [Shift, Finset.sum_const, Fintype.card_prod, ZMod.card]
      _ ≤ _ := Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (he e) (hp e)
  obtain ⟨t, _, ht⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨f t, fun _ _ => out_sign _, ht⟩

/-- On a support with O = K, even a sequence tending to quantum value one
forces a deterministic classical strategy with bias at least one quarter. -/
theorem SupOne.classical (h : SupOne P s p) (hp : ∀ e, 0 < p e) (hmass : ∑ e, p e = 1)
    (hs : ∀ e, Sign (s e)) (heq : BinaryFree.O P = BinaryFree.K P) :
    ∃ f : ∀ i, W i → ℝ, (∀ i x, f i x = 1 ∨ f i x = -1) ∧
      (1 : ℝ) / 4 ≤ ∑ e, p e * ((s e).re * ∏ i, f i (P i e)) := by
  obtain ⟨u, hu⟩ := (h.approx hp hmass hs).phase hs heq
  exact phase_classical (fun e => (hp e).le) hmass hs u hu

end Four.BinaryQuantum
