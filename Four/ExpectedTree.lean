import Four.QuantumClassical

/-! Markov truncation for interactive blackboard protocols. The overrun of an
integer cutoff k costs at least k+1 bits, even when the cutoff is zero. -/

noncomputable section
namespace Four.Blackboard
open scoped BigOperators Classical
open Quantum

namespace Tree
variable {A : Type}

/-- The size of any particular transcript is bounded by the depth. -/
theorem bits_le_depth (T : Tree A) (z : Fin 4 → A) : T.bits z ≤ T.depth := by
  induction T with
  | leaf i out => simp [bits, depth]
  | ask i send yes no hy hn =>
    simp only [bits, depth]
    split <;> omega

theorem truncate_bits (T : Tree A) (k : ℕ) (z : Fin 4 → A) :
    (T.truncate k).bits z ≤ k :=
  ((T.truncate k).bits_le_depth z).trans (T.depth_truncate k)

/-- When a transcript is too long the truncated tree returns a fixed sign. -/
theorem truncate_overrun (T : Tree A) (k : ℕ) (z : Fin 4 → A) (h : k < T.bits z) :
    (T.truncate k).answer z = bitSign true := by
  induction T generalizing k with
  | leaf i out => simp [bits] at h
  | ask i send yes no hy hn =>
    cases k with
    | zero => rfl
    | succ k =>
      cases he : send (z i)
      · simp [bits, he] at h
        simp [answer, truncate, he, hn k h]
      · simp [bits, he] at h
        simp [answer, truncate, he, hy k h]

theorem mistake_truncate (T : Tree A) (k : ℕ) (z : Fin 4 → A) (t : ℂ) :
    (T.truncate k).mistake z t =
      if (T.bits z : ℝ) ≤ k then T.mistake z t else if bitSign true = t then 0 else 1 := by
  by_cases h : T.bits z ≤ k
  · have hh : (T.bits z : ℝ) ≤ k := by exact_mod_cast h
    simp only [ite_eq_left hh, mistake, T.answer_truncate k z h]
  · have hh : ¬(T.bits z : ℝ) ≤ k := by exact_mod_cast h
    simp only [ite_eq_right hh, mistake, T.truncate_overrun k z (lt_of_not_ge h)]

theorem mistake_nonneg (T : Tree A) (z : Fin 4 → A) (t : ℂ) :
    0 ≤ T.mistake z t := by unfold mistake; split <;> norm_num

theorem mistake_le_one (T : Tree A) (z : Fin 4 → A) (t : ℂ) :
    T.mistake z t ≤ 1 := by unfold mistake; split <;> norm_num

/-- A pointwise form of the Markov estimate, before averaging over tapes or inputs. -/
theorem mistake_truncate_le (T : Tree A) (k : ℕ) (z : Fin 4 → A) (t : ℂ) :
    (T.truncate k).mistake z t ≤ T.mistake z t + (T.bits z : ℝ) / (k + 1) := by
  rcases le_or_gt (T.bits z) k with h | h
  · have he : (T.truncate k).mistake z t = T.mistake z t := by
      unfold mistake
      rw [T.answer_truncate k z h]
    rw [he]
    exact le_add_of_nonneg_right (by positivity)
  · have h1 : (1 : ℝ) ≤ (T.bits z : ℝ) / (k + 1) := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact_mod_cast Nat.succ_le_of_lt h
    exact ((T.truncate k).mistake_le_one z t).trans
      (h1.trans (le_add_of_nonneg_left (T.mistake_nonneg z t)))

end Tree

/-- Rounding the cutoff down keeps its cost below 12 C, while each
overrun costs strictly more than 12 C. This also covers C = 0. -/
theorem cutoff_penalty (C : ℝ) : C / ((⌊12 * C⌋₊ : ℝ) + 1) ≤ 1 / 12 := by
  rw [div_le_iff₀ (by positivity)]
  linarith [Nat.lt_floor_add_one (12 * C)]

theorem logarithmic_reciprocal {d a : ℝ} {k : ℕ} (ha : 0 < a)
    (h : 1 / a ≤ (2 : ℝ)^k * 2^(-d)) : d - Real.log a / Real.log 2 ≤ k := by
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < 1 / a) h
  have hp := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [Real.log_div one_ne_zero ha.ne', Real.log_one, Real.log_mul
    (by positivity) (Real.rpow_pos_of_pos (by norm_num) _).ne', Real.log_pow,
    Real.log_rpow (by norm_num)] at hl
  rw [sub_le_comm, le_div_iff₀ hp]
  linarith

/-- Error at most 5/12 gives signed correlation at least 1/6. -/
theorem logarithmic_six {d : ℝ} {k : ℕ}
    (h : 1 / 6 ≤ (2 : ℝ)^k * 2^(-d)) : d - Real.log 6 / Real.log 2 ≤ k :=
  logarithmic_reciprocal (by norm_num) h

/-- The same argument for any positive signed advantage η. At a cutoff
of 4 C / η the truncated protocol retains at least half the advantage. -/
theorem expected_lower_of_bias {C e d η : ℝ} (hc : 0 ≤ C) (hη : 0 < η) (he : η ≤ 1 - 2*e)
    (ha : ∀ k : ℕ, 1 - 2 * (e + C / (k + 1)) ≤ (2 : ℝ)^k * 2^(-d)) :
    η / 4 * (d - Real.log (2 / η) / Real.log 2) ≤ C := by
  let k := ⌊4 * C / η⌋₊
  have hk : 4 * C / η < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hp : C / ((k : ℝ) + 1) ≤ η / 4 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hη] at hk
    linarith
  have hl : 1 / (2 / η) ≤ (2 : ℝ)^k * 2^(-d) := by
    refine le_trans ?_ (ha k)
    rw [one_div_div]
    linarith
  have hlog := (logarithmic_reciprocal (by positivity) hl).trans
    (Nat.floor_le (by positivity : 0 ≤ 4 * C / η))
  rw [le_div_iff₀ hη] at hlog
  linarith

theorem expected_lower_of_advantage {C e d : ℝ} (hc : 0 ≤ C) (he : e ≤ 1 / 3)
    (ha : ∀ k : ℕ, 1 - 2 * (e + C / (k + 1)) ≤ (2 : ℝ)^k * 2^(-d)) :
    d - Real.log 6 / Real.log 2 ≤ 12 * C := by
  have h : 1 / 6 ≤ (2 : ℝ)^⌊12 * C⌋₊ * 2^(-d) := by
    refine le_trans ?_ (ha _)
    linarith [cutoff_penalty C]
  exact (logarithmic_six h).trans (Nat.floor_le (by positivity))

end Four.Blackboard
