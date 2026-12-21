import Four.FingerprintTest

/-! A half-turn translation pairs acceptance with rejection. Independent
repetition squares the one-test acceptance probability. -/

noncomputable section
namespace Four.Fingerprint
open scoped BigOperators Classical

variable {A : Type} [AddCommGroup A] [Finite A] (H : AddSubgroup (Fin 4 → A))

def pass (χ : Coin H) (z : Fin 4 → A) : ℝ := if test H χ z then 1 else 0

def rate (z : Fin 4 → A) : ℝ := 𝔼 χ : Coin H, pass H χ z

lemma exclusive {z : Fin 4 → A} {δ : Coin H} (hd : 1 / 2 ≤ ‖value H δ z‖)
    (χ : Coin H) (hχ : test H χ z) : ¬test H (χ + δ) z := by
  intro h
  have he : value H (χ+δ) z - value H χ z = value H δ z := by
    simp [value]
  have hb := (norm_sub_le (value H (χ+δ) z) (value H χ z)).trans
    (add_le_add (radius H _ _ h) (radius H _ _ hχ))
  rw [he] at hb
  linarith

theorem half (hk : ∀ a : A, (1024 : ℕ) • a = 0) {z : Fin 4 → A} (hz : z ∉ H) :
    rate H z ≤ 1 / 2 := by
  obtain ⟨δ,hd⟩ := separator H hk hz
  have hm (χ : Coin H) : pass H χ z + pass H (χ+δ) z ≤ 1 := by
    by_cases hχ : test H χ z
    · simp [pass, hχ, exclusive H hd χ hχ]
    · simp only [pass, ite_eq_right hχ, zero_add]
      split <;> norm_num
  have he : (𝔼 χ : Coin H, pass H (χ+δ) z) = rate H z :=
    Fintype.expect_equiv (Equiv.addRight δ) _ (fun χ => pass H χ z) (fun _ => rfl)
  have hb : (𝔼 χ : Coin H, (pass H χ z + pass H (χ+δ) z)) ≤ 𝔼 _χ : Coin H, (1 : ℝ) :=
    Finset.expect_le_expect (fun χ _ => hm χ)
  rw [Finset.expect_add_distrib, he, Fintype.expect_const] at hb
  change rate H z + rate H z ≤ 1 at hb
  linarith

/-- Two independent public characters, with acceptance only if both tests pass. -/
def twice (z : Fin 4 → A) : ℝ :=
  𝔼 χ : Coin H, 𝔼 ξ : Coin H, if test H χ z ∧ test H ξ z then (1 : ℝ) else 0

theorem twice_eq (z : Fin 4 → A) : twice H z = rate H z * rate H z := by
  unfold twice rate
  rw [Finset.expect_mul]
  apply Finset.expect_congr rfl
  intro χ _
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro ξ _
  by_cases h : test H χ z <;> simp [pass, h]

theorem twice_on {z : Fin 4 → A} (hz : z ∈ H) : twice H z = 1 := by
  simp [twice, fun χ => test_on H χ hz]

theorem twice_off (hk : ∀ a : A, (1024 : ℕ) • a = 0) {z : Fin 4 → A} (hz : z ∉ H) :
    twice H z ≤ 1 / 4 := by
  have h0 : 0 ≤ rate H z := by
    apply Finset.expect_nonneg
    intro χ _
    unfold pass
    split <;> norm_num
  have hh := half H hk hz
  rw [twice_eq]
  exact (mul_le_mul hh hh h0 (by norm_num)).trans (by norm_num)

end Four.Fingerprint
