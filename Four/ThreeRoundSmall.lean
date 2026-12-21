import Four.ThreeRound

/-! Padding a game with identity observables. For one or two active
players, a phase solution in fact rounds perfectly clause by clause. -/
noncomputable section
namespace Four.Three
open Round

variable {E X Y : Type} [Fintype E] {a : E → X} {b : E → Y}
  {p : E → ℝ} {s : E → ℂ}

/-- Supremal success one for two commuting families of binary observables. -/
def SupOneTwo (a : E → X) (b : E → Y) (s : E → ℂ) (p : E → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (ψ : H) (A : X → H ≃ₗᵢ[ℂ] H) (B : Y → H ≃ₗᵢ[ℂ] H),
    ‖ψ‖ = 1 ∧ (∀ x, A x * A x = 1) ∧ (∀ y, B y * B y = 1) ∧
    (∀ x y, Commute (A x) (B y)) ∧
    1 - δ < ∑ i, p i * ((1 + (s i * inner ℂ ψ ((A (a i) * B (b i)) ψ)).re) / 2)

/-- Supremal success one for one family of binary observables. -/
def SupOneOne (a : E → X) (s : E → ℂ) (p : E → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (ψ : H) (A : X → H ≃ₗᵢ[ℂ] H), ‖ψ‖ = 1 ∧ (∀ x, A x * A x = 1) ∧
    1 - δ < ∑ i, p i * ((1 + (s i * inner ℂ ψ (A (a i) ψ)).re) / 2)

theorem SupOneOne.pad (h : SupOneOne a s p) : SupOneTwo a (fun _ => ()) s p := by
  intro δ hδ
  obtain ⟨H, q, j, ψ, A, hψ, hA, hw⟩ := h δ hδ
  refine ⟨H, q, j, ψ, A, fun _ => 1, hψ, hA, fun _ => mul_one _, fun _ _ => Commute.one_right _, ?_⟩
  simpa only [mul_one] using hw

theorem SupOneTwo.pad (h : SupOneTwo a b s p) : SupOne a b (fun _ => ()) s p := by
  intro δ hδ
  obtain ⟨H, q, j, ψ, A, B, hψ, hA, hB, hab, hw⟩ := h δ hδ
  let D : Strategy X Y Unit H :=
    ⟨ψ, hψ, A, B, fun _ => 1, hA, hB, fun _ => mul_one _, hab,
     fun _ _ => Commute.one_right _, fun _ _ => Commute.one_right _⟩
  refine ⟨H, q, j, D, ?_⟩
  simpa only [D, Strategy.win, Strategy.clause, mul_one] using hw

private theorem round_difference (x y : Ang) (r : ℤ)
    (h : Four.e (x - y) = Four.e ((r / 4 : ℝ) : Ang)) :
    lower x = lower y + r := by
  have he : (((quarter x / 4 - quarter y / 4 - r / 4 : ℝ)) : Ang) = 0 := by
    rw [AddCircle.coe_sub, AddCircle.coe_sub, quarter_spec, quarter_spec,
        e_injective h, sub_self]
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp he
  rw [zsmul_eq_mul, mul_one] at hn
  have hx : quarter x = quarter y + ((4*n + r : ℤ) : ℝ) := by push_cast; linarith
  have hc : (4 : ZMod 4) = 0 := by decide
  unfold lower
  rw [hx, Int.floor_add_intCast]
  push_cast
  rw [hc, zero_mul, zero_add]

private theorem round_two (x y : Ang) (t : ℂ) (ht : Sign t) (h : Four.e (x - y) = t) :
    out (lower x) * out (lower y) = t.re := by
  have hsq : out (lower y) * out (lower y) = 1 := by
    rcases out_sign (lower y) with hy | hy <;> simp [hy]
  rcases ht with rfl | rfl
  · have hh := round_difference x y 0 (by simpa using h)
    simpa [hh] using hsq
  · have hh := round_difference x y 2 (by
      rw [show ((2 : ℤ) : ℝ) / 4 = 1/2 by norm_num, half_turn, h])
    have hn : ∀ t : ZMod 4, digit (t + 2) = -digit t := by decide
    have ho (t : ZMod 4) : out (t + 2) = -out t := by rw [out, hn, Int.cast_neg]; rfl
    push_cast at hh
    rw [hh, ho, neg_mul, hsq]
    simp

/-- Absorb the singleton player's phase into the first player's output.
The two remaining phases agree or differ by exactly half a turn after
negating the second phase. -/
theorem SupOneTwo.perfect (h : SupOneTwo a b s p) (hp : ∀ i, 0 < p i)
    (hmass : ∑ i, p i = 1) (hs : ∀ i, Sign (s i)) :
    ∃ (f : X → ℝ) (g : Y → ℝ), (∀ x, f x = 1 ∨ f x = -1) ∧
      (∀ y, g y = 1 ∨ g y = -1) ∧ ∀ i, f (a i) * g (b i) = (s i).re := by
  obtain ⟨u, v, w, hu⟩ := (h.pad.approx hp hmass hs).phase hs
  refine ⟨fun x => out (lower (u x + w ())), fun y => out (lower (-v y)),
    fun _ => out_sign _, fun _ => out_sign _, fun i => round_two _ _ _ (hs i) ?_⟩
  rw [sub_neg_eq_add, add_right_comm]
  exact hu i

theorem SupOneOne.perfect (h : SupOneOne a s p) (hp : ∀ i, 0 < p i)
    (hmass : ∑ i, p i = 1) (hs : ∀ i, Sign (s i)) :
    ∃ f : X → ℝ, (∀ x, f x = 1 ∨ f x = -1) ∧ ∀ i, f (a i) = (s i).re := by
  obtain ⟨f, g, hf, hg, he⟩ := h.pad.perfect hp hmass hs
  refine ⟨fun x => f x * g (), fun x => ?_, he⟩
  rcases hf x with h₁ | h₁ <;> rcases hg () with h₂ | h₂ <;> simp [h₁, h₂]

theorem SupOneTwo.classical (h : SupOneTwo a b s p) (hp : ∀ i, 0 < p i)
    (hmass : ∑ i, p i = 1) (hs : ∀ i, Sign (s i)) :
    ∃ (f : X → ℝ) (g : Y → ℝ), (∀ x, f x = 1 ∨ f x = -1) ∧
      (∀ y, g y = 1 ∨ g y = -1) ∧
      ∑ i, p i * ((s i).re * f (a i) * g (b i)) = 1 := by
  obtain ⟨f, g, hf, hg, he⟩ := h.perfect hp hmass hs
  refine ⟨f, g, hf, hg, Eq.trans ?_ hmass⟩
  apply Fintype.sum_congr
  intro i
  rw [mul_assoc (s i).re, he]
  rcases hs i with hi | hi <;> simp [hi]

theorem SupOneOne.classical (h : SupOneOne a s p) (hp : ∀ i, 0 < p i)
    (hmass : ∑ i, p i = 1) (hs : ∀ i, Sign (s i)) :
    ∃ f : X → ℝ, (∀ x, f x = 1 ∨ f x = -1) ∧
      ∑ i, p i * ((s i).re * f (a i)) = 1 := by
  obtain ⟨f, hf, he⟩ := h.perfect hp hmass hs
  refine ⟨f, hf, Eq.trans ?_ hmass⟩
  apply Fintype.sum_congr
  intro i
  rw [he]
  rcases hs i with hi | hi <;> simp [hi]

end Four.Three
