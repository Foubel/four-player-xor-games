import Four.FingerprintProtocol
import Four.Targets

/-! The 27-bit public-coin protocol for the total extension of a promised
game. The quantum strategy needs to be perfect only on the promise. -/

noncomputable section
namespace Four
open scoped BigOperators Classical
open Quantum

variable {A : Type} [AddCommGroup A]

namespace Fingerprint

/-- Subgroup of promised input tuples. -/
def promise (P : Fin 4 → A × A →+ A) : AddSubgroup (Fin 4 → A) :=
  (AddMonoidHom.mk' (questions P) (by intro x y; ext i; simp [questions])).range

theorem mem_promise (P : Fin 4 → A × A →+ A) (z : Fin 4 → A) :
    z ∈ promise P ↔ ∃ v, questions P v = z := Iff.rfl

end Fingerprint

variable [Fintype A]

/-- Three public messages of nine bits, with local output at the fourth
player. The two character tests have one-sided error. A single quantum
measurement supplies the signs used when both tests accept. -/
def TwentySevenBit (P : Fin 4 → A × A →+ A) (s : A × A → ℂ) : Prop :=
  let H := Fingerprint.promise P
  Fintype.card Fingerprint.Packet = 2 ^ 9 ∧
  Fintype.card Fingerprint.Transcript = 2 ^ 27 ∧
  Function.Bijective (Fingerprint.publicCharacter H) ∧
  (∀ χ ξ z a, Sign (Fingerprint.run H χ ξ z a)) ∧
  (∀ z ∈ H, ∀ χ, Fingerprint.test H χ z) ∧
  (∀ z ∉ H, Fingerprint.rate H z ≤ 1 / 2 ∧ Fingerprint.twice H z ≤ 1 / 4) ∧
  ∃ (ψ : QState A) (M : QMeasurements A),
    QNormalized ψ ∧ (∀ i u, QBinary (M i u)) ∧
    (∀ z a, 0 ≤ born ψ M z a) ∧ (∀ z, ∑ a, born ψ M z a = 1) ∧
    (∀ v, Fingerprint.error H (questions P v) (born ψ M (questions P v)) (s v) = 0) ∧
    (∀ z ∉ H, Fingerprint.error H z (born ψ M z) 1 ≤ 1 / 4) ∧
    ∀ z, Fingerprint.error H z (born ψ M z) (totalSign P s z) ≤ 1 / 4

theorem Perfect.twenty_seven_bits {P : Fin 4 → A × A →+ A} {s : A × A → ℂ}
    (h : Perfect P s) (hk : ∀ a : A, (1024 : ℕ) • a = 0)
    (hP : PairBij P) (hs : ∀ v, Sign (s v)) : TwentySevenBit P s := by
  obtain ⟨ψ,M,hψ,hM,hon⟩ := h
  let H := Fingerprint.promise P
  have he (v : A × A) :
      Fingerprint.error H (questions P v) (born ψ M (questions P v)) (s v) = 0 := by
    have hv : questions P v ∈ H := ⟨v,rfl⟩
    rw [Fingerprint.error_on H hv]
    exact born_exact ψ hψ M hM _ _ (hs v) (hon v)
  have ho (z : Fin 4 → A) (hz : z ∉ H) :
      Fingerprint.error H z (born ψ M z) 1 ≤ 1 / 4 :=
    (Fingerprint.error_off H _ (born_nonneg ψ M z) (born_total ψ hψ M hM z)).trans
      (Fingerprint.twice_off H hk hz)
  refine ⟨Fingerprint.packet_card, Fingerprint.transcript_card,
    Fingerprint.public_bijective H, Fingerprint.run_sign H,
    fun _ hz χ => Fingerprint.test_on H χ hz,
    fun _ hz => ⟨Fingerprint.half H hk hz, Fingerprint.twice_off H hk hz⟩,
    ψ,M,hψ,hM,born_nonneg ψ M,born_total ψ hψ M hM,he,ho,?_⟩
  intro z
  by_cases hz : ∃ v, questions P v = z
  · obtain ⟨v,rfl⟩ := hz
    rw [total_on hP, he]
    norm_num
  · rw [total_off P s z (not_exists.mp hz)]
    exact ho z hz

/-- Apply the original public-coin protocol to each certified instance. -/
theorem Instance.twenty_seven_bits {d : ℕ} (G : Instance d) :
    TwentySevenBit (proj G.T) G.s :=
  G.perfect.twenty_seven_bits G.kills G.pairs G.sign

end Four
