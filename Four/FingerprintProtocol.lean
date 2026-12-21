import Four.FingerprintChance
import Four.QuantumProtocol

/-! Two independent public membership tests and one copy of the promised
measurement. The fourth player alone computes the final sign. -/

noncomputable section
namespace Four.Fingerprint
open scoped BigOperators Classical
open Quantum

/-- Two four-bit residues and one local measurement outcome. -/
abbrev Packet := ZMod 16 × ZMod 16 × Bool
abbrev Transcript := Fin 3 → Packet

theorem packet_card : Fintype.card Packet = 2 ^ 9 := by simp [Packet, ZMod.card]
theorem transcript_card : Fintype.card Transcript = 2 ^ 27 := by
  simp [Transcript]

/-- A fixed nine-bit encoding is available separately at each sender. -/
def packetBits : Packet ≃ (Fin 9 → Bool) :=
  Fintype.equivOfCardEq (by rw [packet_card]; simp)

theorem published_card : Fintype.card (Transcript × Bool) = 2 ^ 28 := by
  rw [Fintype.card_prod, transcript_card, Fintype.card_bool]
  norm_num

variable {A : Type} [AddCommGroup A] [Finite A] (H : AddSubgroup (Fin 4 → A))

/-- The sending player sees only its local question, outcome, and public coins. -/
def packet (χ ξ : Coin H) (i : Fin 3) (x : A) (a : Bool) : Packet :=
  (send H χ i x, send H ξ i x, a)

/-- The receiver uses its own exact angles, its local bit, and the transcript. -/
def decideSign (χ ξ : Coin H) (m : Transcript) (x : A) (a : Bool) : ℂ :=
  if accepts (fun i => (m i).1) (localAngle H χ (Fin.last 3) x) ∧
     accepts (fun i => (m i).2.1) (localAngle H ξ (Fin.last 3) x)
  then oneDecision (fun i => (m i).2.2) a else 1

def run (χ ξ : Coin H) (z : Fin 4 → A) (a : Outcome) : ℂ :=
  decideSign H χ ξ (fun i => packet H χ ξ i (z i.castSucc) (a i.castSucc))
    (z (Fin.last 3)) (a (Fin.last 3))

theorem run_eq (χ ξ : Coin H) (z : Fin 4 → A) (a : Outcome) :
    run H χ ξ z a = if test H χ z ∧ test H ξ z then parity a else 1 := by
  rw [← oneDecision_eq]
  rfl

theorem run_sign (χ ξ : Coin H) (z : Fin 4 → A) (a : Outcome) : Sign (run H χ ξ z a) := by
  rw [run_eq]
  split
  · exact parity_sign _
  · exact Or.inl rfl

/-- Expectation over two independent public coins of the error probability
under the local measurement law. This law is independent of the coins. -/
def error (z : Fin 4 → A) (p : Outcome → ℝ) (s : ℂ) : ℝ :=
  𝔼 χ : Coin H, 𝔼 ξ : Coin H, ∑ a, if run H χ ξ z a = s then 0 else p a

theorem error_on {z : Fin 4 → A} (hz : z ∈ H) (p : Outcome → ℝ) (s : ℂ) :
    error H z p s = parityError p s := by
  simp [error, run_eq, fun χ => test_on H χ hz, parityError]

/-- Outside the subgroup, error requires both tests to pass. No property
of the signed expectation at that input is used. -/
theorem error_off {z : Fin 4 → A} (p : Outcome → ℝ) (hp : ∀ a, 0 ≤ p a)
    (ht : ∑ a, p a = 1) : error H z p 1 ≤ twice H z := by
  unfold error twice
  apply Finset.expect_le_expect
  intro χ _
  apply Finset.expect_le_expect
  intro ξ _
  by_cases h : test H χ z ∧ test H ξ z
  · rw [ite_eq_left h, ← ht]
    apply Finset.sum_le_sum
    intro a _
    split
    · exact hp a
    · exact le_rfl
  · simp [run_eq, h]

end Four.Fingerprint
