import Four.QuantumTree
import Four.Targets

/-! Exact deterministic communication upper bounds in the same bit-tree
model as the lower bounds. The fourth player always decides privately.
One question suffices on the promise and three suffice on every input. -/
noncomputable section
namespace Four
open scoped Classical
open Quantum

namespace Blackboard.Tree
variable {A : Type} {n k : ℕ}

/-- A fixed-length binary message followed by a continuation which may
depend on its entire transcript. Each node uses only the sender's input. -/
def sendBits (i : Fin 4) :
    {n : ℕ} → (A → Fin n → Bool) → ((Fin n → Bool) → Tree A) → Tree A
  | 0, _, next => next Fin.elim0
  | n+1, code, next =>
    .ask i (fun x => code x 0)
      (sendBits i (n := n) (fun x => Fin.tail (code x)) (fun v => next (Fin.cons true v)))
      (sendBits i (n := n) (fun x => Fin.tail (code x)) (fun v => next (Fin.cons false v)))

theorem sendBits_answer (i : Fin 4) (code : A → Fin n → Bool)
    (next : (Fin n → Bool) → Tree A) (z : Fin 4 → A) :
    (sendBits i code next).answer z = (next (code (z i))).answer z := by
  induction n with
  | zero =>
    rw [sendBits, show (Fin.elim0 : Fin 0 → Bool) = code (z i) from Subsingleton.elim _ _]
  | succ n ih =>
    rw [sendBits, answer, ih, ih]
    have he := Fin.cons_self_tail (code (z i))
    cases h : code (z i) 0 <;> simp only [h] at he <;> simp [he]

theorem sendBits_bits (i : Fin 4) (code : A → Fin n → Bool)
    (next : (Fin n → Bool) → Tree A) (z : Fin 4 → A) :
    (sendBits i code next).bits z = (next (code (z i))).bits z + n := by
  induction n with
  | zero =>
    rw [sendBits, show (Fin.elim0 : Fin 0 → Bool) = code (z i) from Subsingleton.elim _ _, add_zero]
  | succ n ih =>
    rw [sendBits, bits, ih, ih]
    have he := Fin.cons_self_tail (code (z i))
    cases h : code (z i) 0 <;> simp only [h] at he <;> simp [he, add_assoc]

theorem sendBits_depth (i : Fin 4) (code : A → Fin n → Bool)
    (next : (Fin n → Bool) → Tree A) (hn : ∀ v, (next v).depth = k) :
    (sendBits i code next).depth = k + n := by
  induction n with
  | zero => rw [sendBits, hn, add_zero]
  | succ n ih =>
    rw [sendBits, depth, ih _ _ (fun _ => hn _), ih _ _ (fun _ => hn _), max_self, add_assoc]

/-- Transmit one local question using the given bijective binary encoding. -/
def sendQuestion (code : A ≃ (Fin n → Bool)) (i : Fin 4) (next : A → Tree A) : Tree A :=
  sendBits i code (fun v => next (code.symm v))

theorem sendQuestion_answer (code : A ≃ (Fin n → Bool)) (i : Fin 4)
    (next : A → Tree A) (z : Fin 4 → A) :
    (sendQuestion code i next).answer z = (next (z i)).answer z := by
  rw [sendQuestion, sendBits_answer, Equiv.symm_apply_apply]

theorem sendQuestion_bits (code : A ≃ (Fin n → Bool)) (i : Fin 4)
    (next : A → Tree A) (z : Fin 4 → A) :
    (sendQuestion code i next).bits z = (next (z i)).bits z + n := by
  rw [sendQuestion, sendBits_bits, Equiv.symm_apply_apply]

theorem sendQuestion_depth (code : A ≃ (Fin n → Bool)) (i : Fin 4)
    (next : A → Tree A) (hn : ∀ x, (next x).depth = k) :
    (sendQuestion code i next).depth = k + n :=
  sendBits_depth i code _ (fun _ => hn _)

def outputBit (t : ℂ) : Bool := decide (t = 1)

theorem outputBit_correct {t : ℂ} (ht : Sign t) : bitSign (outputBit t) = t := by
  rcases ht with rfl | rfl <;> norm_num [outputBit, bitSign]

section
variable [AddCommGroup A] {P : Fin 4 → A × A →+ A} {s : A × A → ℂ}

/-- Player 0 transmits its question. Player 3 inverts the pair of
projections using that message and its own question. -/
def promiseTree (code : A ≃ (Fin n → Bool)) (hP : PairBij P) (s : A × A → ℂ) : Tree A :=
  let pair := Equiv.ofBijective (fun v => (P 0 v, P 3 v)) (hP 0 3 (by decide))
  sendQuestion code 0 fun x => .leaf 3 (fun y => outputBit (s (pair.symm (x,y))))

theorem promiseTree_correct (code : A ≃ (Fin n → Bool)) (hP : PairBij P)
    (hs : ∀ v, Sign (s v)) :
    (promiseTree code hP s).depth = n ∧
    (∀ z, (promiseTree code hP s).bits z = n) ∧
    ∀ v, (promiseTree code hP s).answer (questions P v) = s v := by
  let pair := Equiv.ofBijective (fun v => (P 0 v, P 3 v)) (hP 0 3 (by decide))
  unfold promiseTree
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [sendQuestion_depth _ _ _ (k := 0) (fun _ => rfl), zero_add]
  · intro z
    rw [sendQuestion_bits, bits, zero_add]
  · intro v
    rw [sendQuestion_answer, answer]
    change bitSign (outputBit (s (pair.symm (pair v)))) = s v
    rw [Equiv.symm_apply_apply, outputBit_correct (hs v)]

end

/-- Players 0, 1 and 2 transmit their questions to player 3. This works
for any sign function of the full input, including off the promise. -/
def totalTree (code : A ≃ (Fin n → Bool)) (target : (Fin 4 → A) → ℂ) : Tree A :=
  sendQuestion code 0 fun x =>
    sendQuestion code 1 fun y =>
      sendQuestion code 2 fun z =>
        .leaf 3 fun t => outputBit (target ![x,y,z,t])

theorem totalTree_correct (code : A ≃ (Fin n → Bool)) {target : (Fin 4 → A) → ℂ}
    (ht : ∀ z, Sign (target z)) :
    (totalTree code target).depth = 3*n ∧
    (∀ z, (totalTree code target).bits z = 3*n) ∧
    ∀ z, (totalTree code target).answer z = target z := by
  unfold totalTree
  refine ⟨?_, ?_, ?_⟩
  · have h₃ : 3*n = 0+n+n+n := by omega
    rw [h₃]
    apply sendQuestion_depth
    intro x
    apply sendQuestion_depth
    intro y
    apply sendQuestion_depth
    exact fun _ => rfl
  · intro z
    rw [sendQuestion_bits, sendQuestion_bits, sendQuestion_bits, bits]
    omega
  · intro z
    have hz : ![z 0, z 1, z 2, z 3] = z := by funext i; fin_cases i <;> rfl
    rw [sendQuestion_answer, sendQuestion_answer, sendQuestion_answer, answer, hz,
        outputBit_correct (ht z)]

end Blackboard.Tree

namespace Instance
open Blackboard.Tree
variable {d : ℕ}

/-- The fixed alphabet has exactly enough binary strings of length 56d. -/
def code (G : Instance d) : G.A ≃ (Fin (56*d) → Bool) :=
  Fintype.equivOfCardEq (by rw [G.size, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])

theorem promise_upper (G : Instance d) :
    ∃ T : Blackboard.Tree G.A, T.depth = 56*d ∧ (∀ z, T.bits z = 56*d) ∧
      ∀ v, T.answer (questions (proj G.T) v) = G.s v :=
  ⟨promiseTree G.code G.pairs G.s, promiseTree_correct G.code G.pairs G.sign⟩

theorem total_upper (G : Instance d) :
    ∃ T : Blackboard.Tree G.A, T.depth = 3*(56*d) ∧ (∀ z, T.bits z = 3*(56*d)) ∧
      ∀ z, T.answer z = totalSign (proj G.T) G.s z := by
  refine ⟨totalTree G.code _, totalTree_correct G.code ?_⟩
  intro z
  unfold totalSign
  split
  · exact G.sign _
  · exact Or.inl rfl

end Instance
end Four
