import Four.QuantumProtocol

/-! Classical interactive public-blackboard protocols after all randomness has
been fixed. A node names the next speaker and a Boolean function of that
speaker's question. A leaf permits a private decision by a designated player.
All these choices may depend on the complete preceding bit transcript. -/
noncomputable section
namespace Four.Blackboard
open scoped BigOperators Classical
open Quantum

inductive Tree (A : Type) where
  | leaf (who : Fin 4) (out : A → Bool)
  | ask (who : Fin 4) (send : A → Bool) (yes no : Tree A)

namespace Tree
variable {A : Type}

def answer : Tree A → (Fin 4 → A) → ℂ
  | .leaf i out, z => bitSign (out (z i))
  | .ask i send yes no, z => if send (z i) then yes.answer z else no.answer z

def bits : Tree A → (Fin 4 → A) → ℕ
  | .leaf _ _, _ => 0
  | .ask i send yes no, z => (if send (z i) then yes.bits z else no.bits z) + 1

def depth : Tree A → ℕ
  | .leaf _ _ => 0
  | .ask _ _ yes no => max yes.depth no.depth + 1

/-- Truncation permits arbitrary behavior outside the promise. -/
def truncate : ℕ → Tree A → Tree A
  | _, .leaf i out => .leaf i out
  | 0, .ask i _ _ _ => .leaf i (fun _ => true)
  | n+1, .ask i send yes no => .ask i send (yes.truncate n) (no.truncate n)

theorem answer_sign (T : Tree A) (z : Fin 4 → A) : Sign (T.answer z) := by
  induction T with
  | leaf i out => cases h : out (z i) <;> simp [answer, h, bitSign, Sign]
  | ask i send yes no hy hn =>
    simp only [answer]
    split <;> assumption

theorem depth_truncate (T : Tree A) (n : ℕ) : (T.truncate n).depth ≤ n := by
  induction T generalizing n with
  | leaf i out => cases n <;> simp [truncate, depth]
  | ask i send yes no hy hn =>
    cases n with
    | zero => simp [truncate, depth]
    | succ n => simp [truncate, depth, hy n, hn n]

theorem answer_truncate (T : Tree A) (n : ℕ) (z : Fin 4 → A) (h : T.bits z ≤ n) :
    (T.truncate n).answer z = T.answer z := by
  induction T generalizing n with
  | leaf i out => cases n <;> rfl
  | ask i send yes no hy hn =>
    cases n with
    | zero => simp [bits] at h
    | succ n =>
      cases he : send (z i)
      · simp [bits, he] at h
        simp [answer, truncate, he, hn n h]
      · simp [bits, he] at h
        simp [answer, truncate, he, hy n h]

end Tree

variable {A : Type}

def restrictWeight (f : Fin 4 → A → ℂ) (i : Fin 4) (g : A → ℂ) : Fin 4 → A → ℂ :=
  fun j x => f j x * if j = i then g x else 1

theorem restrict_bounded {f : Fin 4 → A → ℂ} (hf : ∀ i x, ‖f i x‖ ≤ 1)
    (i : Fin 4) {g : A → ℂ} (hg : ∀ x, ‖g x‖ ≤ 1) :
    ∀ j x, ‖restrictWeight f i g j x‖ ≤ 1 := by
  intro j x
  rw [restrictWeight, norm_mul]
  refine (mul_le_mul_of_nonneg_right (hf j x) (norm_nonneg _)).trans ?_
  rw [one_mul]
  split
  · exact hg x
  · simp

theorem restrict_product (f : Fin 4 → A → ℂ) (i : Fin 4) (g : A → ℂ) (z : Fin 4 → A) :
    ∏ j, restrictWeight f i g j (z j) = (∏ j, f j (z j)) * g (z i) := by
  unfold restrictWeight
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq' i (fun j => g (z j))]

def testBit (send : A → Bool) (t : Bool) (x : A) : ℂ :=
  if send x = t then 1 else 0

theorem testBit_bounded (send : A → Bool) (t : Bool) :
    ∀ x, ‖testBit send t x‖ ≤ 1 := by
  intro x
  unfold testBit
  split <;> simp

variable [AddCommGroup A] [Fintype A]

def weighted (P : Fin 4 → A × A →+ A) (s : A × A → ℂ)
    (T : Tree A) (f : Fin 4 → A → ℂ) : ℂ :=
  𝔼 v, s v * (∏ j, f j (P j v)) * T.answer (questions P v)

theorem weighted_split (P : Fin 4 → A × A →+ A) (s : A × A → ℂ)
    (i : Fin 4) (send : A → Bool) (yes no : Tree A) (f : Fin 4 → A → ℂ) :
    weighted P s (.ask i send yes no) f =
      weighted P s yes (restrictWeight f i (testBit send true)) +
      weighted P s no (restrictWeight f i (testBit send false)) := by
  unfold weighted
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro v _
  rw [restrict_product f i _ (fun j => P j v), restrict_product f i _ (fun j => P j v)]
  cases he : send (P i v) <;> simp [Tree.answer, questions, testBit, he]

/-- A private final sign is absorbed into the leaf's own local weight.
Thus the correlation bound costs no extra factor of two for that decision. -/
theorem weighted_bound {P : Fin 4 → A × A →+ A} {s : A × A → ℂ} {B : ℝ}
    (hB : BiasBound P s B) (T : Tree A) (f : Fin 4 → A → ℂ)
    (hf : ∀ i x, ‖f i x‖ ≤ 1) : ‖weighted P s T f‖ ≤ (2 : ℝ)^T.depth * B := by
  have hb : 0 ≤ B := (norm_nonneg _).trans (hB f hf)
  induction T generalizing f with
  | leaf i out =>
    simp only [Tree.depth, pow_zero, one_mul]
    let g : A → ℂ := fun x => bitSign (out x)
    have hg : ∀ x, ‖g x‖ ≤ 1 := by
      intro x
      cases h : out x <;> simp [g, bitSign, h]
    refine le_of_eq_of_le ?_ (hB _ (restrict_bounded hf i hg))
    apply congrArg norm
    unfold weighted
    apply Finset.expect_congr rfl
    intro v _
    rw [restrict_product f i g (fun j => P j v), mul_assoc]
    rfl
  | ask i send yes no hy hn =>
    rw [weighted_split]
    have h₁ := hy _ (restrict_bounded hf i (testBit_bounded send true))
    have h₂ := hn _ (restrict_bounded hf i (testBit_bounded send false))
    let k := max yes.depth no.depth
    have hu : ∀ j : ℕ, j ≤ k → (2 : ℝ)^j * B ≤ 2^k * B := by
      intro j hj
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hb
    refine (norm_add_le _ _).trans ((add_le_add (h₁.trans (hu _ (le_max_left _ _)))
      (h₂.trans (hu _ (le_max_right _ _)))).trans ?_)
    change (2 : ℝ)^k * B + 2^k * B ≤ 2^(k+1) * B
    rw [pow_succ]
    exact le_of_eq (by ring)

end Four.Blackboard
