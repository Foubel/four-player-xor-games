import Four.QuantumThree

/-! Free reduction under agreement on a distinguished state. Agreement is
preserved by multiplication by contractions on the left. To handle a
suffix on the right, move it to commuting partners in reverse order. -/
noncomputable section
namespace Four.Three.Contractions

variable {M : Type*} [Monoid M] {E X : Type}

/-- An equivalence relation preserved by left application of elements of K. -/
structure Stable (K : Submonoid M) (R : M → M → Prop) : Prop where
  refl : ∀ x, R x x
  symm : ∀ {x y}, R x y → R y x
  trans : ∀ {x y z}, R x y → R y z → R x z
  left : ∀ {u x y}, u ∈ K → R x y → R (u * x) (u * y)

/-- Both orientations of a letter use the same observable. -/
def eval (U : X → M) (l : List (X × Bool)) : M :=
  (l.map (fun x => U x.1)).prod

@[simp] theorem eval_nil (U : X → M) : eval U [] = 1 := rfl
@[simp] theorem eval_cons (U : X → M) (x : X × Bool) (l : List (X × Bool)) :
    eval U (x :: l) = U x.1 * eval U l := rfl

theorem eval_append (U : X → M) (l r : List (X × Bool)) :
    eval U (l ++ r) = eval U l * eval U r := by
  simp [eval, List.prod_append]

variable {K : Submonoid M} {R : M → M → Prop}

theorem eval_mem {U : X → M} (hU : ∀ x, U x ∈ K) (l : List (X × Bool)) : eval U l ∈ K := by
  induction l with
  | nil => exact K.one_mem
  | cons x _ ih => exact K.mul_mem (hU x.1) ih

theorem eval_mul (U V : E → M) (hc : ∀ i j, Commute (U i) (V j)) (l : List (E × Bool)) :
    eval (fun e => U e * V e) l = eval U l * eval V l := by
  have he (l : List (E × Bool)) (j : E) : Commute (eval U l) (V j) := by
    induction l with
    | nil => exact Commute.one_left _
    | cons x _ ih => exact (hc x.1 j).mul_left ih
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [eval_cons, eval_cons, eval_cons, ih]
    exact (he l x.1).symm.mul_mul_mul_comm _ _

/-- Only questions that occur in a clause require partners or square laws. -/
def Active (a : E → X) (l : List (X × Bool)) : Prop :=
  ∀ x ∈ l, ∃ i, a i = x.1

variable {a : E → X} {U : X → M} {V : E → M}

structure Partners (K : Submonoid M) (R : M → M → Prop) (a : E → X)
    (U : X → M) (V : E → M) : Prop where
  local_mem : ∀ x, U x ∈ K
  other_mem : ∀ i, V i ∈ K
  comm : ∀ x i, Commute (U x) (V i)
  agree : ∀ i, R (U (a i)) (V i)
  square : ∀ i, R (U (a i) * U (a i)) 1

/-- The suffix applied to the state agrees with a reversed partner word
which commutes with every local observable, including inactive ones. -/
theorem Partners.suffix (p : Partners K R a U V) (h : Stable K R)
    {l : List (X × Bool)} (hl : Active a l) :
    ∃ B ∈ K, (∀ x, Commute (U x) B) ∧ R (eval U l) B := by
  induction l with
  | nil => exact ⟨1, K.one_mem, fun _ => Commute.one_right _, h.refl 1⟩
  | cons x l ih =>
    obtain ⟨i, hi⟩ := hl x List.mem_cons_self
    obtain ⟨B, hB, hcomm, hR⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
    refine ⟨B * V i, K.mul_mem hB (p.other_mem i),
      fun z => (hcomm z).mul_right (p.comm z i), ?_⟩
    rw [eval_cons, ← hi]
    refine h.trans (h.left (p.local_mem _) hR) ?_
    rw [(hcomm _).eq]
    exact h.left hB (p.agree i)

/-- A single deletion works at every position because the copied suffix
commutes with the two letters being cancelled. -/
theorem Partners.step (p : Partners K R a U V) (h : Stable K R)
    {l r : List (X × Bool)} (hl : Active a l) (hr : FreeGroup.Red.Step l r) :
    R (eval U l) (eval U r) := by
  obtain @⟨pre, tail, x, b⟩ := hr
  obtain ⟨i, hi⟩ := hl (x,b) (List.mem_append.mpr (Or.inr List.mem_cons_self))
  have ht : Active a tail := by
    intro y hy
    exact hl y (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hy))))
  obtain ⟨B, hB, hcomm, hR⟩ := p.suffix h ht
  change a i = x at hi
  rw [eval_append, eval_append]
  apply h.left (eval_mem p.local_mem pre)
  rw [eval_cons, eval_cons, ← mul_assoc]
  refine h.trans (h.left (K.mul_mem (p.local_mem _) (p.local_mem _)) hR) ?_
  refine h.trans ?_ (h.symm hR)
  rw [((hcomm _).mul_left (hcomm _)).eq]
  simpa only [hi, mul_one] using h.left hB (p.square i)

theorem Partners.red (p : Partners K R a U V) (h : Stable K R)
    {l r : List (X × Bool)} (hl : Active a l) (hr : FreeGroup.Red l r) :
    R (eval U l) (eval U r) := by
  induction hr with
  | refl => exact h.refl _
  | tail hred hstep ih =>
    exact h.trans ih (p.step h (fun x hx => hl x ((FreeGroup.Red.sublist hred).subset hx)) hstep)

/-- A trivial reading in a free group can be reduced to the empty word,
so its evaluation agrees with the identity on the state. -/
theorem Partners.cancel (p : Partners K R a U V) (h : Stable K R) (l : List (E × Bool))
    (hl : FreeGroup.map a (FreeGroup.mk l) = 1) :
    R (eval (fun i => U (a i)) l) 1 := by
  rw [FreeGroup.map.mk, FreeGroup.one_eq_mk] at hl
  obtain ⟨m, hm, hn⟩ := FreeGroup.Red.exact.mp hl
  rw [FreeGroup.Red.nil_iff.mp hn] at hm
  have ha : Active a (l.map (fun x => (a x.1, x.2))) := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact ⟨y.1, rfl⟩
  simpa only [eval, List.map_map, Function.comp_def, List.map_nil, List.prod_nil] using p.red h ha hm

/-- Multiplication of words representing scalar signs. The signs commute
with all operators, so only left stability is needed. -/
theorem Stable.scalar_word (h : Stable K R) (A T : E → M) (hA : ∀ i, A i ∈ K)
    (hT : ∀ i, T i ∈ K) (hc : ∀ i x, Commute (T i) x) (he : ∀ i, R (A i) (T i))
    (l : List (E × Bool)) : R (eval A l) (eval T l) := by
  induction l with
  | nil => exact h.refl _
  | cons x l ih =>
    rw [eval_cons, eval_cons]
    refine h.trans (h.left (hA _) ih) ?_
    have ht (U : M) : Commute (eval T l) U := by
      clear ih
      induction l with
      | nil => exact Commute.one_left _
      | cons y l ih' => exact (hc _ _).mul_left ih'
    rw [← (ht (A x.1)).eq, ← (ht (T x.1)).eq]
    exact h.left (eval_mem hT l) (he x.1)

end Four.Three.Contractions
