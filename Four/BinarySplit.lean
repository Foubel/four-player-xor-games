import Four.BinarySplitProjection

/-! A splitting of a nondegenerate alternating form compatible with a
self-adjoint endomorphism whose associated form is also alternating. -/

noncomputable section
namespace Four
namespace BinarySplit

variable {X : Type} [AddCommGroup X] {T : X →+ X} {ω : Bi X}

namespace Reduction
variable (B : Reduction T ω)

/-- T preserves the image of the projection to the remaining summand. -/
def op : B.R.range →+ B.R.range :=
  (T.comp B.R.range.subtype).codRestrict B.R.range (by
    rintro ⟨_,x,rfl⟩
    exact ⟨T x,B.RT x⟩)

lemma orth_right (x : B.R.range) (y : X) : ω x y = ω x (B.R y) := by
  obtain ⟨_,z,rfl⟩ := x
  exact (B.orth z y).symm

lemma nondegenerate (hn : ∀ x, (∀ y, ω x y = 0) → x = 0) :
    ∀ x, (∀ y, pair ω B.R.range B.R.range x y = 0) → x = 0 := by
  intro x hx
  apply Subtype.ext
  apply hn
  intro y
  rw [B.orth_right]
  exact hx (B.R.rangeRestrict y)

/-- Add the solution on the orthogonal to the projection to the first
T-cyclic subgroup. Its adjoint is the projection onto the second one. -/
lemma lift (ha : IsAlt ω) (d : B.R.range →+ B.R.range)
    (hd : ∀ x y : B.R.range, ω (d x) y + ω x (d y) = ω x y)
    (hdT : ∀ x, d (B.op x) = B.op (d x)) :
    ∃ D : X →+ X, (∀ x y, ω (D x) y + ω x (D y) = ω x y) ∧
      (∀ x, D (T x) = T (D x)) := by
  let f := d.comp B.R.rangeRestrict
  have hf (x y : X) : ω (f x) y + ω x (f y) = ω (B.R x) (B.R y) := by
    rw [B.orth_right (f x), skew ha x, B.orth_right (f y), ← skew ha]
    exact hd (B.R.rangeRestrict x) (B.R.rangeRestrict y)
  have hc (x : X) : f (T x) = B.op (f x) := by
    change d (B.R.rangeRestrict (T x)) = B.op (d _)
    rw [← hdT]
    exact congrArg d (Subtype.ext (B.RT x))
  refine ⟨B.p + B.R.range.subtype.comp f, ?_, ?_⟩
  · intro x y
    change ω (B.p x + ↑(f x)) y + ω x (B.p y + ↑(f y)) = _
    rw [map_add, AddMonoidHom.add_apply, map_add, add_add_add_comm, hf, B.split]
  · intro x
    change B.p (T x) + ↑(f (T x)) = T (B.p x + ↑(f x))
    rw [map_add, B.pT, hc]
    rfl

end Reduction

private theorem split_aux (n : ℕ) {X : Type} [AddCommGroup X] [Finite X]
    (hc : Nat.card X ≤ n) (h2 : ∀ x : X, x+x = 0) (T : X →+ X) (ω : Bi X)
    (ha : IsAlt ω) (hn : ∀ x, (∀ y, ω x y = 0) → x = 0)
    (ht : ∀ x, ω x (T x) = 0) (hs : ∀ x y, ω (T x) y = ω x (T y)) :
    ∃ D : X →+ X, (∀ x y, ω (D x) y + ω x (D y) = ω x y) ∧
      (∀ x, D (T x) = T (D x)) := by
  induction n generalizing X with
  | zero => exact (Nat.not_le_of_lt Nat.card_pos hc).elim
  | succ n ih =>
    rcases subsingleton_or_nontrivial X with h | h
    · exact ⟨0,fun x y => by simp [Subsingleton.elim x 0],fun _ => Subsingleton.elim _ _⟩
    obtain ⟨B⟩ := reduce h2 ha hn ht hs
    have hlt := AddSubgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr B.proper)
    rw [AddSubgroup.card_top] at hlt
    have hcard : Nat.card B.R.range ≤ n := Nat.le_of_lt_succ (hlt.trans_le hc)
    obtain ⟨d,hd,hdT⟩ := ih hcard (fun x => Subtype.ext (h2 x.val))
      B.op (pair ω B.R.range B.R.range) (fun x => ha x.val) (B.nondegenerate hn)
      (fun x => ht x.val) (fun x y => hs x.val y.val)
    exact B.lift ha d hd hdT

end BinarySplit

/-- On a finite elementary abelian 2-group, split a perfect alternating pairing
in a way that commutes with T. No invertibility hypothesis on T is needed. -/
theorem binary_split {X : Type} [AddCommGroup X] [Finite X]
    (h2 : ∀ x : X, x+x = 0) (T : X →+ X) (ω : Bi X)
    (ha : IsAlt ω) (hn : ∀ x, (∀ y, ω x y = 0) → x = 0)
    (ht : ∀ x, ω x (T x) = 0) (hs : ∀ x y, ω (T x) y = ω x (T y)) :
    ∃ D : X →+ X, (∀ x y, ω (D x) y + ω x (D y) = ω x y) ∧
      (∀ x, D (T x) = T (D x)) :=
  BinarySplit.split_aux (Nat.card X) le_rfl h2 T ω ha hn ht hs

end Four
