import Four.BinaryFreeCounts

/-! Ordered relations as explicit lists of pairs of points. Each pair (x,y) is
read as a positive occurrence of x followed by a negative occurrence of y. -/

noncomputable section
namespace Four.BinaryFree
open scoped Classical

variable {A : Type}

/-- Evaluation in the free group implements cancellation of adjacent inverse letters. -/
def evalPairs (L : List (A × A)) : FreeGroup A :=
  (L.map fun p => FreeGroup.of p.1 * (FreeGroup.of p.2)⁻¹).prod

/-- Count a pair as +1 at its first point and −1 at its second. -/
def pairCounts (L : List (A × A)) : A →₀ ℤ :=
  (L.map fun p => Finsupp.single p.1 (1 : ℤ) - Finsupp.single p.2 1).sum

theorem counts_pairs (L : List (A × A)) : counts (evalPairs L) = pairCounts L := by
  induction L with
  | nil => simp [evalPairs, pairCounts]
  | cons p L ih =>
    change counts (FreeGroup.of p.1 * (FreeGroup.of p.2)⁻¹ * evalPairs L) =
      Finsupp.single p.1 1 - Finsupp.single p.2 1 + pairCounts L
    rw [counts_mul, counts_mul, counts_inv, counts_of, counts_of, ih, sub_eq_add_neg]

/-- Every normalized point word has a representative with strictly alternating signs. -/
theorem delta_pairs (a : A) (w : FreeGroup A) : ∃ L, evalPairs L = Three.delta id a w := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨[], by simp [evalPairs]⟩
  | of x => exact ⟨[(x, a)], by simp [evalPairs, Three.delta]⟩
  | inv_of x _ => exact ⟨[(a, x)], by simp [evalPairs, Three.delta]⟩
  | mul x y ih ik =>
    obtain ⟨L, hL⟩ := ih
    obtain ⟨M, hM⟩ := ik
    refine ⟨L ++ M, ?_⟩
    rw [map_mul, ← hL, ← hM]
    simp [evalPairs]

variable {E : Type} [AddCommGroup E] {W : Fin 4 → Type} [∀ i, AddCommGroup (W i)]
variable (P : ∀ i, E →+ W i)

theorem raw_pairs (i : Fin 4) (L : List (E × E)) :
    raw P i (evalPairs L) = evalPairs (L.map fun p => (P i p.1, P i p.2)) := by
  induction L with
  | nil => simp [evalPairs]
  | cons p L ih =>
    change raw P i (FreeGroup.of p.1 * (FreeGroup.of p.2)⁻¹ * evalPairs L) =
      FreeGroup.of (P i p.1) * (FreeGroup.of (P i p.2))⁻¹ *
        evalPairs (L.map fun p => (P i p.1, P i p.2))
    rw [map_mul, map_mul, map_inv, raw_of, raw_of, ih]

/-- Vanishing integer fibre sums are equivalent to an explicit alternating list of
points of those multiplicities that freely cancels under each of the four readings. -/
theorem alternating_iff (heq : O P = K P) (n : E →₀ ℤ) :
    (∀ i, ∀ q : W i, (∑ x ∈ n.support with P i x = q, n x) = 0) ↔
      ∃ L : List (E × E), pairCounts L = n ∧
        ∀ i, evalPairs (L.map fun p => (P i p.1, P i p.2)) = 1 := by
  constructor
  · intro hn
    obtain ⟨w, hw, hr⟩ := (counts_iff P heq n).mp hn
    obtain ⟨L, hL⟩ := delta_pairs 0 w
    refine ⟨L, ?_, ?_⟩
    · rw [← counts_pairs, hL, hw]
    · intro i
      rw [← raw_pairs, hL, hr]
  · rintro ⟨L, rfl, hr⟩ i q
    rw [← counts_pairs, ← counts_raw_apply, raw_pairs, hr, counts_one]
    rfl

end Four.BinaryFree
