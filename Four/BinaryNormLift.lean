import Four.BinaryNormAxis

/-! A commuting map on the fourth space acts simultaneously on the four readings.
An antisymmetrization identity on that space determines the other three. -/
noncomputable section
namespace Four.BinaryNorm

variable {E : Type} [AddCommGroup E] {W : Fin 4 → Type} [∀ i, AddCommGroup (W i)]
  {P : ∀ i, E →+ W i}

private lemma skew {X : Type} [AddCommGroup X] {C : Bi X} (ha : IsAlt C) (x y : X) :
    C x y = - C y x := by
  have h := ha (x + y)
  simp only [map_add, AddMonoidHom.add_apply, ha x, ha y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

namespace Coordinates

variable (N : Coordinates P)

/-- Compare two points with normalized coordinates (x,0) and (0,x).
The third readings agree, so their pairing vanishes by alternation. -/
theorem adjoint (hP : Full P) (C : ∀ i, Bi (W i)) (hC : ∀ i, IsAlt (C i))
    (hc : ∀ v w, ∑ i, C i (P i v) (P i w) = 0) :
    (∀ x, C 3 x (N.T x) = 0) ∧ (∀ x y, C 3 (N.T x) y = C 3 x (N.T y)) := by
  have ht (x : W 3) : C 3 x (N.T x) = 0 := by
    obtain ⟨v,h0,h1⟩ := hP 0 1 (by decide) ((N.J 0).symm x) 0
    obtain ⟨w,k0,k1⟩ := hP 0 1 (by decide) 0 ((N.J 1).symm x)
    have h2 : P 2 v = P 2 w := by
      apply (N.J 2).injective
      rw [N.two, N.two, h0, h1, k0, k1]
      simp
    have h3 : P 3 v = x := by rw [N.three, h0, h1]; simp
    have k3 : P 3 w = N.T x := by rw [N.three, k0, k1]; simp
    simpa only [Fin.sum_univ_four, h1, k0, h2, h3, k3, map_zero,
      AddMonoidHom.zero_apply, hC 2 _, zero_add] using hc v w
  refine ⟨ht, fun x y => ?_⟩
  have h := ht (x + y)
  simp only [map_add, AddMonoidHom.add_apply, ht x, ht y, zero_add, add_zero] at h
  rw [skew (hC 3)]
  exact (eq_neg_of_add_eq_zero_right h).symm

def transport (D : W 3 →+ W 3) (i : Fin 4) : W i →+ W i :=
  (N.J i).symm.toAddMonoidHom.comp (D.comp (N.J i).toAddMonoidHom)

theorem transport_apply (D : W 3 →+ W 3) (i : Fin 4) (x : W i) :
    N.J i (N.transport D i x) = D (N.J i x) :=
  (N.J i).apply_symm_apply _

theorem transport_last (D : W 3 →+ W 3) (x : W 3) : N.transport D 3 x = D x := by
  rw [transport, N.j3]
  rfl

/-- It suffices to realize the first two transported readings. The other
two then follow from the coordinate formulas and commutation with T. -/
theorem preserves (hP : Full P) (D : W 3 →+ W 3) (hD : ∀ x, D (N.T x) = N.T (D x))
    (v : E) : ∃ u : E, ∀ i, P i u = N.transport D i (P i v) := by
  obtain ⟨u,h0,h1⟩ := hP 0 1 (by decide) (N.transport D 0 (P 0 v)) (N.transport D 1 (P 1 v))
  refine ⟨u, fun i => ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · change P 2 u = N.transport D 2 (P 2 v)
    apply (N.J 2).injective
    rw [N.two, h0, h1, N.transport_apply, N.transport_apply, N.transport_apply, N.two,
      map_add]
  · change P 3 u = N.transport D 3 (P 3 v)
    rw [N.transport_last, N.three, N.three, h0, h1, N.transport_apply, N.transport_apply,
      map_add, hD]

end Coordinates

private lemma others : ∀ i : Fin 4, i ≠ 3 → ∃ j k : Fin 4, i ≠ j ∧ i ≠ k ∧
    ∀ t : Fin 4, t = i ∨ t = j ∨ t = k ∨ t = 3 := by decide

/-- The error in the antisymmetrization has zero sum. If its fourth block
is zero, suppress two other blocks by lifting the two arguments separately. -/
theorem extend_skew (hP : Full P) (C b : ∀ i, Bi (W i))
    (hc : ∀ v w, ∑ i, C i (P i v) (P i w) = 0)
    (hb : ∀ v w, ∑ i, b i (P i v) (P i w) = 0)
    (hs : ∀ x y, b 3 x y - b 3 y x = C 3 x y) :
    ∀ i x y, b i x y - b i y x = C i x y := by
  intro i x y
  by_cases hi : i = 3
  · subst i; exact hs x y
  obtain ⟨j,k,hij,hik,cover⟩ := others i hi
  obtain ⟨v, hvi, hvj⟩ := hP i j hij x 0
  obtain ⟨w, hwi, hwk⟩ := hP i k hik y 0
  have he : ∑ t, (b t (P t v) (P t w) - b t (P t w) (P t v) - C t (P t v) (P t w)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hb, hb, hc, sub_zero, sub_zero]
  rw [Finset.sum_eq_single i] at he
  · rw [hvi, hwi] at he
    exact sub_eq_zero.mp he
  · intro t _ hti
    rcases cover t with heq | rfl | rfl | rfl
    · contradiction
    · simp [hvj]
    · simp [hwk]
    · rw [hs, sub_self]
  · simp

theorem lift_split (N : Coordinates P) (hP : Full P) (C : ∀ i, Bi (W i))
    (hC : ∀ i, IsAlt (C i)) (hc : ∀ v w, ∑ i, C i (P i v) (P i w) = 0)
    (D : W 3 →+ W 3) (hs : ∀ x y, C 3 (D x) y + C 3 x (D y) = C 3 x y)
    (hD : ∀ x, D (N.T x) = N.T (D x)) :
    ∃ b : ∀ i, Bi (W i), (∀ i x y, b i x y - b i y x = C i x y) ∧
      (∀ v w, ∑ i, b i (P i v) (P i w) = 0) := by
  let b := fun i => (C i).comp (N.transport D i)
  have hb (v w : E) : ∑ i, b i (P i v) (P i w) = 0 := by
    obtain ⟨u, hu⟩ := N.preserves hP D hD v
    simpa only [b, AddMonoidHom.comp_apply, hu] using hc u w
  refine ⟨b, extend_skew hP C b hc hb ?_, hb⟩
  intro x y
  change C 3 (N.transport D 3 x) y - C 3 (N.transport D 3 y) x = C 3 x y
  rw [N.transport_last, N.transport_last, skew (hC 3) (D y) x, sub_neg_eq_add, hs]

end Four.BinaryNorm

namespace Four.BinaryNorm
variable {E : Type} [AddCommGroup E] {W : Fin 4 → Type}
  [∀ i, AddCommGroup (W i)]

/-- Nondegenerate case of the simultaneous splitting lemma, reduced to
the single-space theorem on the fourth block. -/
theorem of_split
    (solve : (∀ x : W 3, x + x = 0) → ∀ (T : W 3 →+ W 3) (ω : Bi (W 3)), IsAlt ω →
      (∀ x, (∀ y, ω x y = 0) → x = 0) →
      (∀ x, ω x (T x) = 0) → (∀ x y, ω (T x) y = ω x (T y)) →
      ∃ D : W 3 →+ W 3, (∀ x y, ω (D x) y + ω x (D y) = ω x y) ∧ (∀ x, D (T x) = T (D x)))
    (h2 : ∀ i (x : W i), x + x = 0) (P : ∀ i, E →+ W i) (hP : Full P)
    (C : ∀ i, Bi (W i)) (hC : ∀ i, IsAlt (C i))
    (hc : ∀ v w, ∑ i, C i (P i v) (P i w) = 0)
    (hn : ∀ i (x : W i), (∀ y, C i x y = 0) → x = 0) :
    ∃ b : ∀ i, Bi (W i), (∀ i x y, b i x y - b i y x = C i x y) ∧
      (∀ v w, ∑ i, b i (P i v) (P i w) = 0) := by
  obtain ⟨N⟩ := coordinates P hP (vanish P hP C hc hn)
  obtain ⟨ht, ha⟩ := N.adjoint hP C hC hc
  obtain ⟨D, hs, hD⟩ := solve (h2 3) N.T (C 3) (hC 3) (hn 3) ht ha
  exact lift_split N hP C hC hc D hs hD

end Four.BinaryNorm

#print axioms Four.BinaryNorm.of_split
