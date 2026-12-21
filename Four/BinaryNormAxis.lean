import Four.Base

/-! Pairwise surjectivity and zero total pairing identify the four nondegenerate
spaces. The original source group need not be finite or faithfully represented. -/
noncomputable section
namespace Four.BinaryNorm

variable {E : Type} [AddCommGroup E] {W : Fin 4 → Type} [∀ i, AddCommGroup (W i)]

abbrev Full (P : ∀ i, E →+ W i) :=
  ∀ i j : Fin 4, i ≠ j → ∀ x : W i, ∀ y : W j, ∃ v, P i v = x ∧ P j v = y

private lemma fourth : ∀ i j k : Fin 4, i ≠ j → k ≠ i → k ≠ j →
    ∃ l : Fin 4, k ≠ l ∧ ∀ t : Fin 4, t = i ∨ t = j ∨ t = k ∨ t = l := by
  decide

variable (P : ∀ i, E →+ W i) (hP : Full P)

abbrev Vanishing (P : ∀ i, E →+ W i) :=
  ∀ i j : Fin 4, i ≠ j → ∀ v, P i v = 0 → P j v = 0 → ∀ k, P k v = 0

include hP in
lemma vanish (C : ∀ i, Bi (W i)) (hc : ∀ v w, ∑ i, C i (P i v) (P i w) = 0)
    (hn : ∀ i (x : W i), (∀ y, C i x y = 0) → x = 0) : Vanishing P := by
  intro i j hij v hi hj k
  by_cases hki : k = i
  · subst k; exact hi
  by_cases hkj : k = j
  · subst k; exact hj
  obtain ⟨l,hkl,cover⟩ := fourth i j k hij hki hkj
  apply hn
  intro y
  obtain ⟨w, hw, hl⟩ := hP k l hkl y 0
  have he := hc v w
  rw [Finset.sum_eq_single k] at he
  · rwa [hw] at he
  · intro t _ htk
    rcases cover t with rfl | rfl | heq | rfl
    · simp [hi]
    · simp [hj]
    · contradiction
    · simp [hl]
  · simp

include hP in
/-- On the kernel of one reading, any other reading determines each of the rest.
The chosen sections are not assumed additive. -/
lemma axis (hv : Vanishing P) (i j k : Fin 4) (hij : i ≠ j) (hkj : k ≠ j) :
    ∃ f : W i ≃+ W k, ∀ v, P j v = 0 → f (P i v) = P k v := by
  choose s hsi hsj using (fun x : W i => hP i j hij x 0)
  have he (v : E) (hj : P j v = 0) : P k (s (P i v)) = P k v := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact hv i j hij _ (by simp [hsi]) (by simp [hsj, hj]) k
  let f : W i →+ W k := AddMonoidHom.mk' (fun x => P k (s x)) (by
    intro x y
    have H := he (s x + s y) (by simp [hsj])
    simpa only [map_add, hsi] using H)
  have hb : Function.Bijective f := by
    constructor
    · intro x y heq
      have hh := hv k j hkj (s x - s y)
        (by rw [map_sub]; exact sub_eq_zero.mpr heq) (by simp [hsj]) i
      simpa only [map_sub, hsi, sub_eq_zero] using hh
    · intro y
      obtain ⟨v, hkv, hjv⟩ := hP k j hkj y 0
      exact ⟨P i v, (he v hjv).trans hkv⟩
  exact ⟨AddEquiv.ofBijective f hb, he⟩

structure Coordinates (P : ∀ i, E →+ W i) where
  T : W 3 →+ W 3
  J : ∀ i, W i ≃+ W 3
  j3 : J 3 = AddEquiv.refl _
  two : ∀ v, J 2 (P 2 v) = J 0 (P 0 v) + J 1 (P 1 v)
  three : ∀ v, P 3 v = J 0 (P 0 v) + T (J 1 (P 1 v))

include hP in
lemma coordinates (hv : Vanishing P) : Nonempty (Coordinates P) := by
  obtain ⟨a, ha⟩ := axis P hP hv 0 1 3 (by decide) (by decide)
  obtain ⟨b, hb⟩ := axis P hP hv 1 0 3 (by decide) (by decide)
  obtain ⟨c, hc⟩ := axis P hP hv 2 1 3 (by decide) (by decide)
  obtain ⟨d, hd⟩ := axis P hP hv 1 0 2 (by decide) (by decide)
  let f := d.trans c
  let T := (f.symm.trans b).toAddMonoidHom
  let J : ∀ i, W i ≃+ W 3 := fun i =>
    match i with
    | 0 => a
    | 1 => f
    | 2 => c
    | 3 => AddEquiv.refl _
  refine ⟨⟨T, J, rfl, ?_, ?_⟩⟩
  · intro v
    change c (P 2 v) = a (P 0 v) + c (d (P 1 v))
    obtain ⟨u, h0, h1⟩ := hP 0 1 (by decide) (P 0 v) 0
    have h' : P 0 (v - u) = 0 := by simp [h0]
    have h2 := hd (v - u) h'
    rw [map_sub, h1, sub_zero] at h2
    rw [← h0, ha u h1, ← hc u h1, h2, ← map_add, ← map_add, add_sub_cancel]
  · intro v
    change P 3 v = a (P 0 v) + b (f.symm (f (P 1 v)))
    obtain ⟨u, h0, h1⟩ := hP 0 1 (by decide) (P 0 v) 0
    have h' : P 0 (v - u) = 0 := by simp [h0]
    have h3 := hb (v - u) h'
    rw [map_sub, h1, sub_zero] at h3
    rw [f.symm_apply_apply, ← h0, ha u h1, h3, ← map_add, add_sub_cancel]

end Four.BinaryNorm
