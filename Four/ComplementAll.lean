import Four.Base
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
Direct summands of bounded index inside arbitrary subgroups of a finite abelian
group killed by `2 ^ m`. Each recursive call removes a cyclic factor of
order at most `2 ^ m` and reduces the relative index by at least two.
-/
noncomputable section
namespace Four
namespace DirectFactorAll

variable {A : Type} [AddCommGroup A] {exp : ℕ}

/-- Every cyclic factor has order a power of two, at most `2 ^ exp`. -/
private theorem factors {ι : Type} {n : ι → ℕ}
    (hA : ∀ x : A, (2 ^ exp : ℕ) • x = 0)
    (e : A ≃+ DirectSum ι (fun i => ZMod (n i))) (i : ι) :
    ∃ d ≤ exp, n i = 2 ^ d := by
  classical
  let v : DirectSum ι (fun i => ZMod (n i)) :=
    DirectSum.of (fun j => ZMod (n j)) i 1
  have h : (2 ^ exp : ℕ) • v = 0 := by
    simpa using congrArg e (hA (e.symm v))
  have hi := congrArg (fun w : DirectSum ι (fun j => ZMod (n j)) => w i) h
  simp [v, ← map_nsmul, nsmul_eq_mul] at hi
  apply (Nat.dvd_prime_pow Nat.prime_two).mp
  exact (ZMod.natCast_eq_zero_iff (2 ^ exp) (n i)).mp (by simpa using hi)

private theorem to_two
    [Finite A]
    (hA : ∀ x : A, (2 ^ exp : ℕ) • x = 0) (a : A) (ha : a ≠ 0) :
    ∃ f : A →+ ZMod 2, ∃ x, f x ≠ 0 := by
  classical
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  have hex : ∃ i, e a i ≠ 0 := by
    by_contra! h
    apply ha
    apply e.injective
    rw [map_zero]
    exact DirectSum.ext h
  obtain ⟨i, _⟩ := hex
  have hd : 2 ∣ n i := by
    obtain ⟨d, _, he⟩ := factors hA e i
    cases d with
    | zero => have := hn i; simp [he] at this
    | succ d => rw [he, pow_succ]; exact dvd_mul_left _ _
  let q : A →+ ZMod (n i) :=
    { toFun := fun x => e x i
      map_zero' := by simp
      map_add' := by simp }
  refine ⟨(ZMod.castHom hd (ZMod 2)).toAddMonoidHom.comp q,
    e.symm (DirectSum.of (fun j => ZMod (n j)) i 1), ?_⟩
  simp [q, -ZMod.castHom_apply]

private theorem cyclic_eval {m : ℕ} [NeZero m] (f : ZMod m →+ ZMod 2) (x : ZMod m) :
    f x = x.val • f 1 := by
  rw [← map_nsmul, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

/-- Lift a nonzero binary character to a split cyclic quotient by selecting
a detected cyclic summand of minimal order. -/
private theorem lift_character
    [Finite A]
    (hA : ∀ x : A, (2 ^ exp : ℕ) • x = 0) (f : A →+ ZMod 2) (x : A) (hx : f x ≠ 0) :
    ∃ (m : ℕ) (_ : NeZero m), m ≤ 2 ^ exp ∧
      ∃ (p : A →+ ZMod m) (g : ZMod m →+ A),
        (∀ t, p (g t) = t) ∧ p.ker ≤ f.ker := by
  classical
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  let : ∀ i, NeZero (n i) := fun i => ⟨by have := hn i; omega⟩
  choose d hd he using factors hA e
  let g (i : ι) := e.symm.toAddMonoidHom.comp (DirectSum.of (fun j => ZMod (n j)) i)
  let c (i : ι) := f.comp (g i)
  let s := Finset.univ.filter (fun i => c i 1 ≠ 0)
  have hs : s.Nonempty := by
    by_contra h
    have hc (i : ι) : c i 1 = 0 := by
      by_contra h'
      exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩⟩
    have hf (w : DirectSum ι (fun j => ZMod (n j))) : f (e.symm w) = 0 := by
      induction w using DirectSum.induction_on with
      | zero => simp
      | of i t => change c i t = 0; rw [cyclic_eval, hc, smul_zero]
      | add u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
    exact hx (by simpa using hf (e x))
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s d hs
  have hi' := (Finset.mem_filter.mp hi).2
  have hdvd (j : ι) (hj : c j 1 ≠ 0) : n i ∣ n j := by
    rw [he i, he j]
    exact pow_dvd_pow _ (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
  let r (j : ι) : ZMod (n j) →+ ZMod (n i) :=
    if h : c j 1 ≠ 0 then (ZMod.castHom (hdvd j h) _).toAddMonoidHom else 0
  let p := (DirectSum.toAddMonoid r).comp e.toAddMonoidHom
  refine ⟨n i, inferInstance, ?_, p, g i, ?_, ?_⟩
  · rw [he i]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (hd i)
  · intro t
    simp [p, g, r, hi', ZMod.castHom_self]
  · have one : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    have hr (j : ι) (t : ZMod (n j)) : c i (r j t) = c j t := by
      change ((c i).comp (r j)) t = c j t
      rw [cyclic_eval, cyclic_eval (c j)]
      congr 1
      by_cases hj : c j 1 ≠ 0
      · simp [r, one _ hi', one _ hj, -ZMod.castHom_apply]
      · simp [r, not_ne_iff.mp hj]
    have hf (w : DirectSum ι (fun j => ZMod (n j))) :
        c i (DirectSum.toAddMonoid r w) = f (e.symm w) := by
      induction w using DirectSum.induction_on with
      | zero => simp
      | of j t => rw [DirectSum.toAddMonoid_of]; exact hr j t
      | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add]
    intro a ha
    change p a = 0 at ha
    change f a = 0
    have ht : c i (p a) = f a := by simpa [p] using hf (e a)
    rw [← ht, ha, map_zero]

/-- A nonzero binary character annihilating the given proper subgroup. -/
private theorem separate [Finite A] (hA : ∀ a : A, (2 ^ exp : ℕ) • a = 0)
    (H : AddSubgroup A) (hH : H ≠ ⊤) :
    ∃ f : A →+ ZMod 2, H ≤ f.ker ∧ ∃ x, f x ≠ 0 := by
  let q := QuotientAddGroup.mk' H
  have hq : Function.Surjective q := QuotientAddGroup.mk'_surjective H
  have hker : q.ker = H := QuotientAddGroup.ker_mk' H
  have hB (x : A ⧸ H) : (2 ^ exp : ℕ) • x = 0 := by
    obtain ⟨a, rfl⟩ := hq x
    rw [← map_nsmul, hA, map_zero]
  obtain ⟨a, _, ha⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hH)
  have hqa : q a ≠ 0 := by
    rw [Ne, ← AddMonoidHom.mem_ker, hker]
    exact ha
  obtain ⟨g, y, hy⟩ := to_two hB (q a) hqa
  obtain ⟨x, rfl⟩ := hq y
  refine ⟨g.comp q, ?_, x, hy⟩
  intro b hb
  have hqb : q b = 0 := by rw [← AddMonoidHom.mem_ker, hker]; exact hb
  rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, hqb, map_zero]

private theorem split_kernel {m : ℕ} (p : A →+ ZMod m) (g : ZMod m →+ A)
    (hpg : ∀ t, p (g t) = t) :
    ∃ r : A →+ p.ker, ∀ k : p.ker, r k = k := by
  let r := AddMonoidHom.id A - g.comp p
  have hr (a : A) : r a ∈ p.ker := by
    change p (a - g (p a)) = 0
    rw [map_sub, hpg, sub_self]
  refine ⟨r.codRestrict _ hr, fun k => ?_⟩
  apply Subtype.ext
  change (k : A) - g (p k) = k
  rw [show p k = 0 from k.property, map_zero, sub_zero]

/-- Passing to this kernel costs at most `2 ^ exp` in index and divides by at
least two the index of the subgroup remaining inside it. -/
private theorem step [Finite A] (hA : ∀ a : A, (2 ^ exp : ℕ) • a = 0)
    (H : AddSubgroup A) (hH : H ≠ ⊤) :
    ∃ L : AddSubgroup A, L.index ≤ 2 ^ exp ∧
      (H.comap L.subtype).index * 2 ≤ H.index ∧ ∃ r : A →+ L, ∀ l : L, r l = l := by
  obtain ⟨f, hHf, x, hx⟩ := separate hA H hH
  obtain ⟨m, _, hm, p, g, hpg, hp⟩ := lift_character hA f x hx
  refine ⟨p.ker, ?_, ?_, split_kernel p g hpg⟩
  · rw [AddSubgroup.index_ker]
    calc
      _ ≤ Nat.card (ZMod m) := Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = m := by rw [Nat.card_eq_fintype_card, ZMod.card]
      _ ≤ _ := hm
  · have hs : H ⊔ p.ker ≠ ⊤ := by
      intro he
      have h : H ⊔ p.ker ≤ f.ker := sup_le hHf hp
      rw [he] at h
      exact hx (h (show x ∈ (⊤ : AddSubgroup A) from trivial))
    have hidx : 2 ≤ (H ⊔ p.ker).index := by
      have h1 := mt AddSubgroup.index_eq_one.mp hs
      have h0 : 0 < (H ⊔ p.ker).index := Nat.card_pos
      omega
    change H.relIndex p.ker * 2 ≤ H.index
    calc
      _ ≤ H.relIndex p.ker * (H ⊔ p.ker).index := Nat.mul_le_mul_left _ hidx
      _ = H.index := by
        rw [← AddSubgroup.relIndex_sup_left p.ker H, AddSubgroup.relIndex_mul_index le_sup_left]

private theorem compose_retractions (L : AddSubgroup A) (K : AddSubgroup L)
    (r : A →+ L) (hr : ∀ l : L, r l = l) (p : L →+ K) (hp : ∀ k : K, p k = k) :
    ∃ s : A →+ K.map L.subtype, ∀ k : K.map L.subtype, s k = k := by
  let s := L.subtype.comp (K.subtype.comp (p.comp r))
  have hs (a : A) : s a ∈ K.map L.subtype := ⟨_, (p (r a)).property, rfl⟩
  refine ⟨s.codRestrict _ hs, ?_⟩
  rintro ⟨_, y, hy, rfl⟩
  apply Subtype.ext
  change (((p (r ↑y)) : L) : A) = (y : A)
  rw [hr y]
  exact congrArg (fun z : K => ((z : L) : A)) (hp ⟨y, hy⟩)

end DirectFactorAll

open DirectFactorAll

/-- A subgroup of a finite abelian group killed by `2 ^ m` contains a direct
summand of index at most the `m`th power of the original index. This includes
`m = 0`, when the ambient group is trivial. -/
theorem bounded_complement_all (m : ℕ) (A : Type) [AddCommGroup A] [Finite A]
    (hA : ∀ a : A, (2 ^ m : ℕ) • a = 0) (H : AddSubgroup A) :
    ∃ K : AddSubgroup A, K ≤ H ∧ K.index ≤ H.index ^ m ∧
      ∃ p : A →+ K, ∀ k : K, p k = k := by
  by_cases hH : H = ⊤
  · subst H
    exact ⟨⊤, le_rfl, by simp, (AddMonoidHom.id A).codRestrict ⊤ (fun _ => trivial), fun _ => rfl⟩
  obtain ⟨L, hL, hidx, r, hr⟩ := step hA H hH
  have hexp (x : L) : (2 ^ m : ℕ) • x = 0 := by
    apply Subtype.ext
    exact hA x
  have hlt : (H.comap L.subtype).index < H.index := by
    have : 0 < H.index := Nat.card_pos
    omega
  obtain ⟨K, hK, hKa, p, hp⟩ := bounded_complement_all m L hexp (H.comap L.subtype)
  refine ⟨K.map L.subtype, ?_, ?_, compose_retractions L K r hr p hp⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hK hx
  · rw [AddSubgroup.index_map_subtype]
    calc
      _ ≤ (H.comap L.subtype).index ^ m * 2 ^ m := Nat.mul_le_mul hKa hL
      _ = ((H.comap L.subtype).index * 2) ^ m := by rw [mul_pow]
      _ ≤ _ := Nat.pow_le_pow_left hidx _
termination_by H.index

end Four

#print axioms Four.bounded_complement_all
