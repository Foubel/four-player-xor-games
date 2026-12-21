import Four.BinarySplitOrbit
import Four.BinarySplitDual

/-! A pair of T-cyclic subgroups with perfect cross-pairing, obtained by
maximizing a cardinality instead of using a normal form for the operator. -/

noncomputable section
namespace Four.BinarySplit

variable {X : Type} [AddCommGroup X] {T : X →+ X} {ω : Bi X}

/-- Antidiagonal argument. At step k, pairing with the (n-k)-th iterate
of v kills the preceding generators and detects the k-th one. -/
theorem antidiagonal (h2 : ∀ x : X, x+x = 0) (ha : IsAlt ω)
    (hs : ∀ x y, ω (T x) y = ω x (T y))
    {u v : X} {n : ℕ} (htop : ω v (T^[n] u) ≠ 0)
    (hlow : ∀ y ∈ initial T u n, ω v y = 0)
    (k : ℕ) (hk : k ≤ n+1) {x : X} (hx : x ∈ initial T u k)
    (hperp : ∀ y ∈ orbit T v, ω x y = 0) : x = 0 := by
  induction k with
  | zero =>
    rw [initial_zero] at hx
    exact AddSubgroup.mem_bot.mp hx
  | succ k ih =>
    apply ih (by omega)
    rcases initial_step T u h2 k hx with h | h
    · exact h
    · have hsmall : initial T u k ≤ (ω (T^[n-k] v)).ker := by
        apply (AddSubgroup.closure_le _).mpr
        rintro _ ⟨i,hi,rfl⟩
        apply AddMonoidHom.mem_ker.mpr
        rw [iter_pair hs]
        exact hlow _ (mem_initial T u (by omega))
      have he := AddMonoidHom.mem_ker.mp (hsmall h)
      have hz : ω (T^[n-k] v) x = 0 := by
        rw [skew ha, hperp _ (mem_orbit T v (n-k)), neg_zero]
      rw [map_add, hz, zero_add, iter_pair hs, Nat.sub_add_cancel (by omega)] at he
      exact (htop he).elim

/-- A nonzero vector generating a largest T-cyclic subgroup has a partner of
the same size. Nondegeneracy on the first side forces the size comparison
opposite to maximality. -/
theorem paired_orbits [Finite X] [Nontrivial X] (h2 : ∀ x : X, x+x = 0)
    (ha : IsAlt ω) (hn : ∀ x, (∀ y, ω x y = 0) → x = 0)
    (hs : ∀ x y, ω (T x) y = ω x (T y)) :
    ∃ u v : X, u ≠ 0 ∧ Function.Bijective (pair ω (orbit T u) (orbit T v)) := by
  classical
  let : Fintype X := Fintype.ofFinite X
  obtain ⟨x,hx⟩ := exists_ne (0 : X)
  let A := Finset.univ.filter fun x : X => x ≠ 0
  have hA (y : X) : y ∈ A ↔ y ≠ 0 := by simp [A]
  obtain ⟨u,hu,hm⟩ := Finset.exists_max_image A (fun x => Nat.card (orbit T x))
    ⟨x,(hA x).mpr hx⟩
  have hu' := (hA u).mp hu
  obtain ⟨n,hind,hspan⟩ := last_iterate T u hu'
  obtain ⟨v,hv,hlow⟩ := separate hn _ hind
  have hv' : v ≠ 0 := by rintro rfl; exact hv (by simp)
  refine ⟨u,v,hu',perfect _ ?_ (hm v ((hA v).mpr hv'))⟩
  intro z hz
  apply Subtype.ext
  exact antidiagonal h2 ha hs hv hlow (n+1) le_rfl (hspan z.property)
    (fun y hy => hz ⟨y,hy⟩)

end Four.BinarySplit
