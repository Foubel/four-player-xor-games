import Four.BinarySplitPair

/-! Projections onto paired T-cyclic subgroups and their common orthogonal. -/

noncomputable section
namespace Four.BinarySplit

variable {X : Type} [AddCommGroup X] {T : X →+ X} {ω : Bi X}

/-- Project to U while preserving the pairing with V. Stability of both
subgroups and self-adjointness imply that the projection commutes with T. -/
theorem projection {U V : AddSubgroup X}
    (h : Function.Bijective (pair ω U V))
    (hU : ∀ x ∈ U, T x ∈ U) (hV : ∀ x ∈ V, T x ∈ V)
    (hs : ∀ x y, ω (T x) y = ω x (T y)) :
    ∃ p : X →+ X, (∀ x, p x ∈ U) ∧ (∀ x y, y ∈ V → ω (p x) y = ω x y) ∧
      (∀ x, p (T x) = T (p x)) := by
  let e := AddEquiv.ofBijective (pair ω U V) h
  let f := e.symm.toAddMonoidHom.comp (right ω V)
  let p := U.subtype.comp f
  have hp (x y : X) (hy : y ∈ V) : ω (p x) y = ω x y :=
    DFunLike.congr_fun (e.apply_symm_apply (right ω V x)) ⟨y,hy⟩
  refine ⟨p,fun x => (f x).property,hp,fun x => ?_⟩
  let z : U := ⟨T (p x),hU _ (f x).property⟩
  suffices f (T x) = z from congrArg Subtype.val this
  apply h.injective
  ext y
  change ω (p (T x)) y = ω (T (p x)) y
  rw [hp _ _ y.property, hs, hs, hp _ _ (hV _ y.property)]

/-- One step of the induction. The map R has strictly smaller image, with
ω(Rx,Ry) the part of the pairing left after the contribution of p. -/
structure Reduction (T : X →+ X) (ω : Bi X) where
  p : X →+ X
  R : X →+ X
  pT : ∀ x, p (T x) = T (p x)
  RT : ∀ x, R (T x) = T (R x)
  orth : ∀ x y, ω (R x) (R y) = ω (R x) y
  split : ∀ x y, (ω (p x) y + ω x (p y)) + ω (R x) (R y) = ω x y
  proper : R.range ≠ ⊤

/-- Subtract the projections to the two mutually paired isotropic subgroups. -/
theorem reduce [Finite X] [Nontrivial X] (h2 : ∀ x : X, x+x = 0)
    (ha : IsAlt ω) (hn : ∀ x, (∀ y, ω x y = 0) → x = 0)
    (ht : ∀ x, ω x (T x) = 0) (hs : ∀ x y, ω (T x) y = ω x (T y)) :
    Nonempty (Reduction T ω) := by
  obtain ⟨u,v,hu,h⟩ := paired_orbits h2 ha hn hs
  let U := orbit T u
  let V := orbit T v
  obtain ⟨p,hp,hpv,hpT⟩ := projection h (orbit_stable T u) (orbit_stable T v) hs
  obtain ⟨q,hq,hqu,hqT⟩ := projection (perfect_reverse ha h) (orbit_stable T v) (orbit_stable T u) hs
  let R := AddMonoidHom.id X - p - q
  have hR (x : X) : R x = x - p x - q x := rfl
  have hRU (x y : X) (hy : y ∈ U) : ω (R x) y = 0 := by
    rw [hR, map_sub, map_sub, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply,
      orbit_iso u ha ht hs _ (hp x) _ hy, hqu _ _ hy, sub_zero, sub_self]
  have hRV (x y : X) (hy : y ∈ V) : ω (R x) y = 0 := by
    rw [hR, map_sub, map_sub, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply,
      orbit_iso v ha ht hs _ (hq x) _ hy, hpv _ _ hy, sub_self, sub_zero]
  have horth (x y : X) : ω (R x) (R y) = ω (R x) y := by
    rw [hR y, map_sub, map_sub, hRU _ _ (hp y), hRV _ _ (hq y), sub_zero, sub_zero]
  have hadj (x y : X) : ω (q x) y = ω x (p y) := by
    rw [skew ha, ← hpv y _ (hq x), skew ha, neg_neg, hqu x _ (hp y)]
  refine ⟨⟨p,R,hpT,?_,horth,?_,?_⟩⟩
  · intro x
    rw [hR, hR, map_sub, map_sub, hpT, hqT]
  · intro x y
    rw [horth, hR, map_sub, map_sub, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, hadj]
    abel
  · intro htop
    obtain ⟨x,hx⟩ := (show u ∈ R.range by rw [htop]; exact AddSubgroup.mem_top _)
    let z : U := ⟨u,mem_orbit T u 0⟩
    have hz : pair ω U V z = 0 := by
      ext y
      change ω u y = 0
      rw [← hx]
      exact hRV x _ y.property
    exact hu (congrArg Subtype.val (h.injective (hz.trans (map_zero _).symm)))

end Four.BinarySplit
