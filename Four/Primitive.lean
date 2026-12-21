import Four.Base
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
Quadratic primitives and alternating forms on finite abelian groups.

The two constructions use the same induction on a sum of cyclic projections.
The cyclic quadratic primitive uses divisibility only in the target circle.
-/

noncomputable section
namespace Four
variable {A : Type} [AddCommGroup A]

namespace Primitive

/-- A property of endomorphisms which contains the zero map and all maps
through finite cyclic groups, and is closed under addition, holds for the identity. -/
private theorem cyclic_induction
    [Finite A]
    (P : (A →+ A) → Prop) (h0 : P 0)
    (hadd : ∀ F G, P F → P G → P (F + G))
    (hcyc : ∀ (n : ℕ) [NeZero n] (g : ZMod n →+ A) (q : A →+ ZMod n), P (g.comp q)) :
    P (AddMonoidHom.id A) := by
  classical
  obtain ⟨ι, _, n, hn, ⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' A
  let g (i : ι) : ZMod (n i) →+ A :=
    e.symm.toAddMonoidHom.comp (DirectSum.of (fun j => ZMod (n j)) i)
  let q (i : ι) : A →+ ZMod (n i) :=
    { toFun := fun x => e x i
      map_zero' := by simp
      map_add' := by simp }
  have h : (∑ i, (g i).comp (q i)) = AddMonoidHom.id A := by
    ext x
    rw [AddMonoidHom.finsetSum_apply]
    change (∑ i, e.symm (DirectSum.of (fun j => ZMod (n j)) i (e x i))) = x
    rw [← map_sum, DirectSum.sum_univ_of, e.symm_apply_apply]
  rw [← h]
  apply Finset.sum_induction _ P hadd h0
  intro i _
  let : NeZero (n i) := ⟨by have := hn i; omega⟩
  exact hcyc (n i) (g i) (q i)

private theorem cyclic_mul (C : Bi A) {m : ℕ} (g : ZMod m →+ A) (i j : ℕ) :
    C (g i) (g j) = i • j • C (g 1) (g 1) := by
  have one (k : ℕ) : (k : ZMod m) = k • (1 : ZMod m) := by rw [nsmul_eq_mul, mul_one]
  rw [one i, one j, map_nsmul, map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply, map_nsmul]

/-- On a cyclic factor of order `m`, use `Q(i) = (i² - m i) • t` for any half
`t` of the diagonal value. The linear correction makes `Q(m) = 0`. -/
private theorem cyclic_polar (C : Bi A) {m : ℕ} [NeZero m] (g : ZMod m →+ A) :
    ∃ Q : ZMod m → Ang, Q 0 = 0 ∧
      ∀ x y, Q (x + y) = Q x + Q y + C (g x) (g y) := by
  let : DivisibleBy Ang ℕ := AddGroup.divisibleByNatOfDivisibleByInt Ang
  obtain ⟨t, ht⟩ := DivisibleBy.surjective_smul Ang ℕ (show (2 : ℕ) ≠ 0 by decide)
    (C (g 1) (g 1))
  let Q (i : ℕ) := (i * i) • t - (i * m) • t
  have hQ (i j : ℕ) : Q (i + j) = Q i + Q j + C (g i) (g j) := by
    rw [cyclic_mul, ← ht]
    dsimp [Q]
    module
  have hp : Function.Periodic Q m := by
    intro i
    rw [hQ, show Q m = 0 by simp [Q], ZMod.natCast_self, map_zero, map_zero, add_zero, add_zero]
  have hmod (i : ℕ) : Q (i % m) = Q i := by
    have h := hp.nsmul (i / m) (i % m)
    rw [smul_eq_mul, mul_comm, Nat.mod_add_div] at h
    exact h.symm
  refine ⟨fun x => Q x.val, by simp [Q], ?_⟩
  intro x y
  dsimp only
  rw [ZMod.val_add, hmod, hQ, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

private def cross (C : Bi A) (F G : A →+ A) : Bi A where
  toFun x := (C (F x)).comp G
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

end Primitive

open Primitive

/-- Symmetric circle-valued biadditive forms on finite abelian groups have
quadratic primitives vanishing at zero. -/
theorem polar_exists
    [Finite A]
    (C : Bi A) (hC : IsSymm C) : ∃ Q : A → Ang, Q 0 = 0 ∧ Polar Q C := by
  let P (F : A →+ A) := ∃ Q : A → Ang, Q 0 = 0 ∧
    ∀ x y, Q (x + y) = Q x + Q y + C (F x) (F y)
  have h : P (AddMonoidHom.id A) := by
    apply cyclic_induction
    · exact ⟨0, rfl, by simp⟩
    · rintro F G ⟨Q, hQ, hq⟩ ⟨R, hR, hr⟩
      refine ⟨fun x => Q x + R x + C (F x) (G x), by simp [hQ, hR], ?_⟩
      intro x y
      simp only [hq, hr, map_add, AddMonoidHom.add_apply]
      rw [hC (F y) (G x)]
      abel
    · intro m _ g q
      obtain ⟨Q, hQ, hq⟩ := cyclic_polar C g
      exact ⟨fun x => Q (q x), by simp [hQ], by simp [hq]⟩
  obtain ⟨Q, hQ, hq⟩ := h
  refine ⟨Q, hQ, fun x y => ?_⟩
  rw [hq, hQ, AddMonoidHom.id_apply, AddMonoidHom.id_apply]
  abel

/-- Every alternating form on a finite abelian group is the
antisymmetrization of a biadditive form. -/
theorem split_exists
    [Finite A]
    (C : Bi A) (hC : IsAlt C) : ∃ b : Bi A, ∀ x y, b x y - b y x = C x y := by
  have skew (x y : A) : C x y = - C y x := by
    have h := hC (x + y)
    simp only [map_add, AddMonoidHom.add_apply, hC x, hC y, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  let P (F : A →+ A) := ∃ b : Bi A, ∀ x y, b x y - b y x = C (F x) (F y)
  change P (AddMonoidHom.id A)
  apply cyclic_induction
  · exact ⟨0, by simp⟩
  · rintro F G ⟨b, hb⟩ ⟨c, hc⟩
    refine ⟨b + c + cross C F G, fun x y => ?_⟩
    simp only [AddMonoidHom.add_apply, map_add]
    rw [← hb, ← hc, skew (G x) (F y)]
    change b x y + c x y + C (F x) (G y) - (b y x + c y x + C (F y) (G x)) = _
    abel
  · intro m _ g q
    refine ⟨0, fun x y => ?_⟩
    have h := cyclic_mul C g (q x).val (q y).val
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hC, smul_zero, smul_zero] at h
    simp [h]

end Four
