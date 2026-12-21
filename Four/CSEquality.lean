import Four.CSGame

/-! Equality in the Gowers estimate, including reconstruction of the biadditive polar form. -/
noncomputable section
namespace Four
open scoped BigOperators ComplexConjugate

namespace CS

lemma satMean {V : Type} [Fintype V] [Nonempty V] (f : V → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hm : 1 ≤ (𝔼 x, f x).re) (x : V) : 1 ≤ (f x).re := by
  let d : V → ℝ := fun v ↦ 1 - (f v).re
  have hd (v : V) (_ : v ∈ Finset.univ) : 0 ≤ d v :=
    sub_nonneg.mpr ((Complex.re_le_norm _).trans (hf v))
  have hz : (𝔼 v, d v) = 0 := by
    refine le_antisymm ?_ (Finset.expect_nonneg hd)
    unfold d
    rw [Finset.expect_sub_distrib, Fintype.expect_const, ← reMean]
    exact sub_nonpos.mpr hm
  exact (sub_eq_zero.mp ((Finset.expect_eq_zero_iff_of_nonneg hd).mp hz x
    (Finset.mem_univ _))).le

lemma satOne (z : ℂ) (hn : ‖z‖ ≤ 1) (hr : 1 ≤ z.re) : z = 1 := by
  have hz : z.re = 1 := le_antisymm ((Complex.re_le_norm _).trans hn) hr
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [Complex.sq_norm, Complex.normSq_apply, hz] at hsq
  apply Complex.ext hz
  rw [Complex.one_im, ← sq_eq_zero_iff]
  linarith only [sq_nonneg z.im, hsq]

lemma unitPhase (z : ℂ) (hz : ‖z‖ = 1) : ∃ t : Ang, z = e t := by
  let c : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  obtain ⟨t,ht⟩ := (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).surjective c
  rw [AddCircle.homeomorphCircle_apply] at ht
  exact ⟨t, congrArg (fun u : Circle ↦ (u : ℂ)) ht.symm⟩

variable {A : Type} [AddCommGroup A]

lemma diffOne (f : A → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (h x : A) :
    ‖dMul h f x‖ ≤ 1 := by
  rw [dMul, norm_mul, Complex.norm_conj]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hf _)

/-- It is enough to evaluate the third difference at zero in every triple of directions. -/
lemma quadOfDiff (S : A → Ang)
    (hS : ∀ h k l : A, dMul l (dMul k (dMul h (fun x ↦ e (S x)))) 0 = 1) : Quad S := by
  have h₃ (h k l : A) :
      S (l + k + h) - S (l + k) - (S (l + h) - S l) =
        S (k + h) - S k - (S h - S 0) := by
    have hh := hS h k l
    simp only [dMul_e, zero_add] at hh
    rw [← e_zero] at hh
    exact sub_eq_zero.mp (e_injective hh)
  let B : A → A → Ang := fun x y ↦ S (x + y) - S x - S y + S 0
  have hs (x y : A) : B x y = B y x := by
    dsimp only [B]
    rw [add_comm x y]
    abel
  have ha (x y z : A) : B (x + y) z = B x z + B y z := by
    have h := sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp (h₃ z y x))
    dsimp only [B]
    rw [h]
    abel
  have hb (x y z : A) : B x (y + z) = B x y + B x z := by
    rw [hs x, ha, hs y x, hs z x]
  let C := fun x ↦ AddMonoidHom.mk' (B x) (hb x)
  have hc (x y : A) : C (x + y) = C x + C y := by
    ext z
    exact ha x y z
  exact ⟨AddMonoidHom.mk' C hc, fun _ _ ↦ rfl⟩

variable [Fintype A]

lemma satCube (f : A → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hm : 1 ≤ u3 f) :
    ∀ h k l x : A, dMul l (dMul k (dMul h f)) x = 1 := by
  let D := fun h k l ↦ dMul l (dMul k (dMul h f))
  have hD (h k l x : A) : ‖D h k l x‖ ≤ 1 :=
    diffOne _ (diffOne _ (diffOne _ hf h) k) l x
  have h1 (h k l : A) : ‖𝔼 x, D h k l x‖ ≤ 1 := normOne _ (hD h k l)
  have h2 (h k : A) : ‖𝔼 l, 𝔼 x, D h k l x‖ ≤ 1 := normOne _ (h1 h k)
  have h3 (h : A) : ‖𝔼 k, 𝔼 l, 𝔼 x, D h k l x‖ ≤ 1 := normOne _ (h2 h)
  intro h k l x
  have a := satMean _ h3 hm h
  have b := satMean _ (h2 h) a k
  have c := satMean _ (h1 h k) b l
  exact satOne _ (hD h k l x) (satMean _ (hD h k l) c x)

end CS

/-- A function in the closed complex unit disc with maximal eighth moment is a quadratic phase. -/
theorem quad_of_u3_ge_one {A : Type} [AddCommGroup A] [Fintype A]
    (f : A → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (hm : 1 ≤ u3 f) :
    ∃ S : A → Ang, Quad S ∧ f = fun x ↦ e (S x) := by
  have hd := CS.satCube f hf hm
  have hun (x : A) : ‖f x‖ = 1 := by
    have h0 := congrArg norm (hd 0 0 0 x)
    simp only [dMul, add_zero, norm_mul, Complex.norm_conj, norm_one] at h0
    by_contra hn
    have hlt := pow_lt_one₀ (norm_nonneg _) (lt_of_le_of_ne (hf x) hn)
      (by decide : (8 : ℕ) ≠ 0)
    apply ne_of_lt hlt
    exact Eq.trans (by ring) h0
  choose S hS using fun x ↦ CS.unitPhase (f x) (hun x)
  refine ⟨S, CS.quadOfDiff S ?_, funext hS⟩
  rw [← funext hS]
  exact fun h k l ↦ hd h k l 0

end Four
