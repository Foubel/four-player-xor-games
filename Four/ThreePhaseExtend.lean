import Four.Base
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Extending a phase character from the image of a group in an abelian group. -/
noncomputable section
namespace Four.Three
variable {G H A B C : Type} [Group G] [CommGroup H] [CommGroup A] [CommGroup B] [CommGroup C]

/-- First descend the phase to the image of `p`. Divisibility of ℝ/ℤ then allows
an extension along the inclusion of that image into the whole abelian group. -/
theorem extend_phase (p : G →* H) (χ : G →* Multiplicative Ang) (hk : p.ker ≤ χ.ker) :
    ∃ φ : H →* Multiplicative Ang, ∀ x, φ (p x) = χ x := by
  let d : p.range →* Multiplicative Ang :=
    p.rangeRestrict.liftOfSurjective p.rangeRestrict_surjective
      ⟨χ, by rw [MonoidHom.ker_rangeRestrict]; exact hk⟩
  have hd (x : G) : d (p.rangeRestrict x) = χ x := by
    simp only [d, MonoidHom.liftOfSurjective, MonoidHom.liftOfRightInverse_comp_apply]
  have hi : Function.Injective p.range.subtype.toAdditive := by
    intro x y hxy
    exact congrArg Additive.ofMul (Subtype.ext (show x.toMul.val = y.toMul.val from hxy))
  obtain ⟨φ,hφ⟩ := (Module.Baer.of_divisible Ang).extension_property_addMonoidHom
    p.range.subtype.toAdditive hi d.toAdditiveLeft
  refine ⟨φ.toMultiplicativeRight, fun x => ?_⟩
  have h := DFunLike.congr_fun hφ (Additive.ofMul (p.rangeRestrict x))
  exact (congrArg Multiplicative.ofAdd h).trans (hd x)

/-- A phase on a product is the sum of its restrictions to the factors. -/
theorem split_phase (p : G →* A) (q : G →* B) (r : G →* C)
    (χ : G →* Multiplicative Ang) (hk : p.ker ⊓ q.ker ⊓ r.ker ≤ χ.ker) :
    ∃ (u : A → Ang) (v : B → Ang) (w : C → Ang),
      ∀ x, u (p x) + v (q x) + w (r x) = (χ x).toAdd := by
  obtain ⟨φ,hφ⟩ := extend_phase ((p.prod q).prod r) χ
    (by rw [MonoidHom.ker_prod, MonoidHom.ker_prod]; exact hk)
  refine ⟨fun a => (φ ((a, 1), 1)).toAdd, fun b => (φ ((1, b), 1)).toAdd,
    fun c => (φ ((1, 1), c)).toAdd, fun x => ?_⟩
  change (φ ((p x, 1), 1) * φ ((1, q x), 1) * φ ((1, 1), r x)).toAdd = _
  rw [← map_mul, ← map_mul, ← hφ x]
  simp

end Four.Three
