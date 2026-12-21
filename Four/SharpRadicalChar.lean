import Four.RadicalKernel

/-! The commutator character and its kernel. All means are uniform. -/

noncomputable section
namespace Four.SharpRadical
open Radical Finset
open scoped BigOperators ComplexConjugate Classical

variable {A : Type} [AddCommGroup A]

/-- At fixed v, the character of r is ξᵥ(r₁) times the conjugate of ξᵣ(v₁). -/
def commChar (H : AddSubgroup (A × AddChar A ℂ)) (v : H) : AddChar H ℂ where
  toFun r := phase r.val v.val
  map_zero_eq_one' := by simp [phase]
  map_add_eq_mul' r s := by
    simp [phase, AddChar.map_add_eq_mul]
    ring

variable [Fintype A] (H : AddSubgroup (A × AddChar A ℂ))

private lemma unit (χ : AddChar A ℂ) (x : A) : χ x * conj (χ x) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, χ.norm_apply, one_pow, Complex.ofReal_one]

theorem commChar_eq_zero (v : H) : commChar H v = 0 ↔ v.val ∈ radical H := by
  constructor
  · intro h
    refine ⟨v.property, fun w hw => ?_⟩
    have hh : v.val.2 w.1 * conj (w.2 v.val.1) = 1 := DFunLike.congr_fun h ⟨w, hw⟩
    have hn : w.2 v.val.1 * conj (w.2 v.val.1) ≠ 0 := by rw [unit]; exact one_ne_zero
    exact mul_right_cancel₀ (right_ne_zero_of_mul hn) (hh.trans (unit w.2 v.val.1).symm)
  · intro h
    ext r
    change v.val.2 r.val.1 * conj (r.val.2 v.val.1) = 1
    rw [h.2 r.val r.property, unit]

theorem commChar_mean (v : H) :
    (𝔼 r, commChar H v r) = if v.val ∈ radical H then 1 else 0 := by
  rw [AddChar.expect_eq_ite]
  simp only [commChar_eq_zero]

theorem commChar_diff (r t v : H) :
    commChar H (t + v) r * conj (commChar H t r) = commChar H v r := by
  have hadd : commChar H (t + v) r = commChar H v r * commChar H t r := by
    change phase r.val (t.val + v.val) = phase r.val v.val * phase r.val t.val
    simp only [phase, Prod.fst_add, Prod.snd_add, AddChar.add_apply, AddChar.map_add_eq_mul, map_mul]
    ring
  rw [hadd, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, AddChar.norm_apply,
    one_pow, Complex.ofReal_one, mul_one]

theorem density :
    (𝔼 v : H, if v.val ∈ radical H then (1 : ℝ) else 0) =
      (Nat.card (radical H) : ℝ) / Nat.card H := by
  rw [Fintype.expect_eq_sum_div_card, sum_boole, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  have hc : Nat.card {v : H // v.val ∈ radical H} = Nat.card (radical H) :=
    Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe (radical_le H)).toEquiv
  rw [hc]

end Four.SharpRadical
