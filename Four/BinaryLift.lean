import Four.BinaryLiftWords
import Four.BinaryGroup

/-! A compatible tuple of local biadditive forms realizes the commutator
pairings of an extension of the trivial character. -/

noncomputable section
namespace Four.BinaryLift
open BinaryFree BinaryGroup
open scoped commutatorElement

variable {E : Type} [AddCommGroup E] {W : Fin 4 → Type} [∀ i, AddCommGroup (W i)]
  (P : ∀ i, E →+ W i) (b : ∀ i, Bi (W i))

/-- The cocycle vanishes on the derived subgroup since each point is zero. -/
def derived : Character (commutator (∀ i, G W i)) where
  toFun x := Multiplicative.ofAdd (total b x.val)
  map_one' := congrArg Multiplicative.ofAdd (total_one b)
  map_mul' x y := by
    change Multiplicative.ofAdd (total b (x.val * y.val)) =
      Multiplicative.ofAdd (total b x.val + total b y.val)
    rw [total_mul]
    simp [point_derived]

theorem derived_single (i : Fin 4) (x y : W i) :
    (derived b (singleComm i (gen (W := W) i x) (gen (W := W) i y))).toAdd =
      b i x y - b i y x := by
  let d := singleComm i (gen (W := W) i x) (gen (W := W) i y)
  have he (j : Fin 4) :
      word b j (d.val j) =
        ⁅word b j (Pi.mulSingle i (gen (W := W) i x) j),
         word b j (Pi.mulSingle i (gen (W := W) i y) j)⁆ := by
    rw [← map_commutatorElement]
    rfl
  change ∑ j, (word b j (d.val j)).phase = _
  rw [Finset.sum_eq_single i]
  · rw [he, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, Twist.phase_comm, word_gen, word_gen]
  · intro j _ hj
    rw [he, Pi.mulSingle_eq_of_ne hj, map_one, commutatorElement_one_left, Twist.phase_one]
  · simp

/-- The sum of the four central coordinates is trivial on the clause image
and agrees on single commutators with the prescribed antisymmetrizations. -/
theorem extension (hb : ∀ v w, ∑ i, b i (P i v) (P i w) = 0) :
    ∃ e' : Extension (π P).range 1, ∀ i x y,
      e'.C i (gen (W := W) i x) (gen (W := W) i y) = b i x y - b i y x := by
  refine ⟨⟨derived b, ?_⟩, derived_single b⟩
  rintro _ _ ⟨w, rfl⟩
  exact congrArg Multiplicative.ofAdd (total_clause P b hb w)

end Four.BinaryLift
