import Four.BinaryFree
import Mathlib.Algebra.FreeAbelianGroup.Finsupp

/-! The integer version of the lattice equality. Each margin is a sum on a fibre. -/

noncomputable section
namespace Four.BinaryFree
open scoped Classical

variable {A : Type}

/-- Signed multiplicities in a reduced word. -/
def counts (w : FreeGroup A) : A →₀ ℤ :=
  FreeAbelianGroup.toFinsupp (X := A) (Additive.ofMul (Abelianization.of w))

@[simp] theorem counts_one : counts (1 : FreeGroup A) = 0 := by
  unfold counts
  rw [map_one]
  exact map_zero _

@[simp] theorem counts_of (x : A) : counts (FreeGroup.of x) = Finsupp.single x 1 :=
  FreeAbelianGroup.toFinsupp_of x

@[simp] theorem counts_inv (v : FreeGroup A) : counts v⁻¹ = -(counts v) := by
  unfold counts
  rw [map_inv]
  exact map_neg _ (show FreeAbelianGroup A from Additive.ofMul (Abelianization.of v))

@[simp] theorem counts_mul (v w : FreeGroup A) : counts (v * w) = counts v + counts w := by
  unfold counts
  rw [map_mul]
  exact map_add _ (show FreeAbelianGroup A from Additive.ofMul (Abelianization.of v))
    (show FreeAbelianGroup A from Additive.ofMul (Abelianization.of w))

theorem counts_eq_zero (w : FreeGroup A) : counts w = 0 ↔ w ∈ commutator (FreeGroup A) := by
  rw [← Abelianization.ker_of, MonoidHom.mem_ker]
  let x : FreeAbelianGroup A := Additive.ofMul (Abelianization.of w)
  change (FreeAbelianGroup.equivFinsupp A) x = 0 ↔ x = 0
  exact (FreeAbelianGroup.equivFinsupp A).map_eq_zero_iff

theorem counts_surjective : Function.Surjective (counts (A := A)) := by
  intro n
  obtain ⟨x, hx⟩ := (FreeAbelianGroup.equivFinsupp A).surjective n
  obtain ⟨w, hw⟩ : ∃ w : FreeGroup A, Abelianization.of w = Additive.toMul x :=
    QuotientGroup.mk'_surjective (commutator (FreeGroup A)) (Additive.toMul x)
  exact ⟨w, by unfold counts; rw [hw]; exact hx⟩

variable {E : Type} [AddCommGroup E] {W : Fin 4 → Type} [∀ i, AddCommGroup (W i)]
variable (P : ∀ i, E →+ W i)

theorem counts_raw (i : Fin 4) (w : FreeGroup E) :
    counts (raw P i w) = (counts w).mapDomain (P i) := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of x => simp [Finsupp.mapDomain_single]
  | inv_of x ih =>
    rw [map_inv, counts_inv, ih, counts_inv]
    exact (map_neg (Finsupp.mapDomain.addMonoidHom (P i)) (counts (FreeGroup.of x))).symm
  | mul x y ih ik => rw [map_mul, counts_mul, ih, ik, counts_mul, Finsupp.mapDomain_add]

theorem counts_raw_apply (i : Fin 4) (w : FreeGroup E) (q : W i) :
    counts (raw P i w) q = ∑ x ∈ (counts w).support with P i x = q, counts w x := by
  rw [counts_raw]
  simp [Finsupp.mapDomain, Finsupp.sum, Finsupp.single_apply, Finset.sum_ite]

/-- Every finitely supported integer vector with all margins zero is realized by a
word with alternating signs that cancels in every reading, and conversely. -/
theorem counts_iff (heq : O P = K P) (n : E →₀ ℤ) :
    (∀ i, ∀ q : W i, (∑ x ∈ n.support with P i x = q, n x) = 0) ↔
      ∃ w, counts (Three.delta id 0 w) = n ∧ ∀ i, raw P i (Three.delta id 0 w) = 1 := by
  constructor
  · intro hn
    obtain ⟨v, rfl⟩ := counts_surjective n
    have hv : Abelianization.of v ∈ K P := by
      apply (mem_K P v).mpr
      intro i
      apply (counts_eq_zero _).mp
      ext q
      rw [counts_raw_apply]
      exact hn i q
    have hv' := (mem_K P v).mp hv
    rw [← heq] at hv
    obtain ⟨w, hw, h⟩ := hv
    have hc := normalize_counts P v w hv' h
    refine ⟨w, by unfold counts; rw [hc], ?_⟩
    intro i
    have hi := MonoidHom.mem_ker.mp (Subgroup.mem_iInf.mp hw i)
    rw [raw_delta, read_delta, ← read_gen, hi, map_one, map_one]
  · rintro ⟨w, rfl, hw⟩ i q
    rw [← counts_raw_apply, hw, counts_one]
    rfl

end Four.BinaryFree
