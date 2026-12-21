import Four.ChoiceDef

/-! Four unequal orders. The additive extension is by cyclic generators, with
no linearity imposed on possible adversarial maps. -/
noncomputable section
namespace Four.Layers
open scoped BigOperators Classical
variable {d : ℕ}

abbrev R (d : ℕ) := (i : Fin 4) → Fin d → ZMod (2 ^ ordExp i)
abbrev A (d : ℕ) := R d × R d

def r (i : Fin 4) (a : Fin d) : R d := Pi.single i (Pi.single a 1)
def g (i : Fin 4) (a : Fin d) : A d := (r i a, 0)
def h (i : Fin 4) (a : Fin d) : A d := (0, r i a)

@[simp] theorem r_same (i : Fin 4) (a : Fin d) : r i a i a = 1 := by simp [r]
@[simp] theorem r_off (i j : Fin 4) (a : Fin d) (hne : j ≠ i) : r i a j = 0 := by
  simp [r, hne]
@[simp] theorem r_same_off (i : Fin 4) (a b : Fin d) (hne : b ≠ a) : r i a i b = 0 := by
  simp [r, hne]

theorem r_ord (i : Fin 4) (a : Fin d) : (2 ^ ordExp i : ℕ) • r i a = 0 := by
  ext j b
  by_cases hj : j = i
  · subst j
    by_cases hb : b = a
    · subst b
      simp only [Pi.smul_apply, r_same, Nat.smul_one_eq_cast, ZMod.natCast_self, Pi.zero_apply]
    · simp [hb]
  · simp [hj]

theorem expand (x : R d) : (∑ i, ∑ a, (x i a).val • r i a) = x := by
  ext j b
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [Finset.sum_eq_single j, Finset.sum_eq_single b]
  · simp
  · intro a _ hne
    simp [Ne.symm hne]
  · simp
  · intro i _ hne
    simp [Ne.symm hne]
  · simp

theorem induct {P : R d → Prop} (x : R d) (z : P 0)
    (s : ∀ a b, P a → P b → P (a+b)) (u : ∀ i a, P (r i a)) : P x := by
  have smul (v : R d) (hv : P v) (k : ℕ) : P (k • v) := by
    induction k with
    | zero => simpa
    | succ k ih => rw [succ_nsmul]; exact s _ _ ih hv
  rw [← expand x]
  apply Finset.sum_induction _ P s z
  intro i _
  apply Finset.sum_induction _ P s z
  intro a _
  exact smul _ (u i a) _

variable {B : Type} [AddCommGroup B]

theorem ext {F G : R d →+ B} (h : ∀ i a, F (r i a) = G (r i a)) : F = G := by
  apply AddMonoidHom.ext
  intro x
  rw [← expand x]
  simp only [map_sum, map_nsmul, h]

private theorem mod_smul {m : ℕ} (b : B) (hb : m • b = 0) (k : ℕ) :
    (k % m) • b = k • b := by
  calc
    _ = (k % m + m * (k / m)) • b := by rw [add_smul, mul_comm m, mul_smul, hb, smul_zero, add_zero]
    _ = k • b := by rw [Nat.mod_add_div]

def extend (f : Fin 4 → Fin d → B) (hf : ∀ i a, (2 ^ ordExp i : ℕ) • f i a = 0) :
    R d →+ B where
  toFun x := ∑ i, ∑ a, (x i a).val • f i a
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, ZMod.val_add, mod_smul _ (hf _ _), add_smul, Finset.sum_add_distrib]

@[simp] theorem extend_r (f : Fin 4 → Fin d → B) (hf : ∀ i a, (2 ^ ordExp i : ℕ) • f i a = 0)
    (i : Fin 4) (a : Fin d) : extend f hf (r i a) = f i a := by
  change (∑ j, ∑ b, (r i a j b).val • f j b) = _
  rw [Finset.sum_eq_single i, Finset.sum_eq_single a]
  · have : Fact (1 < 2 ^ ordExp i) := ⟨one_lt_pow₀ (by decide) (by unfold ordExp; omega)⟩
    rw [r_same, ZMod.val_one, one_smul]
  · intro b _ hne
    simp [hne]
  · simp
  · intro j _ hne
    simp [hne]
  · simp

theorem kill (x : R d) : (1024 : ℕ) • x = 0 := by
  induction x using induct with
  | z => simp
  | s u v hu hv => rw [smul_add, hu, hv, add_zero]
  | u i a =>
    have hd : (2 : ℕ) ^ ordExp i ∣ 1024 :=
      pow_dvd_pow 2 (show ordExp i ≤ 10 by unfold ordExp; omega)
    obtain ⟨k, hk⟩ := hd
    rw [hk, mul_comm, mul_smul, r_ord, smul_zero]

theorem exp_A (x : A d) : (1024 : ℕ) • x = 0 :=
  Prod.ext (kill _) (kill _)

theorem order_A (hd : 0 < d) : ∃ a : A d, addOrderOf a = 1024 := by
  let a : Fin d := ⟨0,hd⟩
  refine ⟨g 3 a, Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero (exp_A _)) ?_⟩
  have e := congrArg (fun x : A d => x.1 3 a) (addOrderOf_nsmul_eq_zero (g 3 a))
  change (addOrderOf (g 3 a)) • r (3:Fin 4) a 3 a = 0 at e
  rw [r_same] at e
  have l := addOrderOf_dvd_of_nsmul_eq_zero e
  rw [ZMod.addOrderOf_one] at l
  exact l

theorem card_R (d : ℕ) : Fintype.card (R d) = 2 ^ (28 * d) := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← Finset.sum_mul, show (∑ i : Fin 4, ordExp i) = 28 by decide]

theorem card_A (d : ℕ) : Fintype.card (A d) = 2 ^ (56 * d) := by
  rw [Fintype.card_prod, card_R, ← pow_add, ← add_mul]

end Four.Layers
