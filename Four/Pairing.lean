import Four.Operator

/-! A common denominator makes the two valuations in the adjoint
identity literally equal. The diagonal must vanish, even in even order. -/
noncomputable section
namespace Four.Layers
open scoped BigOperators Classical
open Matrix
variable {d : ℕ}

def denom (i : Fin 4) := 6 - 2 * i.val
def τ : Ang := ZMod.toAddCircle (1 : ZMod 1024)
def t (i : Fin 4) : Ang := (2 ^ denom i : ℕ) • τ

theorem t_ord (i : Fin 4) : (2 ^ ordExp i : ℕ) • t i = 0 := by
  rw [t, smul_smul, ← pow_add, show ordExp i + denom i = 10 by unfold ordExp denom; omega]
  change (1024 : ℕ) • ZMod.toAddCircle (1 : ZMod 1024) = 0
  rw [← map_nsmul, Nat.smul_one_eq_cast, ZMod.natCast_self, map_zero]

theorem top_t (i : Fin 4) : (2 ^ (ordExp i - 1) : ℕ) • t i = tauB 1 := by
  rw [t, smul_smul, ← pow_add, show ordExp i - 1 + denom i = 9 by unfold ordExp denom; omega]
  change (512 : ℕ) • ZMod.toAddCircle (1 : ZMod 1024) = ZMod.toAddCircle (1 : ZMod 2)
  rw [← map_nsmul, Nat.smul_one_eq_cast, ← Nat.cast_one (R := ZMod 2),
    ZMod.toAddCircle_natCast, ZMod.toAddCircle_natCast]
  congr 1
  norm_num

theorem scale (i j : Fin 4) : (2 ^ shift i j : ℤ) • t i = (2 ^ shift j i : ℤ) • t j := by
  have eq : shift i j + denom i = shift j i + denom j := by unfold shift denom; omega
  simp only [t, ← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_pow, natCast_zsmul,
    smul_smul, ← pow_add, eq]

variable (J : IntMat d)
def entry (i : Fin 4) (a : Fin d) (j : Fin 4) (b : Fin d) : Ang :=
  if i = j then J a b • t i else 0

def row (i : Fin 4) (a : Fin d) : R d →+ Ang :=
  extend (entry J i a) (by
    intro j b
    by_cases h : i = j
    · subst j
      simp only [entry, ite_true]
      rw [smul_comm, t_ord, smul_zero]
    · simp [entry, h])

def w : Bi (R d) :=
  extend (row J) (by
    intro i a
    apply Layers.ext
    intro j b
    simp only [AddMonoidHom.smul_apply, AddMonoidHom.zero_apply, row, extend_r, entry]
    split
    · rw [smul_comm, t_ord, smul_zero]
    · rw [smul_zero])

theorem w_r (i j : Fin 4) (a b : Fin d) :
    w J (r i a) (r j b) = if i = j then J a b • t i else 0 := by
  simp [w, row, entry]

def pullT {B : Type} [AddCommGroup B] (F : Bi B) (U : B →+ B) : Bi B :=
  AddMonoidHom.mk' (fun x => (F x).comp U) (by intro x y; ext z; simp)
@[simp] theorem pullT_apply {B : Type} [AddCommGroup B] (F : Bi B) (U : B →+ B) (x y : B) :
    pullT F U x y = F x (U y) := rfl

theorem alt_of_generators (F : Bi (R d))
    (h : ∀ i j a b, F (r i a) (r j b) = -F (r j b) (r i a))
    (hd : ∀ i a, F (r i a) (r i a) = 0) : IsAlt F := by
  have sk : F = -F.flip := by
    apply Layers.ext
    intro i a
    apply Layers.ext
    exact fun j b => h i j a b
  intro x
  induction x using induct with
  | z => simp
  | s u v hu hv =>
    have e : F u v = -F v u := by exact congrArg (fun f : Bi (R d) => f u v) sk
    simp only [map_add, AddMonoidHom.add_apply, hu, hv, e]
    abel
  | u => apply hd

theorem w_alt (hJ : Jᵀ = -J) : IsAlt (w J) := by
  have hw (a b : Fin d) : J b a = -J a b := congrArg (fun L : IntMat d => L a b) hJ
  apply alt_of_generators
  · intro i j a b
    by_cases h : i = j
    · subst j
      simp only [w_r, ite_true, hw a b, neg_smul, neg_neg]
    · simp [w_r, h, Ne.symm h]
  · intro i a
    have := hw a a
    have ha : J a a = 0 := by omega
    simp [w_r, ha]

variable (M : Fin 4 → Fin 4 → IntMat d)

theorem w_U (i j : Fin 4) (a b : Fin d) :
    w J (r i a) (U M (r j b)) = ((J * M i j) a b) • (2 ^ shift i j : ℤ) • t i := by
  rw [U_r, map_sum, Finset.sum_eq_single i]
  · rw [map_sum, Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_zsmul, w_r, ite_eq_left rfl, smul_smul, smul_smul]
    congr 1
    ring
  · intro k _ hne
    simp only [map_sum, map_zsmul, w_r, ite_eq_right (Ne.symm hne), smul_zero, Finset.sum_const_zero]
  · simp

theorem wU_alt (H : Coeff J M) : IsAlt (pullT (w J) (U M)) := by
  apply alt_of_generators
  · intro i j a b
    have id : (J * M j i)ᵀ = -(J * M i j) := by
      rw [transpose_mul, H.skew, mul_neg, H.adj]
    have he : (J * M j i) b a = -(J * M i j) a b := congrArg (fun f : IntMat d => f a b) id
    rw [pullT_apply, pullT_apply, w_U, w_U, he, neg_smul, neg_neg, scale i j]
  · intro i a
    simp [w_U, H.diag]
end Four.Layers
