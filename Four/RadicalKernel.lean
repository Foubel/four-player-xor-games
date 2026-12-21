import Four.RadicalDef

/-! A scalar kernel invariant under simultaneous modulated translations.
Its translates with different commutator characters are orthogonal. -/

noncomputable section
namespace Four.Radical
open scoped BigOperators ComplexConjugate Classical
open Finset

variable {A : Type} [AddCommGroup A] [Fintype A]

def V (z : A × AddChar A ℂ) (f : A → ℂ) (x : A) :=
  conj (z.2 x) * f (x + z.1)

def coeff (f g : A → ℂ) (z : A × AddChar A ℂ) := 𝔼 x, V z f x * conj (g x)

def kernel (H : AddSubgroup (A × AddChar A ℂ)) (f : A → ℂ) (x y : A) :=
  𝔼 z : H, V z f x * conj (V z f y)

/-- The weighted translate of the kernel on the right. -/
def W (H : AddSubgroup (A × AddChar A ℂ)) (f g : A → ℂ)
    (z : A × AddChar A ℂ) (x y : A) :=
  conj (coeff f g z) * (kernel H f x (y - z.1) * conj (z.2 (y - z.1)))

def phase (z w : A × AddChar A ℂ) := w.2 z.1 * conj (z.2 w.1)

private lemma cancel (a b t : ℂ) (ht : t * conj t = 1) :
    t * a * conj (t * b) = a * conj b := by
  rw [map_mul, mul_mul_mul_comm, ht, one_mul]

private lemma unit (χ : AddChar A ℂ) (x : A) : χ x * conj (χ x) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, χ.norm_apply, one_pow, Complex.ofReal_one]

private lemma V_shift (z w : A × AddChar A ℂ) (f : A → ℂ) (x : A) :
    V z f (x + w.1) = conj (z.2 w.1) * (w.2 x * V (z + w) f x) := by
  simp only [V, Prod.snd_add, Prod.fst_add, AddChar.add_apply, AddChar.map_add_eq_mul,
    map_mul, add_assoc, add_comm w.1 z.1]
  calc
    _ = _ * (w.2 x * conj (w.2 x)) := (mul_one _).symm.trans (congrArg _ (unit w.2 x).symm)
    _ = _ := by ring

variable (H : AddSubgroup (A × AddChar A ℂ)) (f g : A → ℂ)

private lemma kernel_shift (w : H) (x y : A) :
    kernel H f (x + w.val.1) (y + w.val.1) =
      w.val.2 x * conj (w.val.2 y) * kernel H f x y := by
  unfold kernel
  rw [mul_expect]
  apply Fintype.expect_equiv (Equiv.addRight w)
  intro z
  change V z f (x + w.val.1) * conj (V z f (y + w.val.1)) =
    w.val.2 x * conj (w.val.2 y) * (V (z.val + w.val) f x * conj (V (z.val + w.val) f y))
  have hu : conj (z.val.2 w.val.1) * conj (conj (z.val.2 w.val.1)) = 1 := by
    rw [starRingEnd_self_apply, mul_comm, unit]
  rw [V_shift z.val w.val, V_shift z.val w.val, cancel _ _ _ hu, map_mul, mul_mul_mul_comm]

private lemma W_shift (z : A × AddChar A ℂ) (w : H) (x y : A) :
    W H f g z (x + w.val.1) (y + w.val.1) =
      (w.val.2 x * conj (w.val.2 y)) * (phase z w * W H f g z x y) := by
  unfold W
  rw [show y + w.val.1 - z.1 = y - z.1 + w.val.1 by abel,
      kernel_shift, AddChar.map_add_eq_mul z.2]
  simp only [phase, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj,
    map_mul, starRingEnd_apply, star_star]
  ring

private lemma phase_sub (z t w : A × AddChar A ℂ) :
    phase (z - t) w = phase z w * conj (phase t w) := by
  simp only [phase, sub_eq_add_neg, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
    AddChar.map_add_eq_mul, AddChar.add_apply, AddChar.neg_apply, AddChar.map_neg_eq_conj,
    map_mul, starRingEnd_apply, star_star]
  ring

private lemma phase_one (z w : A × AddChar A ℂ) (h : phase z w = 1) :
    z.2 w.1 = w.2 z.1 := by
  have he : z.2 w.1 * conj (z.2 w.1) = w.2 z.1 * conj (z.2 w.1) :=
    (unit z.2 w.1).trans h.symm
  exact mul_right_cancel₀ (right_ne_zero_of_mul (show z.2 w.1 * conj (z.2 w.1) ≠ 0 by
    rw [unit]; exact one_ne_zero)) he

/-- Hilbert–Schmidt inner product in the normalized counting measure. -/
def pair (z t : A × AddChar A ℂ) :=
  𝔼 x, 𝔼 y, W H f g z x y * conj (W H f g t x y)

private lemma pair_shift (z t : A × AddChar A ℂ) (w : H) :
    phase (z - t) w * pair H f g z t = pair H f g z t := by
  unfold pair
  simp_rw [mul_expect]
  refine Fintype.expect_equiv (Equiv.addRight w.val.1) _ _ fun x => ?_
  refine Fintype.expect_equiv (Equiv.addRight w.val.1) _ _ fun y => ?_
  have hu : (w.val.2 x * conj (w.val.2 y)) * conj (w.val.2 x * conj (w.val.2 y)) = 1 := by
    rw [map_mul, mul_mul_mul_comm, unit, starRingEnd_self_apply, mul_comm (conj _), unit, one_mul]
  simp only [Equiv.coe_addRight, W_shift, phase_sub]
  rw [cancel _ _ _ hu, map_mul]
  ring

theorem pair_zero (z t : H) (h : z.val - t.val ∉ radical H) :
    pair H f g z t = 0 := by
  by_contra hn
  apply h
  refine ⟨H.sub_mem z.property t.property, fun w hw => phase_one _ _ ?_⟩
  apply mul_right_cancel₀ hn
  rw [one_mul]
  exact pair_shift H f g z t ⟨w, hw⟩

end Four.Radical
