import Four.Operator
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Data.Nat.Choose.Sum

/-! The 4096th power retains precisely the order-three summand of the operator. -/
noncomputable section
namespace Four.Layers
variable {d : ℕ} (M : Fin 4 → Fin 4 → IntMat d)

/-- Multiplication by the distinguished cube root on the two coordinates. -/
def Z : AddMonoid.End (A d) :=
  AddMonoidHom.mk' (fun x => (-x.2, x.1 - x.2)) (by
    intro x y
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel)

@[simp] theorem Z_apply (x : A d) : Z x = (-x.2, x.1 - x.2) := rfl

/-- The diagonal operator viewed in the endomorphism ring. -/
abbrev vEnd : AddMonoid.End (A d) := V M

/-- The original operator viewed in the endomorphism ring. -/
abbrev tEnd : AddMonoid.End (A d) := T M

theorem Z_cube : (Z : AddMonoid.End (A d)) ^ 3 = 1 := by
  apply AddMonoidHom.ext
  intro x
  change Z (Z (Z x)) = x
  apply Prod.ext <;> simp only [Z_apply] <;> abel

theorem Z_order_dvd : orderOf (Z : AddMonoid.End (A d)) ∣ 3 :=
  orderOf_dvd_of_pow_eq_one Z_cube

theorem Z_order (hd : 0 < d) : orderOf (Z : AddMonoid.End (A d)) = 3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  apply orderOf_eq_prime Z_cube
  intro hid
  have trivial (x : R d) : x = 0 := by
    have hc := congrArg (fun f : AddMonoid.End (A d) => (f (x, 0)).1) hid
    simpa using hc.symm
  obtain ⟨a, ha⟩ := order_A hd
  rw [show a = 0 from Prod.ext (trivial a.1) (trivial a.2), addOrderOf_zero] at ha
  omega

theorem T_split : tEnd M = vEnd M + Z := by
  apply AddMonoidHom.ext
  intro x
  change T M x = V M x + Z x
  apply Prod.ext <;> simp [V, T] <;> abel

theorem V_Z : Commute (vEnd M) Z := by
  apply AddMonoidHom.ext
  intro x
  change V M (Z x) = Z (V M x)
  simp [V]

private lemma small_dvd {a b k : ℕ} (h : 4096 * a = b * k)
    (hk : k ≠ 0) (hl : k < 4) : 1024 ∣ b := by
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl
  · exact ⟨4 * a, by omega⟩
  · exact ⟨2 * a, by omega⟩
  · exact ⟨b - 1364 * a, by omega⟩

private lemma choose_dvd {k : ℕ} (hk : k ≠ 0) (hl : k < 4) :
    1024 ∣ Nat.choose 4096 k := by
  cases k with
  | zero => contradiction
  | succ k => exact small_dvd (Nat.add_one_mul_choose_eq 4095 k) hk hl

private lemma elim_binomial {S : Type} [Semiring S] {v z : S}
    (h : Commute v z) (hn : v ^ 4 = 0) (he : (1024 : S) = 0) :
    (v + z) ^ 4096 = z ^ 4096 := by
  rw [h.add_pow, Finset.sum_eq_single 0]
  · rw [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
  · intro k _ hk
    rcases lt_or_ge k 4 with hl | hl
    · obtain ⟨m, hm⟩ := choose_dvd hk hl
      rw [hm, Nat.cast_mul, Nat.cast_ofNat, he, zero_mul, mul_zero]
    · rw [pow_eq_zero_of_le hl hn, zero_mul, zero_mul]
  · simp

theorem T_pow_4096 : tEnd M ^ 4096 = Z := by
  have hn : vEnd M ^ 4 = 0 := by
    exact AddMonoidHom.ext (V_nil M)
  have he : (1024 : AddMonoid.End (A d)) = 0 := AddMonoidHom.ext exp_A
  rw [T_split, elim_binomial (V_Z M) hn he]
  rw [show 4096 = 3 * 1365 + 1 by rfl, pow_add, pow_mul, Z_cube, one_pow, one_mul, pow_one]

theorem tEnd_pow_apply (n : ℕ) (x : A d) : (tEnd M ^ n) x = (T M)^[n] x := rfl

/-- Direct statement for the endomorphism defined in Four.Operator. -/
theorem T_iterate_4096 (x : A d) : (T M)^[4096] x = (-x.2, x.1 - x.2) := by
  rw [← tEnd_pow_apply, T_pow_4096, Z_apply]

end Four.Layers

#print axioms Four.Layers.Z_cube
#print axioms Four.Layers.T_pow_4096
#print axioms Four.Layers.Z_order_dvd
#print axioms Four.Layers.Z_order
#print axioms Four.Layers.T_iterate_4096
