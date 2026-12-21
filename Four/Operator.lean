import Four.Layers

/-! The nilpotent perturbation and the order-three part of the endomorphism. -/
noncomputable section
namespace Four.Layers
open scoped BigOperators Classical
variable {d : ℕ} (M : Fin 4 → Fin 4 → IntMat d)

def u (j : Fin 4) (a : Fin d) : R d :=
  ∑ i, ∑ b, (2 ^ shift i j * M i j b a : ℤ) • r i b

theorem pow_r (i : Fin 4) (a : Fin d) {n : ℕ} (hn : ordExp i ≤ n) :
    (2 ^ n : ℤ) • r i a = 0 := by
  rw [← Nat.cast_ofNat (R := ℤ) (n := 2), ← Nat.cast_pow, natCast_zsmul]
  obtain ⟨k, hk⟩ := pow_dvd_pow (2 : ℕ) hn
  rw [hk, mul_comm, mul_smul, r_ord, smul_zero]

theorem u_ord (j : Fin 4) (a : Fin d) : (2 ^ ordExp j : ℕ) • u M j a = 0 := by
  rw [← natCast_zsmul, Nat.cast_pow, Nat.cast_ofNat]
  unfold u
  rw [Finset.smul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [smul_smul, ← mul_assoc, ← pow_add, mul_comm, mul_smul, pow_r, smul_zero]
  unfold ordExp shift
  omega

def U : R d →+ R d := extend (u M) (u_ord M)

theorem U_r (j : Fin 4) (a : Fin d) :
    U M (r j a) = ∑ i, ∑ b, (2 ^ shift i j * M i j b a : ℤ) • r i b :=
  extend_r _ _ j a

theorem U_four (x : R d) : U M (U M (U M (U M x))) = 0 := by
  induction x using induct with
  | z => simp
  | s u v hu hv => simp [hu, hv]
  | u j a =>
    rw [U_r]
    simp only [map_sum, map_zsmul, U_r]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun b _ => ?_
    simp only [Finset.smul_sum]
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun c _ => ?_
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun e _ => ?_
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun f _ => ?_
    simp only [smul_smul]
    have eq (a b c d : ℤ) (i j k l : ℕ) :
        2 ^ i * a * (2 ^ j * b * (2 ^ k * c * (2 ^ l * d))) =
          a*b*c*d * (2 ^ (i+j+k+l)) := by simp only [pow_add]; ring
    rw [eq, mul_smul, pow_r, smul_zero]
    unfold ordExp shift
    omega

def T : A d →+ A d := AddMonoidHom.mk' (fun x =>
  (U M x.1 - x.2, x.1 + U M x.2 - x.2)) (by
    intro x y
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add] <;> abel)

theorem layer (h : ∀ i, M i i = 0) : LayerEq (T M) M g Four.Layers.h where
  diag := h
  g_ord i a := Prod.ext (r_ord i a) (show (2 ^ ordExp i : ℕ) • (0 : R d) = 0 from smul_zero _)
  h_ord i a := Prod.ext (show (2 ^ ordExp i : ℕ) • (0 : R d) = 0 from smul_zero _) (r_ord i a)
  Tg j a := by
    apply Prod.ext <;>
      simp [T, g, Four.Layers.h, U_r, Prod.fst_sum, Prod.snd_sum]
  Th j a := by
    apply Prod.ext <;>
      simp [T, g, Four.Layers.h, U_r, Prod.fst_sum, Prod.snd_sum, sub_eq_add_neg, add_comm]

private theorem three (y : R d) (hy : (3 : ℤ) • y = 0) : y = 0 := by
  have h : (1024 : ℤ) • y = 0 := by exact_mod_cast kill y
  calc
    y = (1024 : ℤ) • y - (341 : ℤ) • ((3 : ℤ) • y) := by module
    _ = 0 := by rw [h, hy, smul_zero, sub_zero]

def V : A d →+ A d := (U M).prodMap (U M)

theorem V_nil (x : A d) : V M (V M (V M (V M x))) = 0 := Prod.ext (U_four _ _) (U_four _ _)

theorem V_T (x : A d) : V M (T M x) = T M (V M x) := by simp [V, T]

theorem V_kern (x : A d) (hx : T M x = 0 ∨ T M x = x) (hV : V M x = 0) :
    x = 0 := by
  obtain ⟨x,y⟩ := x
  have h1 : U M x = 0 := congrArg Prod.fst hV
  have h2 : U M y = 0 := congrArg Prod.snd hV
  rcases hx with hx|hx
  · have a := congrArg Prod.fst hx
    have b := congrArg Prod.snd hx
    simp [T, h1, h2] at a b
    subst y
    simp at b
    simp [b]
  · have a := congrArg Prod.fst hx
    have b := congrArg Prod.snd hx
    simp [T, h1, h2] at a b
    have hy : y = 0 := by
      apply three
      rw [← a] at b
      calc
        (3 : ℤ) • y = y - (-y - y) := by module
        _ = 0 := by rw [b, sub_self]
    simp [← a, hy]

theorem ker_or_fixed (x : A d) (hx : T M x = 0 ∨ T M x = x) : x = 0 := by
  have stable (y : A d) (hy : T M y = 0 ∨ T M y = y) :
      T M (V M y) = 0 ∨ T M (V M y) = V M y := by
    rw [← V_T]
    rcases hy with h|h <;> simp [h]
  have h1 := stable x hx
  have h2 := stable _ h1
  have h3 := stable _ h2
  exact V_kern M x hx (V_kern M _ h1 (V_kern M _ h2 (V_kern M _ h3 (V_nil M x))))

end Four.Layers
