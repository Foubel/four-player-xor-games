import Four.CertificateControl
import Four.CertificateDual

/-! The symmetric columns span every correction allowed by the two cyclic orders.
This step quantifies over arbitrary entries, beyond the finite arithmetic check. -/

namespace Four.Certificate
open Matrix

private theorem factor (a : I) (z : R) (h : (ord a : R) * z = 0) :
    ∃ x : R, z = x * (weight a : R) := by
  have hd : 1024 ∣ ord a * z.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, h]
  have hd' : ord a * weight a ∣ ord a * z.val := by rw [(ord_weight a).2]; exact hd
  obtain ⟨x, hx⟩ := Nat.dvd_of_mul_dvd_mul_left (ord_weight a).1 hd'
  refine ⟨x, ?_⟩
  rw [mul_comm, ← Nat.cast_mul, ← hx, ZMod.natCast_zmod_val]

theorem Compatible.factor_scale {C : Mat} (h : Compatible C) (a b : I) :
    ∃ x : R, C a b = x * (scale a b : R) := by
  unfold scale
  rcases max_choice (weight a) (weight b) with ha | hb
  · rw [ha]
    exact factor a _ (h a b).1
  · rw [hb]
    exact factor b _ (h a b).2

def correction (x : I → I → R) : Mat :=
  ∑ a, ∑ b, if a ≤ b then x a b • symmColumn a b else 0

/-- Symmetry lets us keep just the upper triangular coefficients, one per pair. -/
theorem symmetric_span {D : Mat} (hd : Compatible D) (hs : ∀ a b, D a b = D b a) :
    ∃ x, D = correction x := by
  choose x hx using hd.factor_scale
  let f (a b : I) : Mat := if a ≤ b then single a b (D a b) else 0
  let g (a b : I) : Mat := if a < b then single b a (D b a) else 0
  have pair (a b : I) : (if a ≤ b then x a b • symmColumn a b else 0) = f a b + g a b := by
    rcases lt_trichotomy a b with hl | rfl | hg
    · simp only [f, g, ite_eq_left hl.le, ite_eq_left hl, symmColumn,
        ite_eq_right hl.ne, ← hx, smul_add, smul_single, smul_eq_mul, mul_one]
      rw [hs a b]
    · simp [f, g, symmColumn, ← hx, smul_single]
    · simp [f, g, hg.not_ge, hg.not_gt]
  have rejoin (a b : I) : f a b + g b a = single a b (D a b) := by
    rcases le_or_gt a b with hl | hg
    · simp [f, g, hl, hl.not_gt]
    · simp [f, g, hg, hg.not_ge]
  refine ⟨x, ?_⟩
  unfold correction
  simp_rw [pair, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := g), ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, rejoin]
  exact matrix_eq_sum_single D

theorem form_span (C : Mat) (hc : Compatible C) (hskew : C - Cᵀ = Ω) :
    ∃ x, C = C₀ + correction x := by
  have hd : Compatible (C - C₀) := by
    intro a b
    simp only [sub_apply, mul_sub, (hc a b).1, (hc a b).2, (C₀_compatible a b).1,
      (C₀_compatible a b).2, sub_self, and_self]
  have hs (a b : I) : (C - C₀) a b = (C - C₀) b a := by
    have e := Matrix.ext_iff.mpr (hskew.trans C₀_skew.symm) a b
    simp only [sub_apply, transpose_apply] at e ⊢
    calc
      _ = C a b - C b a + (C b a - C₀ a b) := by ring
      _ = _ := by rw [e]; ring
  obtain ⟨x, hx⟩ := symmetric_span hd hs
  exact ⟨x, by rw [← hx, add_sub_cancel]⟩

end Four.Certificate
