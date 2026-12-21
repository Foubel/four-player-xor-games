import Four.Base
import Mathlib.Analysis.Normed.Group.AddCircle

/-! Four-bit rounding on ℝ/ℤ, with a fixed choice at ties. -/
noncomputable section
namespace Four.Fingerprint

private def representative (x : Ang) : ℝ :=
  (show ∃ r : ℝ, (r : Ang) = x from QuotientAddGroup.mk_surjective x).choose

private lemma representative_spec (x : Ang) : (representative x : Ang) = x :=
  (show ∃ r : ℝ, (r : Ang) = x from QuotientAddGroup.mk_surjective x).choose_spec

/-- Send the nearest sixteenth modulo one, using the integer rounding rule. -/
def encode (x : Ang) : ZMod 16 := (round (16 * representative x) : ℤ)

def decode (m : ZMod 16) : Ang := ZMod.toAddCircle m

/-- Any real representative gives the same transmitted bit pattern,
including at a tie for the nearest grid point. -/
theorem encode_coe (r : ℝ) : encode (r : Ang) = (round (16 * r) : ℤ) := by
  have he : ((representative (r : Ang) - r : ℝ) : Ang) = 0 := by
    rw [AddCircle.coe_sub, representative_spec, sub_self]
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff _).mp he
  rw [zsmul_eq_mul, mul_one] at hk
  have hr : 16 * representative (r : Ang) = 16 * r + ((16 * k : ℤ) : ℝ) := by
    push_cast
    linarith
  rw [encode, hr, round_add_intCast]
  push_cast
  rw [show (16 : ZMod 16) = 0 by decide, zero_mul, add_zero]

theorem rounding (x : Ang) : ‖x - decode (encode x)‖ ≤ 1 / 32 := by
  let r := representative x
  have he : x - decode (encode x) =
      ((r - (round (16 * r) : ℝ) / 16 : ℝ) : Ang) := by
    rw [AddCircle.coe_sub, decode, encode, ZMod.toAddCircle_intCast]
    dsimp only [r]
    rw [representative_spec]
    norm_num
  have hr : |r - (round (16 * r) : ℝ) / 16| ≤ 1 / 32 := by
    have h := abs_le.mp (abs_sub_round (16 * r))
    rw [abs_le]
    constructor <;> linarith
  rw [he, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (hr.trans (by norm_num))]
  exact hr

/-- The fourth reader keeps the exact local angle. -/
def estimate (m : Fin 3 → ZMod 16) (t : Ang) : Ang := (∑ i, decode (m i)) + t

def accepts (m : Fin 3 → ZMod 16) (t : Ang) : Prop := ‖estimate m t‖ ≤ 3 / 32

/-- Only the first three terms incur a rounding error. -/
theorem estimate_error (x : Fin 4 → Ang) :
    ‖(∑ i, x i) - estimate (fun i => encode (x i.castSucc)) (x (Fin.last 3))‖ ≤ 3 / 32 := by
  rw [Fin.sum_univ_castSucc, estimate, add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin 3, (1 : ℝ) / 32 := Finset.sum_le_sum fun i _ => rounding _
    _ = _ := by norm_num

end Four.Fingerprint
