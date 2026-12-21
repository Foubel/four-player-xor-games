import Four.FingerprintRound
import Four.CharAng
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! A public character of the quotient gives one distributed membership test.
All probabilities will be uniform on the finite character group. -/

noncomputable section
namespace Four.Fingerprint

variable {A : Type} [AddCommGroup A] (H : AddSubgroup (Fin 4 → A))

/-- Characters of the quotient are precisely the characters trivial on H. -/
abbrev Coin := AddChar ((Fin 4 → A) ⧸ H) ℂ

variable [Finite A]

def value (χ : Coin H) : (Fin 4 → A) →+ Ang :=
  (charAng χ).comp (QuotientAddGroup.mk' H)

/-- The annihilator as a subtype of circle-valued additive characters. -/
abbrev Annihilator := {φ : (Fin 4 → A) →+ Ang // H ≤ φ.ker}

def publicCharacter (χ : Coin H) : Annihilator H :=
  ⟨value H χ, by
    intro z hz
    have he : QuotientAddGroup.mk' H z = 0 := (QuotientAddGroup.eq_zero_iff z).mpr hz
    rw [AddMonoidHom.mem_ker, value, AddMonoidHom.comp_apply, he, map_zero]⟩

/-- Pullback along the quotient map bijects the coins with the annihilator. -/
theorem public_bijective : Function.Bijective (publicCharacter H) := by
  constructor
  · intro χ ξ h
    apply charAngEquiv.injective
    apply AddMonoidHom.ext
    intro y
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective H y
    exact DFunLike.congr_fun (congrArg Subtype.val h) z
  · rintro ⟨φ,hφ⟩
    let d := QuotientAddGroup.lift H φ hφ
    refine ⟨charAngEquiv.symm d, Subtype.ext ?_⟩
    have hd : charAng (charAngEquiv.symm d) = d := charAngEquiv.apply_symm_apply d
    change value H (charAngEquiv.symm d) = φ
    rw [value, hd]
    exact AddMonoidHom.ext fun z => QuotientAddGroup.lift_mk H hφ z

open scoped BigOperators in
theorem uniform_annihilator [Fintype (Annihilator H)] (f : Annihilator H → ℝ) :
    (𝔼 χ : Coin H, f (publicCharacter H χ)) = 𝔼 φ : Annihilator H, f φ :=
  Fintype.expect_equiv (Equiv.ofBijective _ (public_bijective H)) _ f (fun _ => rfl)

/-- Each reader needs only the public character and its own question. -/
def localAngle (χ : Coin H) (i : Fin 4) (x : A) : Ang :=
  value H χ (Pi.single i x)

lemma local_add (χ : Coin H) (i : Fin 4) (x y : A) :
    localAngle H χ i (x+y) = localAngle H χ i x + localAngle H χ i y := by
  simp only [localAngle, Pi.single_add, map_add]

lemma decompose (χ : Coin H) (z : Fin 4 → A) :
    ∑ i, localAngle H χ i (z i) = value H χ z := by
  simp only [localAngle, ← map_sum, Finset.univ_sum_single]

def send (χ : Coin H) (i : Fin 3) (x : A) : ZMod 16 :=
  encode (localAngle H χ i.castSucc x)

def test (χ : Coin H) (z : Fin 4 → A) : Prop :=
  accepts (fun i => send H χ i (z i.castSucc)) (localAngle H χ (Fin.last 3) (z (Fin.last 3)))

lemma test_error (χ : Coin H) (z : Fin 4 → A) :
    ‖value H χ z - estimate (fun i => send H χ i (z i.castSucc))
      (localAngle H χ (Fin.last 3) (z (Fin.last 3)))‖ ≤ 3 / 32 := by
  rw [← decompose]
  exact estimate_error (fun i => localAngle H χ i (z i))

theorem test_on (χ : Coin H) {z : Fin 4 → A} (hz : z ∈ H) : test H χ z := by
  have he : value H χ z = 0 := by
    have he' : QuotientAddGroup.mk' H z = 0 := (QuotientAddGroup.eq_zero_iff z).mpr hz
    rw [value, AddMonoidHom.comp_apply, he', map_zero]
  have h := test_error H χ z
  rw [he, zero_sub, norm_neg] at h
  exact h

theorem radius (χ : Coin H) (z : Fin 4 → A) (h : test H χ z) :
    ‖value H χ z‖ ≤ 3 / 16 := by
  let a := estimate (fun i => send H χ i (z i.castSucc))
    (localAngle H χ (Fin.last 3) (z (Fin.last 3)))
  calc
    _ = ‖(value H χ z - a) + a‖ := by rw [sub_add_cancel]
    _ ≤ ‖value H χ z - a‖ + ‖a‖ := norm_add_le _ _
    _ ≤ 3 / 32 + 3 / 32 := add_le_add (test_error H χ z) h
    _ = _ := by norm_num

/-- Repeatedly double a nonzero dyadic value until its order is two. -/
private theorem half_turn {C : Type} [AddCommGroup C] (f : C →+ Ang)
    (n : ℕ) (c : C) (hc : f c ≠ 0) (h : (2^n : ℕ) • f c = 0) :
    ∃ d : C, 1 / 2 ≤ ‖f d‖ := by
  induction n generalizing c with
  | zero => simp [hc] at h
  | succ n ih =>
    by_cases hz : f (c+c) = 0
    · have he : addOrderOf (f c) = 2 := addOrderOf_eq_prime
        (by rw [two_nsmul, ← map_add, hz]) hc
      have hf : IsOfFinAddOrder (f c) := addOrderOf_pos_iff.mp (by rw [he]; decide)
      have hb := AddCircle.le_add_order_smul_norm_of_isOfFinAddOrder hf hc
      rw [he, two_nsmul] at hb
      exact ⟨c,by linarith⟩
    · rw [pow_succ, mul_smul, two_nsmul, ← map_add] at h
      exact ih (c+c) hz h

/-- On every input outside H, some translation of the public character
moves its exact value by half a turn. -/
theorem separator (hk : ∀ a : A, (1024 : ℕ) • a = 0) {z : Fin 4 → A} (hz : z ∉ H) :
    ∃ δ : Coin H, 1 / 2 ≤ ‖value H δ z‖ := by
  let q := QuotientAddGroup.mk' H
  have hq : q z ≠ 0 := fun h => hz ((QuotientAddGroup.eq_zero_iff z).mp h)
  obtain ⟨χ,hχ⟩ := AddChar.exists_apply_ne_zero.mpr hq
  let f : Coin H →+ Ang := AddMonoidHom.mk' (fun c => value H c z)
    (by intro a b; simp [value])
  have he : f χ ≠ 0 := by
    intro h
    change charAng χ (q z) = 0 at h
    exact hχ (by rw [← e_charAng, h, e_zero])
  have ht : (1024 : ℕ) • z = 0 := funext fun i => hk (z i)
  exact half_turn f 10 χ he (by
    change (1024 : ℕ) • value H χ z = 0
    rw [← map_nsmul, ht, map_zero])

end Four.Fingerprint
