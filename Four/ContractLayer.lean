import Four.LayerDef

/-! Expansion of the contracted defect. We pair each generator with its ζ-coordinate
so that the scalar part of the endomorphism cancels before taking any quotient. -/

noncomputable section
namespace Four
namespace Contraction

variable {A : Type} [AddCommGroup A] {d : ℕ}
    {T : A →+ A} {M : Fin 4 → Fin 4 → IntMat d} {g h : Fin 4 → Fin d → A}

def point (g h : Fin 4 → Fin d → A) (i : Fin 4) (a : Fin d) : A × A := (g i a, h i a)

def paired (B : Bi A) : Bi (A × A) :=
  AddMonoidHom.mk' (fun p => AddMonoidHom.mk'
    (fun q => contract B p.1 p.2 q.1 q.2) (by
      intro q r
      simp only [contract, Prod.fst_add, Prod.snd_add, map_add]
      abel)) (by
    intro p r
    ext q
    simp only [contract, AddMonoidHom.mk'_apply, Prod.fst_add, Prod.snd_add, map_add,
      AddMonoidHom.add_apply]
    abel)

theorem point_ord (H : LayerEq T M g h) (i : Fin 4) (a : Fin d) :
    (2 ^ ordExp i : ℕ) • point g h i a = 0 := by
  apply Prod.ext
  · exact H.g_ord i a
  · exact H.h_ord i a

private def spin (p : A × A) : A × A := (p.2, -p.1 - p.2)

private theorem paired_spin (B : Bi A) (p q : A × A) :
    paired B p (spin q) = paired B (spin p) q := by
  simp only [paired, AddMonoidHom.mk'_apply, contract, spin, map_sub, map_neg,
    AddMonoidHom.sub_apply, AddMonoidHom.neg_apply]
  abel

private theorem point_apply (H : LayerEq T M g h) (j : Fin 4) (b : Fin d) :
    (T (g j b), T (h j b)) = spin (point g h j b) +
      ∑ k : Fin 4, ∑ c : Fin d, (2 ^ shift k j * M k j c b : ℤ) • point g h k c := by
  apply Prod.ext
  · simp only [H.Tg, Prod.fst_add, Prod.fst_sum, Prod.smul_fst, spin, point]
  · simp only [H.Th, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, spin, point]

theorem expand (H : LayerEq T M g h) (B : Bi A) (i j : Fin 4) (a b : Fin d) :
    contract (defect B T) (g i a) (h i a) (g j b) (h j b) =
      (∑ k : Fin 4, ∑ c : Fin d, (2 ^ shift k j * M k j c b : ℤ) •
        paired B (point g h i a) (point g h k c)) -
      (∑ k : Fin 4, ∑ c : Fin d, (2 ^ shift k i * M k i c a : ℤ) •
        paired B (point g h k c) (point g h j b)) := by
  have ht : contract (defect B T) (g i a) (h i a) (g j b) (h j b) =
      paired B (point g h i a) (T (g j b), T (h j b)) -
      paired B (T (g i a), T (h i a)) (point g h j b) := by
    simp only [paired, contract, defect, AddMonoidHom.mk'_apply, point,
      AddMonoidHom.sub_apply, AddMonoidHom.comp_apply]
    abel
  rw [ht, point_apply H j b, point_apply H i a]
  rw [← AddMonoidHom.flip_apply (paired B) _ (point g h j b)]
  simp only [map_add, map_sum, map_zsmul]
  simp only [AddMonoidHom.flip_apply, paired_spin, add_sub_add_left_eq_sub]

private theorem vanish {m r : ℕ} {t : Ang} (h : m ≤ r) (ht : (2 ^ m : ℕ) • t = 0) :
    (2 ^ r : ℕ) • t = 0 :=
  addOrderOf_dvd_iff_nsmul_eq_zero.mp <|
    dvd_trans (addOrderOf_dvd_iff_nsmul_eq_zero.mpr ht) (Nat.pow_dvd_pow 2 h)

private theorem isolate (i j k : Fin 4) (z : ℤ) (t : Ang)
    (hi : (2 ^ ordExp i : ℕ) • t = 0) (hk : (2 ^ ordExp k : ℕ) • t = 0) :
    (2 ^ (i.val + j.val) : ℕ) • ((2 ^ shift k j * z : ℤ) • t) =
      if k = i then z • ((2 ^ (ordExp i - 1) : ℕ) • t) else 0 := by
  have hc : (2 ^ shift k j : ℤ) • t = (2 ^ shift k j : ℕ) • t := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using natCast_zsmul t (2 ^ shift k j)
  rw [mul_comm _ z, mul_smul, smul_comm _ z, hc, smul_smul, ← pow_add]
  by_cases h : k = i
  · subst k
    have he : i.val + j.val + shift i j = ordExp i - 1 := by
      unfold shift ordExp
      omega
    rw [ite_eq_left rfl, he]
  · rw [ite_eq_right h]
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with hlt | hgt
    · have he : ordExp k ≤ i.val + j.val + shift k j := by
        unfold ordExp shift
        omega
      rw [vanish he hk, smul_zero]
    · have he : ordExp i ≤ i.val + j.val + shift k j := by
        unfold ordExp shift
        omega
      rw [vanish he hi, smul_zero]

theorem collect (i j : Fin 4) (m : Fin 4 → Fin d → ℤ) (v : Fin 4 → Fin d → Ang)
    (hi : ∀ k c, (2 ^ ordExp i : ℕ) • v k c = 0)
    (hk : ∀ k c, (2 ^ ordExp k : ℕ) • v k c = 0) :
    (2 ^ (i.val + j.val) : ℕ) •
      (∑ k : Fin 4, ∑ c : Fin d, (2 ^ shift k j * m k c : ℤ) • v k c) =
      ∑ c : Fin d, m i c • ((2 ^ (ordExp i - 1) : ℕ) • v i c) := by
  simp only [Finset.smul_sum]
  rw [Finset.sum_eq_single i]
  · exact Finset.sum_congr rfl fun c _ => by rw [isolate i j i _ _ (hi i c) (hk i c), ite_eq_left rfl]
  · intro k _ hne
    exact Finset.sum_eq_zero fun c _ => by rw [isolate i j k _ _ (hi k c) (hk k c), ite_eq_right hne]
  · simp

end Contraction
end Four
