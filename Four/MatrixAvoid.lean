import Four.MatrixAvoidCount

/-! A union bound over all matrices with small scalar eigenspaces.
The argument is valid over any finite field, with no parity condition. -/

noncomputable section
namespace Four
namespace MatrixAvoid
open scoped Classical

private theorem counting_exponent (d : ℕ) (hd : 0 < d) :
    let r := d / 16
    let N := d * r + (r * d + d * d / 2)
    d * d + (N + (N + N)) < d * d + (d * d + d * d) := by
  dsimp only
  have h : 16 * (d * (d / 16)) ≤ d * d := by
    calc
      _ = d * (d / 16 * 16) := by ring
      _ ≤ _ := Nat.mul_le_mul_left d (Nat.div_mul_le_self d 16)
  have hpos := Nat.mul_pos hd hd
  rw [Nat.mul_comm (d / 16) d]
  omega

private theorem triple_card_lt (K : Type) [Field K] [Fintype K] (d : ℕ) (hd : 0 < d) :
    let s := Finset.univ.filter (admissible (K := K) (d := d))
    let T := fun Y : Mat K d => bad Y (d / 16) ×ˢ (bad Y (d / 16) ×ˢ bad Y (d / 16))
    (s.biUnion T).card < Fintype.card (Mat K d × Mat K d × Mat K d) := by
  intro s T
  let r := d / 16
  let N := d * r + (r * d + d * d / 2)
  let q := Fintype.card K
  have hs : s.card ≤ q ^ (d * d) :=
    (Finset.card_le_univ s).trans_eq (card_matrix K d d)
  have ht (Y : Mat K d) (hy : Y ∈ s) :
      (T Y).card ≤ q^N * (q^N * q^N) := by
    have hh := bad_card_le Y (Finset.mem_filter.mp hy).2 r
    unfold T
    rw [Finset.card_product, Finset.card_product]
    exact Nat.mul_le_mul hh (Nat.mul_le_mul hh hh)
  have h := Finset.card_biUnion_le_card_mul s T _ ht
  refine lt_of_le_of_lt (h.trans (Nat.mul_le_mul_right _ hs)) ?_
  rw [Fintype.card_prod, Fintype.card_prod, card_matrix]
  change q ^ (d*d) * (q^N * (q^N * q^N)) < q ^ (d*d) * (q ^ (d*d) * q ^ (d*d))
  simp only [← pow_add]
  exact Nat.pow_lt_pow_right Fintype.one_lt_card (counting_exponent d hd)

/-- A single triple witnesses the strict rank bound for every admissible Y. -/
theorem exists_avoiding_field (K : Type) [Field K] [Fintype K] (d : ℕ) (hd : 0 < d) :
    ∃ A B C : Mat K d, ∀ Y : Mat K d, admissible Y →
      d < 16 * max (Y * A - A * Y).rank
        (max (Y * B - B * Y).rank (Y * C - C * Y).rank) := by
  classical
  let s := Finset.univ.filter (admissible (K := K) (d := d))
  let T := fun Y : Mat K d => bad Y (d / 16) ×ˢ (bad Y (d / 16) ×ˢ bad Y (d / 16))
  have hn : s.biUnion T ≠ Finset.univ :=
    (Finset.card_lt_iff_ne_univ _).mp (triple_card_lt K d hd)
  obtain ⟨⟨A,B,C⟩, h⟩ : ∃ p, p ∉ s.biUnion T := by
    by_contra! h
    exact hn (Finset.eq_univ_iff_forall.mpr h)
  refine ⟨A, B, C, ?_⟩
  intro Y hy
  by_contra! hsmall
  have ha : (Y * A - A * Y).rank ≤ d / 16 := by omega
  have hb : (Y * B - B * Y).rank ≤ d / 16 := by omega
  have hc : (Y * C - C * Y).rank ≤ d / 16 := by omega
  apply h
  refine Finset.mem_biUnion.mpr ⟨Y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, ?_⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
    Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩⟩

end MatrixAvoid

/-- Binary specialization, in particular for even dimensions. -/
theorem exists_avoiding (d : ℕ) (hd : 0 < d) (he : Even d) :
    ∃ A B C : Matrix (Fin d) (Fin d) (ZMod 2),
      ∀ Y : Matrix (Fin d) (Fin d) (ZMod 2),
      (∀ a : ZMod 2, d ≤ 2 * (Y - a • (1 : Matrix (Fin d) (Fin d) (ZMod 2))).rank) →
      d < 16 * max (Y * A - A * Y).rank
        (max (Y * B - B * Y).rank (Y * C - C * Y).rank) := by
  obtain ⟨k, rfl⟩ := he
  exact MatrixAvoid.exists_avoiding_field (ZMod 2) _ hd

end Four
