import Four.BinaryGroup

/-! Circle characters detect nontrivial elements of arbitrary abelian groups. -/
noncomputable section
namespace Four.BinaryGroup

/-- At infinite order (encoded by 0), a point of order 2 suffices. -/
lemma angle_order (n : ℕ) (hn : n ≠ 1) :
    ∃ t : Multiplicative Ang, t ≠ 1 ∧ orderOf t ∣ n := by
  obtain ⟨m, hm, hm', hmn⟩ : ∃ m : ℕ, 0 < m ∧ m ≠ 1 ∧ m ∣ n := by
    by_cases hz : n = 0
    · exact ⟨2, by decide, by decide, hz ▸ dvd_zero _⟩
    · exact ⟨n, Nat.pos_of_ne_zero hz, hn, dvd_refl _⟩
  let t := Multiplicative.ofAdd (((1 : ℝ) / m : ℝ) : Ang)
  have ht : orderOf t = m := by
    unfold t
    rw [orderOf_ofAdd_eq_addOrderOf]
    exact AddCircle.addOrderOf_period_div hm
  exact ⟨t, fun he ↦ hm' (ht.symm.trans (orderOf_eq_one_iff.mpr he)), ht.symm ▸ hmn⟩

theorem separate {A : Type} [CommGroup A] (x : A) (hx : x ≠ 1) :
    ∃ χ : A →* Multiplicative Ang, χ x ≠ 1 := by
  obtain ⟨t, ht, hd⟩ := angle_order (orderOf x) (mt orderOf_eq_one_iff.mp hx)
  have hk : (zpowersHom A x).ker ≤ (zpowersHom _ t).ker := by
    intro k hk
    rw [MonoidHom.mem_ker, zpowersHom_apply, ← orderOf_dvd_iff_zpow_eq_one] at hk ⊢
    exact dvd_trans (Nat.cast_dvd_cast hd) hk
  obtain ⟨χ, hχ⟩ := Four.Three.extend_phase (zpowersHom A x) (zpowersHom _ t) hk
  have he := hχ (Multiplicative.ofAdd 1)
  change χ (x ^ (1 : ℤ)) = t ^ (1 : ℤ) at he
  rw [zpow_one, zpow_one] at he
  exact ⟨χ, he.symm ▸ ht⟩

theorem derived_of_characters {F : Type} [Group F] {S : Subgroup F} (x : F) (hs : x ∈ S)
    (h : ∀ χ : Character S, χ ⟨x, hs⟩ = 1) : x ∈ ⁅S, S⁆ := by
  rw [← Subgroup.map_subtype_commutator]
  refine ⟨⟨x, hs⟩, ?_, rfl⟩
  rw [← Abelianization.ker_of (↥S)]
  apply MonoidHom.mem_ker.mpr
  by_contra hn
  obtain ⟨χ, hχ⟩ := separate _ hn
  exact hχ (h (χ.comp Abelianization.of))

end Four.BinaryGroup
