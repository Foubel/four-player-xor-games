import Four.ThreeContractionsDef

/-! A split of a clause as UV, with U Hermitian and both factors
contractive, gives a direct estimate on Uψ minus the signed partner Vψ. -/
noncomputable section
namespace Four.Three.Contractions

variable {E X Y Z : Type} {a : E → X} {b : E → Y} {c : E → Z} {s : E → ℂ}
  {U V : Op X Y Z}

theorem split_error (M : Model X Y Z) (i : E) (hs : Sign (s i))
    (hU : U ∈ short X Y Z) (hV : V ∈ short X Y Z)
    (hu : Symmetric U) (hv : U * V = clause a b c i) :
    ‖U M M.ψ - (scalar (s i) * V : Op X Y Z) M M.ψ‖ ^ 2 ≤ 4 * (1 - M.win a b c s i) := by
  have hn {T : Op X Y Z} (hT : T ∈ short X Y Z) : ‖T M M.ψ‖ ^ 2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) ((hT M M.ψ).trans_eq M.norm_ψ)
  have h₁ := hn hU
  have h₂ := hn ((short X Y Z).mul_mem (short_scalar hs) hV)
  have he : inner ℂ (U M M.ψ) ((scalar (s i) * V : Op X Y Z) M M.ψ) =
      s i * inner ℂ M.ψ (clause a b c i M M.ψ) := by
    rw [← hv, Pi.mul_apply, Module.End.mul_apply, scalar_apply, inner_smul_right, hu]
    rfl
  rw [norm_sub_sq (𝕜 := ℂ), he, Model.win]
  change ‖U M M.ψ‖ ^ 2 - 2 * (s i * inner ℂ M.ψ (clause a b c i M M.ψ)).re +
    ‖(scalar (s i) * V : Op X Y Z) M M.ψ‖ ^ 2 ≤ _
  linarith only [h₁, h₂]

theorem near_split (i : E) (hs : Sign (s i))
    (hU : U ∈ short X Y Z) (hV : V ∈ short X Y Z)
    (hu : Symmetric U) (hv : U * V = clause a b c i) :
    Near a b c s U (scalar (s i) * V) := by
  refine ⟨1, one_pos, fun M ε hε hg => ?_⟩
  rw [one_mul]
  exact (sq_le_sq₀ (norm_nonneg _) hε.le).mp
    ((split_error M i hs hU hV hu hv).trans (hg i))

theorem near_one (a : E → X) (b : E → Y) (c : E → Z) (i : E) (hs : Sign (s i)) :
    Near a b c s 1 (scalar (s i) * clause a b c i) :=
  near_split i hs (short X Y Z).one_mem (short_clause a b c i)
    (fun _ _ _ => rfl) (one_mul _)

theorem near_clause (a : E → X) (b : E → Y) (c : E → Z) (i : E) (hs : Sign (s i)) :
    Near a b c s (clause a b c i) (scalar (s i)) := by
  have h := stable a b c s
  have hh := h.left (short_scalar hs) (near_one a b c i hs)
  rw [mul_one, ← mul_assoc, scalar_sq hs, one_mul] at hh
  exact h.symm hh

/-- An active letter agrees on the state with its signed partner. Its
square then agrees with the identity on the same state. -/
theorem partners {Q : Type} (q : E → Q) (U : Q → Op X Y Z) (V : E → Op X Y Z)
    (hs : ∀ i, Sign (s i)) (hU : ∀ x, U x ∈ short X Y Z) (hV : ∀ i, V i ∈ short X Y Z)
    (hSym : ∀ x, Symmetric (U x)) (hcomm : ∀ x i, Commute (U x) (V i))
    (he : ∀ i, U (q i) * V i = clause a b c i) :
    Partners (short X Y Z) (Near a b c s) q U (fun i => scalar (s i) * V i) := by
  have ha (i : E) := near_split i (hs i) (hU _) (hV _) (hSym _) (he i)
  refine ⟨hU, fun i => (short X Y Z).mul_mem (short_scalar (hs i)) (hV i),
    fun x i => (scalar_comm _ _).symm.mul_right (hcomm x i), ha, ?_⟩
  intro i
  have h := stable a b c s
  refine h.trans (h.left (hU _) (ha i)) ?_
  rw [(scalar_comm _ _).symm.left_comm, he]
  exact h.symm (near_one a b c i (hs i))

theorem Approx.comp (h : Approx a b c s) {E' : Type} (f : E' → E) :
    Approx (a ∘ f) (b ∘ f) (c ∘ f) (s ∘ f) := by
  intro ε hε
  obtain ⟨M, hg⟩ := h _ hε
  exact ⟨M, fun i => hg (f i)⟩

/-- A scalar indistinguishable from the identity on approximately
perfect unit states is exactly one. -/
theorem Approx.scalar_eq (h : Approx a b c s) {z : ℂ} (hz : Near a b c s (scalar z) 1) :
    z = 1 := by
  obtain ⟨K, hK, hb⟩ := hz
  have he : ‖z - 1‖ ≤ 0 := by
    refine le_of_forall_pos_le_add ?_
    intro ε hε
    have hδ := div_pos hε hK
    obtain ⟨M, hg⟩ := h _ hδ
    have hh := hb M _ hδ hg
    rw [scalar_apply, mul_div_cancel₀ _ hK.ne'] at hh
    calc
      _ = ‖(z - 1) • M.ψ‖ := by rw [norm_smul, M.norm_ψ, mul_one]
      _ ≤ _ := by rw [sub_smul, one_smul, zero_add]; exact hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))

variable [Fintype E] {p : E → ℝ}

theorem SupOne.approx (h : SupOne a b c s p) (hp : ∀ i, 0 < p i)
    (hmass : ∑ i, p i = 1) (hs : ∀ i, Sign (s i)) : Approx a b c s := by
  intro ε hε
  have hn : (Finset.univ : Finset E).Nonempty := by
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.sum_empty] at hmass
    exact zero_ne_one hmass
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image Finset.univ p hn
  have hδ : 0 < p i₀ * ε^2 / 4 :=
    div_pos (mul_pos (hp i₀) (sq_pos_of_pos hε)) (by norm_num)
  obtain ⟨M, hM⟩ := h _ hδ
  refine ⟨M, fun i => ?_⟩
  have hpos (j : E) : 0 ≤ 4 * (1 - M.win a b c s j) :=
    (sq_nonneg _).trans (split_error M j (hs j) (short X Y Z).one_mem
      (short_clause a b c j) (fun _ _ _ => rfl) (one_mul _))
  have hsum : ∑ j, p j * (4 * (1 - M.win a b c s j)) =
      4 * (1 - ∑ j, p j * M.win a b c s j) := by
    conv_rhs => rhs; lhs; rw [← hmass]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Fintype.sum_congr
    intro j
    ring
  have hsingle : p i * (4 * (1 - M.win a b c s i)) ≤ ∑ j, p j * (4 * (1 - M.win a b c s j)) :=
    Finset.single_le_sum (fun j _ => mul_nonneg (hp j).le (hpos j)) (Finset.mem_univ i)
  rw [hsum] at hsingle
  have hmul := mul_le_mul_of_nonneg_right (hmin i (Finset.mem_univ i)) (sq_nonneg ε)
  apply le_of_mul_le_mul_left _ (hp i)
  exact hsingle.trans ((show 4 * (1 - ∑ j, p j * M.win a b c s j) ≤ p i₀ * ε^2 by
    linarith only [hM]).trans hmul)

end Four.Three.Contractions
