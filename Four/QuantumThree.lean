import Four.QuantumThreeSup
import Four.QuantumThreeWords

/-! Every relation between normalized question words forces the same
relation between clause signs, even when the strategies only approach
success one. The error multiplier is chosen before the state space. -/

noncomputable section
namespace Four.Three
open scoped Classical

variable {E X Y Z : Type} {a : E → X} {b : E → Y} {c : E → Z} {s : E → ℂ}

/-- Restriction to a component, or any reindexing of the clauses. -/
theorem Approx.comp (h : Approx a b c s) {E' : Type} (f : E' → E) :
    Approx (a ∘ f) (b ∘ f) (c ∘ f) (s ∘ f) := by
  intro ε hε
  obtain ⟨H, q, i, D, hD⟩ := h ε hε
  exact ⟨H, q, i, D, fun e => hD (f e)⟩

section
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem residual_mul (U V : H ≃ₗᵢ[ℂ] H) (u v : ℂˣ) (ψ : H)
    (hv : ‖(v : ℂ)‖ = 1) :
    ‖(U * V) ψ - ((u * v : ℂˣ) : ℂ) • ψ‖ ≤
      ‖U ψ - (u : ℂ) • ψ‖ + ‖V ψ - (v : ℂ) • ψ‖ := by
  change ‖U (V ψ) - ((u : ℂ) * (v : ℂ)) • ψ‖ ≤ _
  calc
    _ = ‖U (V ψ - (v : ℂ) • ψ) + (v : ℂ) • (U ψ - (u : ℂ) • ψ)‖ := by
      rw [U.map_sub, LinearIsometryEquiv.map_smul, smul_sub, sub_add_sub_cancel,
          ← mul_smul, mul_comm]
    _ ≤ _ := (norm_add_le _ _).trans (by rw [U.norm_map, norm_smul, hv, one_mul, add_comm])

private theorem residual_inv (U : H ≃ₗᵢ[ℂ] H) (u : ℂˣ) (ψ : H)
    (hu : ‖(u : ℂ)‖ = 1) :
    ‖U⁻¹ ψ - (↑u⁻¹ : ℂ) • ψ‖ = ‖U ψ - (u : ℂ) • ψ‖ := by
  have hU : U (U⁻¹ ψ) = ψ := U.apply_symm_apply ψ
  rw [← U.norm_map (U⁻¹ ψ - _), U.map_sub, LinearIsometryEquiv.map_smul, hU]
  calc
    _ = ‖(↑u⁻¹ : ℂ) • ((u : ℂ) • ψ - U ψ)‖ := by
      rw [smul_sub, ← mul_smul, Units.inv_mul, one_smul]
    _ = _ := by rw [norm_smul, Units.val_inv_eq_inv_val, norm_inv, hu, inv_one,
                     one_mul, norm_sub_rev]
end

/-- The factor K depends on the fixed word, uniformly over all spaces and
strategies. Concatenation adds the factors and inversion preserves them. -/
theorem word_bound (a : E → X) (b : E → Y) (c : E → Z) (s : E → ℂ)
    (hs : ∀ e, Sign (s e)) (w : FreeGroup E) :
    let σ := FreeGroup.lift fun e => signUnit (s e) (hs e)
    ‖(σ w : ℂ)‖ = 1 ∧ ∃ K : ℝ, 0 < K ∧
      ∀ (ε : ℝ), 0 < ε → ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        (D : Strategy X Y Z H), (∀ e, D.residual a b c s e ≤ ε) →
        ‖(FreeGroup.lift (D.clause a b c) w) D.ψ - (σ w : ℂ) • D.ψ‖ ≤ K * ε := by

  induction w using FreeGroup.induction_on with
  | one =>
    refine ⟨by simp, 1, one_pos, ?_⟩
    intro ε hε H q i D hD
    simp only [map_one, Units.val_one, one_smul, one_mul]
    change ‖D.ψ - D.ψ‖ ≤ ε
    simpa using hε.le
  | of e =>
    refine ⟨?_, 1, one_pos, ?_⟩
    · simp only [FreeGroup.lift_apply_of, signUnit_val]
      rcases hs e with he | he <;> simp [he]
    · intro ε _ H q i D hD
      simp only [FreeGroup.lift_apply_of, signUnit_val, one_mul]
      exact hD e
  | inv_of e ih =>
    obtain ⟨hn, K, hK, h⟩ := ih
    refine ⟨?_, K, hK, ?_⟩
    · rw [map_inv, Units.val_inv_eq_inv_val, norm_inv, hn, inv_one]
    · intro ε hε H q i D hD
      rw [map_inv, map_inv, residual_inv _ _ _ hn]
      exact h ε hε D hD
  | mul x y ih ik =>
    obtain ⟨hx, K, hK, h⟩ := ih
    obtain ⟨hy, L, hL, k⟩ := ik
    refine ⟨?_, K + L, add_pos hK hL, ?_⟩
    · rw [map_mul, Units.val_mul, norm_mul, hx, hy, one_mul]
    · intro ε hε H q i D hD
      rw [map_mul, map_mul, add_mul]
      exact (residual_mul _ _ _ _ _ hy).trans (add_le_add (h ε hε D hD) (k ε hε D hD))

/-- The joint kernel of the three normalized projections is contained in
the kernel of the normalized signs. No perfect strategy is assumed. -/
theorem Approx.word (h : Approx a b c s) (hs : ∀ e, Sign (s e)) (e₀ : E)
    (w : FreeGroup E) (hx : delta a e₀ w = 1) (hy : delta b e₀ w = 1)
    (hz : delta c e₀ w = 1) :
    (FreeGroup.lift fun e => signUnit (s e) (hs e) * (signUnit (s e₀) (hs e₀))⁻¹) w = 1 := by
  let σ := FreeGroup.lift fun e => signUnit (s e) (hs e)
  rw [← normalized_lift]
  let z : ℂ := ↑(σ (delta id e₀ w))
  obtain ⟨_, K, hK, hb⟩ := word_bound a b c s hs (delta id e₀ w)
  have he : ‖1 - z‖ ≤ 0 := by
    refine le_of_forall_pos_le_add ?_
    intro ε hε
    have hδ := div_pos hε hK
    obtain ⟨H, q, i, D, hD⟩ := h _ hδ
    have hh := hb _ hδ D hD
    rw [D.relation e₀ w hx hy hz, mul_div_cancel₀ _ hK.ne'] at hh
    calc
      _ = ‖(1 - z) • D.ψ‖ := by rw [norm_smul, D.norm_ψ, mul_one]
      _ ≤ _ := by rw [sub_smul, one_smul, zero_add]; exact hh
  exact Units.ext (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))).symm

end Four.Three
