import Four.BinaryPOVMNear
import Four.BinaryFreePhase

/-! The four separate readings of a jointly trivial word yield the
trivial scalar sign. The estimates are uniform in the chosen model. -/
noncomputable section
namespace Four.BinaryPOVM
open Three.Contractions (eval eval_mem eval_mul scalar)

variable {E : Type} [AddCommGroup E] {W : Fin 4 → Type} [∀ i, AddCommGroup (W i)]
  {P : ∀ i, E →+ W i} {s : E → ℂ}

/-- Each product of two words that agree with the identity on the state
again agrees with the identity, provided the first product is contractive. -/
theorem near_mul_one {U V : Op W} (hU : U ∈ short W) (hu : Near P s U 1) (hv : Near P s V 1) :
    Near P s (U * V) 1 := by
  have st := stable P s
  refine st.trans (st.left hU hv) ?_
  rw [mul_one]
  exact hu

theorem cancel_all (hs : ∀ e, Sign (s e)) (l : List (E × Bool))
    (hw : ∀ i, BinaryFree.raw P i (FreeGroup.mk l) = 1) :
    Near P s (eval (fun e => letter P 0 e * letter P 1 e * (letter P 2 e * letter P 3 e)) l) 1 := by
  have hc (e f : E) : Commute (letter P 0 e * letter P 1 e) (letter P 2 f * letter P 3 f) :=
    ((letter_comm P 0 2 (by decide) e f).mul_right (letter_comm P 0 3 (by decide) e f)).mul_left
      ((letter_comm P 1 2 (by decide) e f).mul_right (letter_comm P 1 3 (by decide) e f))
  rw [eval_mul _ _ hc, eval_mul _ _ (letter_comm P 0 1 (by decide)),
      eval_mul _ _ (letter_comm P 2 3 (by decide))]
  have hm (i : Fin 4) := eval_mem (letter_mem P i) l
  have hh (i : Fin 4) := cancel hs l hw i
  exact near_mul_one ((short W).mul_mem (hm 0) (hm 1))
    (near_mul_one (hm 0) (hh 0) (hh 1)) (near_mul_one (hm 2) (hh 2) (hh 3))

theorem Approx.scalar_eq (h : Approx P s) {z : ℂ}
    (hz : Near P s (frontMap W (scalar z)) 1) : z = 1 := by
  obtain ⟨K, hK, hb⟩ := hz
  have he : ‖z - 1‖ ≤ 0 := by
    refine le_of_forall_pos_le_add ?_
    intro ε hε
    have hδ := div_pos hε hK
    obtain ⟨M, hg⟩ := h _ hδ
    have hh := hb M _ hδ hg
    change ‖z • M.ψ - M.ψ‖ ≤ K * (ε / K) at hh
    rw [mul_div_cancel₀ _ hK.ne'] at hh
    calc
      _ = ‖(z - 1) • M.ψ‖ := by rw [norm_smul, M.norm_ψ, mul_one]
      _ ≤ _ := by rw [sub_smul, one_smul, zero_add]; exact hh
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))

theorem Approx.word (h : Approx P s) (hs : ∀ e, Sign (s e)) (w : FreeGroup E)
    (hw : ∀ i, BinaryFree.raw P i w = 1) :
    (FreeGroup.lift fun e => Three.signUnit (s e) (hs e)) w = 1 := by
  obtain ⟨l⟩ := w
  have st := Three.Contractions.stable (P 0) (P 1) (pair P 2 3) s
  have hr := st.scalar_word (Three.Contractions.clause (P 0) (P 1) (pair P 2 3))
    (fun e => scalar (s e)) (Three.Contractions.short_clause _ _ _)
    (fun e => Three.Contractions.short_scalar (hs e)) (fun e => Three.Contractions.scalar_comm (s e))
    (fun e => Three.Contractions.near_clause (P 0) (P 1) (pair P 2 3) e (hs e)) l
  rw [Three.Contractions.eval_sign hs l] at hr
  have hf := front_near (P := P) hr
  rw [map_eval] at hf
  have st₄ := stable P s
  exact Units.ext (h.scalar_eq (st₄.trans (st₄.symm hf) (cancel_all hs l hw)))

theorem Approx.phase (h : Approx P s) (hs : ∀ e, Sign (s e))
    (heq : BinaryFree.O P = BinaryFree.K P) :
    ∃ u : ∀ i, W i → Ang, ∀ e, Four.e (∑ i, u i (P i e)) = s e := by
  choose t ht using fun x => Three.sign_phase (s x) (hs x)
  have hm : Three.expUnit.comp (FreeGroup.lift t) =
      FreeGroup.lift (fun x => Three.signUnit (s x) (hs x)) := by
    apply FreeGroup.ext_hom
    intro x
    simp [ht]
  have hr (w : FreeGroup E) (hw : ∀ i, BinaryFree.raw P i w = 1) : FreeGroup.lift t w = 1 := by
    have hz := h.word hs w hw
    rw [← hm, MonoidHom.comp_apply] at hz
    exact congrArg Multiplicative.ofAdd (e_injective
      ((congrArg (fun z : ℂˣ => (z : ℂ)) hz).trans e_zero.symm))
  obtain ⟨u, hu⟩ := BinaryFree.phase_of_relation P heq t hr
  refine ⟨u, fun e => ?_⟩
  rw [hu]
  exact congrArg (fun z : ℂˣ => (z : ℂ)) (ht e)

end Four.BinaryPOVM
