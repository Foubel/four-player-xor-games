import Four.BinaryPOVMDef

/-! Transfer the two local cancellation estimates from each grouping of a
single four-player model. All four estimates hold on the very same state. -/
noncomputable section
namespace Four.BinaryPOVM
open Three.Contractions (eval eval_cons eval_nil eval_mem Stable)

variable {E : Type} [AddCommGroup E] {W : Fin 4 → Type} [∀ i, AddCommGroup (W i)]
  {P : ∀ i, E →+ W i} {s : E → ℂ}

abbrev Op (W : Fin 4 → Type) := ∀ M : Model W, Module.End ℂ M.H

def frontMap (W : Fin 4 → Type) :
    Three.Contractions.Op (W 0) (W 1) (W 2 × W 3) →* Op W where
  toFun U M := U M.front
  map_one' := rfl
  map_mul' _ _ := rfl

def backMap (W : Fin 4 → Type) :
    Three.Contractions.Op (W 2) (W 3) (W 0 × W 1) →* Op W where
  toFun U M := U M.back
  map_one' := rfl
  map_mul' _ _ := rfl

def short (W : Fin 4 → Type) : Submonoid (Op W) where
  carrier := {U | ∀ M v, ‖U M v‖ ≤ ‖v‖}
  one_mem' := fun _ _ => le_rfl
  mul_mem' := fun {_U V} hU hV M v => (hU M (V M v)).trans (hV M v)

def Near (P : ∀ i, E →+ W i) (s : E → ℂ) (U V : Op W) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (M : Model W) (ε : ℝ), 0 < ε → Good P s M ε →
    ‖U M M.ψ - V M M.ψ‖ ≤ K * ε

theorem stable (P : ∀ i, E →+ W i) (s : E → ℂ) : Stable (short W) (Near P s) where
  refl U := by
    refine ⟨1, one_pos, fun M ε hε _ => ?_⟩
    simpa using hε.le
  symm := by
    rintro U V ⟨K,hK,h⟩
    refine ⟨K, hK, fun M ε hε hg => ?_⟩
    rw [norm_sub_rev]
    exact h M ε hε hg
  trans := by
    rintro U V T ⟨K,hK,h⟩ ⟨L,hL,k⟩
    refine ⟨K+L, add_pos hK hL, fun M ε hε hg => ?_⟩
    rw [add_mul, ← sub_add_sub_cancel _ (V M M.ψ)]
    exact (norm_add_le _ _).trans (add_le_add (h M ε hε hg) (k M ε hε hg))
  left := by
    rintro T U V hT ⟨K,hK,h⟩
    refine ⟨K, hK, fun M ε hε hg => ?_⟩
    change ‖T M (U M M.ψ) - T M (V M M.ψ)‖ ≤ _
    rw [← map_sub]
    exact (hT M _).trans (h M ε hε hg)

theorem front_near {U V : Three.Contractions.Op (W 0) (W 1) (W 2 × W 3)}
    (h : Three.Contractions.Near (P 0) (P 1) (pair P 2 3) s U V) :
    Near P s (frontMap W U) (frontMap W V) := by
  obtain ⟨K, hK, hb⟩ := h
  exact ⟨K, hK, fun M ε hε hg => hb M.front ε hε hg.front⟩

theorem back_near {U V : Three.Contractions.Op (W 2) (W 3) (W 0 × W 1)}
    (h : Three.Contractions.Near (P 2) (P 3) (pair P 0 1) s U V) :
    Near P s (backMap W U) (backMap W V) := by
  obtain ⟨K, hK, hb⟩ := h
  exact ⟨K, hK, fun M ε hε hg => hb M.back ε hε hg.back⟩

omit [AddCommGroup E] in
theorem map_eval {M N : Type*} [Monoid M] [Monoid N] (g : M →* N) (U : E → M)
    (l : List (E × Bool)) : g (eval U l) = eval (fun e => g (U e)) l := by
  induction l with
  | nil => rw [eval_nil, eval_nil, map_one]
  | cons x l ih => rw [eval_cons, map_mul, ih, eval_cons]

def letter (P : ∀ i, E →+ W i) (i : Fin 4) (e : E) : Op W := fun M => M.A i (P i e)

theorem letter_mem (P : ∀ i, E →+ W i) (i : Fin 4) (e : E) : letter P i e ∈ short W :=
  fun M => M.bound i (P i e)

theorem letter_comm (P : ∀ i, E →+ W i) (i j : Fin 4) (hij : i ≠ j) (e f : E) :
    Commute (letter P i e) (letter P j f) :=
  funext fun M => (M.commute i j hij _ _).eq

/-- Each original reading can be cancelled by leaving this player alone
while grouping two of the other three players. -/
theorem cancel (hs : ∀ e, Sign (s e)) (l : List (E × Bool))
    (hw : ∀ i, BinaryFree.raw P i (FreeGroup.mk l) = 1) (i : Fin 4) :
    Near P s (eval (letter P i) l) 1 := by
  have hm (j : Fin 4) : FreeGroup.map (P j) (FreeGroup.mk l) = 1 := by
    rw [FreeGroup.map_eq_lift]
    exact hw j
  fin_cases i
  · have h := front_near (P := P)
      (Three.Contractions.cancel_A (P 1) (pair P 2 3) hs l (hm 0))
    rw [map_eval, map_one] at h
    exact h
  · have h := front_near (P := P)
      (Three.Contractions.cancel_B (P 0) (pair P 2 3) hs l (hm 1))
    rw [map_eval, map_one] at h
    exact h
  · have h := back_near (P := P)
      (Three.Contractions.cancel_A (P 3) (pair P 0 1) hs l (hm 2))
    rw [map_eval, map_one] at h
    exact h
  · have h := back_near (P := P)
      (Three.Contractions.cancel_B (P 2) (pair P 0 1) hs l (hm 3))
    rw [map_eval, map_one] at h
    exact h

end Four.BinaryPOVM
