import Four.ThreeContractionsMetric

/-! Agreement of signs on all joint word relations for near-perfect
strategies with Hermitian contractions. No operator inverses are taken. -/
noncomputable section
namespace Four.Three.Contractions

variable {E X Y Z : Type} {a : E → X} {b : E → Y} {c : E → Z} {s : E → ℂ}

theorem cancel_A (b : E → Y) (c : E → Z) (hs : ∀ i, Sign (s i))
    (l : List (E × Bool)) (ha : FreeGroup.map a (FreeGroup.mk l) = 1) :
    Near a b c s (eval (fun i => A (a i)) l) 1 := by
  let V (i : E) : Op X Y Z := B (b i) * C (c i)
  have hV (i : E) : V i ∈ short X Y Z := (short X Y Z).mul_mem (short_B _) (short_C _)
  have hc (x : X) (i : E) : Commute (A x) (V i) := (comm_AB _ _).mul_right (comm_AC _ _)
  have he (i : E) : A (a i) * V i = clause a b c i := (mul_assoc _ _ _).symm
  exact (partners a A V hs short_A hV (fun x M => M.symmA x) hc he).cancel (stable a b c s) l ha

theorem cancel_B (a : E → X) (c : E → Z) (hs : ∀ i, Sign (s i))
    (l : List (E × Bool)) (hb : FreeGroup.map b (FreeGroup.mk l) = 1) :
    Near a b c s (eval (fun i => B (b i)) l) 1 := by
  let V (i : E) : Op X Y Z := A (a i) * C (c i)
  have hV (i : E) : V i ∈ short X Y Z := (short X Y Z).mul_mem (short_A _) (short_C _)
  have hc (y : Y) (i : E) : Commute (B y) (V i) := (comm_AB _ _).symm.mul_right (comm_BC _ _)
  have he (i : E) : B (b i) * V i = clause a b c i := by
    unfold V clause
    rw [← mul_assoc, (comm_AB _ _).symm.eq]
  exact (partners b B V hs short_B hV (fun y M => M.symmB y) hc he).cancel (stable a b c s) l hb

theorem cancel_C (a : E → X) (b : E → Y) (hs : ∀ i, Sign (s i))
    (l : List (E × Bool)) (hc : FreeGroup.map c (FreeGroup.mk l) = 1) :
    Near a b c s (eval (fun i => C (c i)) l) 1 := by
  let V (i : E) : Op X Y Z := A (a i) * B (b i)
  have hV (i : E) : V i ∈ short X Y Z := (short X Y Z).mul_mem (short_A _) (short_B _)
  have ht (z : Z) (i : E) : Commute (C z) (V i) :=
    (comm_AC _ _).symm.mul_right (comm_BC _ _).symm
  have he (i : E) : C (c i) * V i = clause a b c i := (ht (c i) i).eq
  exact (partners c C V hs short_C hV (fun z M => M.symmC z) ht he).cancel (stable a b c s) l hc

theorem cancel_all (hs : ∀ i, Sign (s i)) (l : List (E × Bool))
    (ha : FreeGroup.map a (FreeGroup.mk l) = 1) (hb : FreeGroup.map b (FreeGroup.mk l) = 1)
    (hc : FreeGroup.map c (FreeGroup.mk l) = 1) :
    Near a b c s (eval (clause a b c) l) 1 := by
  let U (i : E) : Op X Y Z := A (a i)
  let V (i : E) : Op X Y Z := B (b i)
  let W (i : E) : Op X Y Z := C (c i)
  have h₁ (i j : E) : Commute (U i * V i) (W j) := (comm_AC _ _).mul_left (comm_BC _ _)
  have h₂ (i j : E) : Commute (U i) (V j) := comm_AB _ _
  have h := stable a b c s
  change Near a b c s (eval (fun i => U i * V i * W i) l) 1
  rw [eval_mul _ _ h₁, eval_mul _ _ h₂]
  have hu : eval U l ∈ short X Y Z := eval_mem (fun _ => short_A _) _
  have hv : eval V l ∈ short X Y Z := eval_mem (fun _ => short_B _) _
  refine h.trans (h.left ((short X Y Z).mul_mem hu hv) (cancel_C a b hs l hc)) ?_
  rw [mul_one]
  refine h.trans (h.left hu (cancel_B a c hs l hb)) ?_
  rw [mul_one]
  exact cancel_A b c hs l ha

theorem eval_sign (hs : ∀ i, Sign (s i)) (l : List (E × Bool)) :
    eval (fun i => (scalar (s i) : Op X Y Z)) l =
      scalar ((FreeGroup.lift (fun i => signUnit (s i) (hs i)) (FreeGroup.mk l)) : ℂ) := by
  have hinv (i : E) : (signUnit (s i) (hs i))⁻¹ = signUnit (s i) (hs i) := by
    apply inv_eq_of_mul_eq_one_left
    exact Units.ext ((sq (s i)).symm.trans (sq_eq_one_iff.mpr (hs i)))
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [eval_cons, ih, FreeGroup.lift_mk, FreeGroup.lift_mk]
    cases x with
    | mk i d => cases d <;> simp only [List.map_cons, List.prod_cons, Bool.cond_true, Bool.cond_false,
        hinv, Units.val_mul, signUnit_val, map_mul]

/-- Every joint raw relation is satisfied by the scalar signs. -/
theorem Approx.raw (h : Approx a b c s) (hs : ∀ i, Sign (s i)) (w : FreeGroup E)
    (ha : FreeGroup.map a w = 1) (hb : FreeGroup.map b w = 1) (hc : FreeGroup.map c w = 1) :
    (FreeGroup.lift fun i => signUnit (s i) (hs i)) w = 1 := by
  obtain ⟨l⟩ := w
  have st := stable a b c s
  have hr := st.scalar_word (clause a b c) (fun i => scalar (s i)) (short_clause _ _ _)
    (fun i => short_scalar (hs i)) (fun i => scalar_comm (s i))
    (fun i => near_clause a b c i (hs i)) l
  rw [eval_sign hs l] at hr
  exact Units.ext (h.scalar_eq (st.trans (st.symm hr) (cancel_all hs l ha hb hc)))

theorem map_delta (a : E → X) (i₀ : E) (w : FreeGroup E) :
    FreeGroup.map a (delta id i₀ w) = delta a i₀ w := by
  have h : (FreeGroup.map a).comp (delta id i₀) = delta a i₀ := by
    apply FreeGroup.ext_hom
    intro i
    simp [delta]
  exact DFunLike.congr_fun h w

theorem Approx.word (h : Approx a b c s) (hs : ∀ i, Sign (s i)) (i₀ : E)
    (w : FreeGroup E) (hx : delta a i₀ w = 1) (hy : delta b i₀ w = 1)
    (hz : delta c i₀ w = 1) :
    (FreeGroup.lift fun i => signUnit (s i) (hs i) * (signUnit (s i₀) (hs i₀))⁻¹) w = 1 := by
  rw [← normalized_lift]
  exact h.raw hs _ ((map_delta _ _ _).trans hx) ((map_delta _ _ _).trans hy)
    ((map_delta _ _ _).trans hz)

end Four.Three.Contractions
