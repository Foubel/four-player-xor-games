import Four.QuantumThreeDef

/-! Cross-player commutation lets us evaluate an arbitrary free word by
evaluating its three local projections separately. No within-player
commutation is imposed. -/
noncomputable section
namespace Four.Three
open scoped Classical

variable {E X Y Z G : Type} [Group G]

theorem lifts_commute (u v : E → G) (h : ∀ i j, Commute (u i) (v j))
    (x y : FreeGroup E) : Commute (FreeGroup.lift u x) (FreeGroup.lift v y) := by
  induction x using FreeGroup.induction_on with
  | one => rw [map_one]; exact Commute.one_left _
  | of i =>
    rw [FreeGroup.lift_apply_of]
    induction y using FreeGroup.induction_on with
    | one => rw [map_one]; exact Commute.one_right _
    | of j => rw [FreeGroup.lift_apply_of]; exact h i j
    | inv_of _ ih => rw [map_inv]; exact ih.inv_right
    | mul _ _ ih ik => rw [map_mul]; exact ih.mul_right ik
  | inv_of _ ih => rw [map_inv]; exact ih.inv_left
  | mul _ _ ih ik => rw [map_mul]; exact ih.mul_left ik

theorem lift_product (u v : E → G) (h : ∀ i j, Commute (u i) (v j)) (w : FreeGroup E) :
    FreeGroup.lift (fun e => u e * v e) w = FreeGroup.lift u w * FreeGroup.lift v w := by
  induction w using FreeGroup.induction_on with
  | one => simp
  | of i => simp
  | inv_of i ih =>
    rw [map_inv, ih, map_inv, map_inv, mul_inv_rev]
    exact (lifts_commute u v h _ _).inv_left.inv_right.symm.eq
  | mul x y ih ik =>
    rw [map_mul, ih, ik, map_mul, map_mul]
    exact (lifts_commute u v h y x).symm.mul_mul_mul_comm _ _

theorem lift_delta (a : E → X) (f : X → G) (e₀ : E) (w : FreeGroup E) :
    FreeGroup.lift (fun e => f (a e)) (delta id e₀ w) =
    FreeGroup.lift f (delta a e₀ w) := by
  have he : (FreeGroup.lift fun e => f (a e)).comp (delta id e₀) =
      (FreeGroup.lift f).comp (delta a e₀) := by
    apply FreeGroup.ext_hom
    intro e
    simp [delta]
  exact DFunLike.congr_fun he w

theorem normalized_lift (f : E → G) (e₀ : E) (w : FreeGroup E) :
    FreeGroup.lift f (delta id e₀ w) =
      FreeGroup.lift (fun e => f e * (f e₀)⁻¹) w := by
  have he : (FreeGroup.lift f).comp (delta id e₀) =
      FreeGroup.lift (fun e => f e * (f e₀)⁻¹) := by
    apply FreeGroup.ext_hom
    intro e
    simp [delta]
  exact DFunLike.congr_fun he w

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {a : E → X} {b : E → Y} {c : E → Z}

theorem Strategy.relation (D : Strategy X Y Z H) (e₀ : E) (w : FreeGroup E)
    (hx : delta a e₀ w = 1) (hy : delta b e₀ w = 1) (hz : delta c e₀ w = 1) :
    FreeGroup.lift (D.clause a b c) (delta id e₀ w) = 1 := by
  have h₁ (i j : E) : Commute (D.A (a i) * D.B (b i)) (D.C (c j)) :=
    (D.ac _ _).mul_left (D.bc _ _)
  have h₂ (i j : E) : Commute (D.A (a i)) (D.B (b j)) := D.ab _ _
  unfold clause
  rw [lift_product (fun e => D.A (a e) * D.B (b e)) (fun e => D.C (c e)) h₁,
      lift_product (fun e => D.A (a e)) (fun e => D.B (b e)) h₂,
      lift_delta a D.A, lift_delta b D.B, lift_delta c D.C, hx, hy, hz]
  simp

end Four.Three
