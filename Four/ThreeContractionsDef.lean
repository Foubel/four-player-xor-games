import Four.ThreeContractionsAlgebra

/-! A common space and three families of Hermitian contractions, as in
the expectation formulation of binary measurements. An operator family
can act on different spaces in different strategies. -/
noncomputable section
namespace Four.Three.Contractions

structure Model (X Y Z : Type) where
  H : Type
  normed : NormedAddCommGroup H
  ip : InnerProductSpace ℂ H
  ψ : H
  norm_ψ : ‖ψ‖ = 1
  A : X → Module.End ℂ H
  B : Y → Module.End ℂ H
  C : Z → Module.End ℂ H
  boundA : ∀ x v, ‖A x v‖ ≤ ‖v‖
  boundB : ∀ y v, ‖B y v‖ ≤ ‖v‖
  boundC : ∀ z v, ‖C z v‖ ≤ ‖v‖
  symmA : ∀ x v w, inner ℂ (A x v) w = inner ℂ v (A x w)
  symmB : ∀ y v w, inner ℂ (B y v) w = inner ℂ v (B y w)
  symmC : ∀ z v w, inner ℂ (C z v) w = inner ℂ v (C z w)
  ab : ∀ x y, Commute (A x) (B y)
  ac : ∀ x z, Commute (A x) (C z)
  bc : ∀ y z, Commute (B y) (C z)

attribute [instance] Model.normed Model.ip

variable {E X Y Z : Type}

/-- Families of endomorphisms indexed by the strategy, with pointwise composition. -/
abbrev Op (X Y Z : Type) := ∀ M : Model X Y Z, Module.End ℂ M.H

def A (x : X) : Op X Y Z := fun M => M.A x
def B (y : Y) : Op X Y Z := fun M => M.B y
def C (z : Z) : Op X Y Z := fun M => M.C z

def scalar : ℂ →* Op X Y Z where
  toFun z M := algebraMap ℂ (Module.End ℂ M.H) z
  map_one' := by funext M; exact map_one (algebraMap ℂ (Module.End ℂ M.H))
  map_mul' z w := by funext M; exact map_mul (algebraMap ℂ (Module.End ℂ M.H)) z w

theorem scalar_apply (z : ℂ) (M : Model X Y Z) (v : M.H) : scalar z M v = z • v :=
  Module.algebraMap_end_apply ℂ ℂ M.H z v

theorem scalar_comm (z : ℂ) (T : Op X Y Z) : Commute (scalar z) T := by
  show scalar z * T = T * scalar z
  funext M
  exact Algebra.commutes z (T M)

theorem scalar_sq {z : ℂ} (hz : Sign z) : (scalar z : Op X Y Z) * scalar z = 1 := by
  rw [← map_mul, show z * z = 1 from (sq z).symm.trans (sq_eq_one_iff.mpr hz), map_one]

def short (X Y Z : Type) : Submonoid (Op X Y Z) where
  carrier := {U | ∀ M v, ‖U M v‖ ≤ ‖v‖}
  one_mem' := fun _ _ => le_rfl
  mul_mem' := fun {_U V} hU hV M v => (hU M (V M v)).trans (hV M v)

theorem short_scalar {z : ℂ} (hz : Sign z) : scalar z ∈ short X Y Z := by
  intro M v
  rw [scalar_apply, norm_smul]
  rcases hz with rfl | rfl <;> simp

theorem short_A (x : X) : A x ∈ short X Y Z := fun M => M.boundA x
theorem short_B (y : Y) : B y ∈ short X Y Z := fun M => M.boundB y
theorem short_C (z : Z) : C z ∈ short X Y Z := fun M => M.boundC z

theorem comm_AB (x : X) (y : Y) : Commute (A x : Op X Y Z) (B y) :=
  funext fun M => (M.ab x y).eq

theorem comm_AC (x : X) (z : Z) : Commute (A x : Op X Y Z) (C z) :=
  funext fun M => (M.ac x z).eq

theorem comm_BC (y : Y) (z : Z) : Commute (B y : Op X Y Z) (C z) :=
  funext fun M => (M.bc y z).eq

def Symmetric (T : Op X Y Z) : Prop :=
  ∀ M v w, inner ℂ (T M v) w = inner ℂ v (T M w)

def clause (a : E → X) (b : E → Y) (c : E → Z) (i : E) : Op X Y Z :=
  A (a i) * B (b i) * C (c i)

theorem short_clause (a : E → X) (b : E → Y) (c : E → Z) (i : E) :
    clause a b c i ∈ short X Y Z :=
  (short X Y Z).mul_mem ((short X Y Z).mul_mem (short_A _) (short_B _)) (short_C _)

def Model.win (M : Model X Y Z) (a : E → X) (b : E → Y) (c : E → Z)
    (s : E → ℂ) (i : E) : ℝ :=
  (1 + (s i * inner ℂ M.ψ (clause a b c i M M.ψ)).re) / 2

def SupOne [Fintype E] (a : E → X) (b : E → Y) (c : E → Z) (s : E → ℂ) (p : E → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M : Model X Y Z, 1 - δ < ∑ i, p i * M.win a b c s i

def Good (a : E → X) (b : E → Y) (c : E → Z) (s : E → ℂ) (M : Model X Y Z) (ε : ℝ) : Prop :=
  ∀ i, 4 * (1 - M.win a b c s i) ≤ ε^2

def Approx (a : E → X) (b : E → Y) (c : E → Z) (s : E → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M, Good a b c s M ε

/-- Agreement up to a constant times the tolerance. The constant is
chosen before the space, the operators, the state and the tolerance. -/
def Near (a : E → X) (b : E → Y) (c : E → Z) (s : E → ℂ) (U V : Op X Y Z) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ (M : Model X Y Z) (ε : ℝ), 0 < ε → Good a b c s M ε →
    ‖U M M.ψ - V M M.ψ‖ ≤ K * ε

theorem stable (a : E → X) (b : E → Y) (c : E → Z) (s : E → ℂ) :
    Stable (short X Y Z) (Near a b c s) where
  refl U := by
    refine ⟨1, one_pos, fun M ε hε _ => ?_⟩
    simpa using hε.le
  symm := by
    rintro U V ⟨K,hK,h⟩
    refine ⟨K, hK, fun M ε hε hg => ?_⟩
    rw [norm_sub_rev]
    exact h M ε hε hg
  trans := by
    rintro U V W ⟨K,hK,h⟩ ⟨L,hL,k⟩
    refine ⟨K+L, add_pos hK hL, fun M ε hε hg => ?_⟩
    rw [add_mul, ← sub_add_sub_cancel _ (V M M.ψ)]
    exact (norm_add_le _ _).trans (add_le_add (h M ε hε hg) (k M ε hε hg))
  left := by
    rintro T U V hT ⟨K,hK,h⟩
    refine ⟨K, hK, fun M ε hε hg => ?_⟩
    change ‖T M (U M M.ψ) - T M (V M M.ψ)‖ ≤ _
    rw [← map_sub]
    exact (hT M _).trans (h M ε hε hg)

end Four.Three.Contractions
