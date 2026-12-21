import Four.TwoCopiesLocal

/-! Derivation of the joint Born law on the doubled local bases. We group
coordinates by player and explicitly reindex by copy only in the proof. -/

noncomputable section
namespace Four.TwoCopies
open scoped BigOperators ComplexConjugate Classical
open Quantum

variable {X : Type}

def first (p : Fin 4 → X × X) (i : Fin 4) := (p i).1
def second (p : Fin 4 → X × X) (i : Fin 4) := (p i).2
def pack (a b : Fin 4 → X) (i : Fin 4) := (a i, b i)

def regroup (X : Type) : (Fin 4 → X × X) ≃ ((Fin 4 → X) × (Fin 4 → X)) where
  toFun p := (first p, second p)
  invFun q := pack q.1 q.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem sum_packed {R : Type} [Fintype X] [AddCommMonoid R] (f : (Fin 4 → X × X) → R) :
    ∑ p, f p = ∑ a, ∑ b, f (pack a b) := by
  rw [← Fintype.sum_prod_type' (fun a b => f (pack a b))]
  exact Fintype.sum_equiv (regroup X) _ _ (fun _ => rfl)

theorem sum_factors {R : Type} [Fintype X] [Semiring R] (f g : (Fin 4 → X) → R) :
    ∑ p, f (first p) * g (second p) = (∑ a, f a) * ∑ b, g b := by
  rw [← sum_pair f g]
  exact Fintype.sum_equiv (regroup X) _ _ (fun _ => rfl)

variable {A : Type}

/-- Two copies of the shared state, in a basis indexed by four local pairs. -/
def state (ψ : QState A) (x : Basis A) : ℂ := ψ (first x) * ψ (second x)

/-- Tensor product of the four local measurements, each depending only
on the corresponding question. -/
def projector4 (M : QMeasurements A) (z : Fin 4 → A) (t : Joint) (x y : Basis A) : ℂ :=
  ∏ i, localProjector (M i (z i)) (t i) (x i) (y i)

theorem projector_factor (M : QMeasurements A) (z : Fin 4 → A) (t : Joint) (x y : Basis A) :
    projector4 M z t x y = tensorProjector M z (first t) (first x) (first y) *
      tensorProjector M z (second t) (second x) (second y) := by
  simp only [projector4, localProjector, Finset.prod_mul_distrib, tensorProjector, first, second]

variable [Fintype A]

private theorem product_diagonal [DecidableEq X] (x y : Fin 4 → X) (f : Fin 4 → ℂ) :
    ∏ i, (if x i = y i then f i else 0) = if x = y then ∏ i, f i else 0 := by
  by_cases h : x = y
  · subst y; simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h'
      exact h (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

def JointProjective (F : Joint → Basis A → Basis A → ℂ) : Prop :=
  (∀ a x y, conj (F a x y) = F a y x) ∧
  (∀ x y, ∑ a, F a x y = if x = y then 1 else 0) ∧
  ∀ a b x y, ∑ r, F a x r * F b r y = if a = b then F a x y else 0

/-- The projectors on all four doubled spaces also form a complete orthogonal
family. No condition on the question tuple is used. -/
theorem joint_projective (M : QMeasurements A) (hM : ∀ i u, QBinary (M i u))
    (z : Fin 4 → A) : JointProjective (projector4 M z) := by
  let L (i : Fin 4) := localProjector (M i (z i))
  have hL (i : Fin 4) : Projective (L i) := local_projective _ (hM i (z i))
  refine ⟨?_, ?_, ?_⟩
  · intro a x y
    rw [projector4, map_prod, projector4]
    exact Finset.prod_congr rfl fun i _ => (hL i).1 _ _ _
  · intro x y
    change ∑ a : Joint, ∏ i, L i (a i) (x i) (y i) = _
    rw [← Fintype.prod_sum (κ := fun _ : Fin 4 => Bits)
      (fun i t => L i t (x i) (y i))]
    have he := product_diagonal x y (fun _ => 1)
    rw [Finset.prod_const_one] at he
    exact (Finset.prod_congr rfl (fun i _ => (hL i).2.1 (x i) (y i))).trans he
  · intro a b x y
    simp only [projector4, ← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (κ := fun _ : Fin 4 => Local A)
      (fun i t => localProjector (M i (z i)) (a i) (x i) t *
        localProjector (M i (z i)) (b i) t (y i))]
    exact (Finset.prod_congr rfl (fun i _ => (hL i).2.2 (a i) (b i) (x i) (y i))).trans
      (product_diagonal a b (fun i => L i (a i) (x i) (y i)))

theorem normalized (ψ : QState A) (hψ : QNormalized ψ) :
    ∑ x, conj (state ψ x) * state ψ x = 1 := by
  have he (x : Basis A) : conj (state ψ x) * state ψ x =
      (conj (ψ (first x)) * ψ (first x)) * (conj (ψ (second x)) * ψ (second x)) := by
    rw [state, map_mul, mul_mul_mul_comm]
  simp only [he]
  rw [sum_factors (fun x => conj (ψ x) * ψ x) (fun x => conj (ψ x) * ψ x)]
  unfold QNormalized at hψ
  rw [hψ, one_mul]

/-- Joint probability from the squared norm of the projected doubled state. -/
def jointBorn (ψ : QState A) (M : QMeasurements A) (z : Fin 4 → A) (t : Joint) : ℝ :=
  ∑ x, ‖∑ y, projector4 M z t x y * state ψ y‖ ^ 2

theorem amplitude_factor (ψ : QState A) (M : QMeasurements A) (z : Fin 4 → A)
    (t : Joint) (x : Basis A) :
    ∑ y, projector4 M z t x y * state ψ y =
      (∑ y, tensorProjector M z (first t) (first x) y * ψ y) *
        ∑ y, tensorProjector M z (second t) (second x) y * ψ y := by
  rw [← sum_factors]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [projector_factor, state, mul_mul_mul_comm]

/-- Independence is a consequence of the tensor product coefficients. -/
theorem born_factor (ψ : QState A) (M : QMeasurements A) (z : Fin 4 → A) (t : Joint) :
    jointBorn ψ M z t = born ψ M z (first t) * born ψ M z (second t) := by
  unfold jointBorn born
  rw [← sum_factors]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [amplitude_factor, norm_mul, mul_pow]

theorem born_pair (ψ : QState A) (M : QMeasurements A) (z : Fin 4 → A) (a b : Outcome) :
    jointBorn ψ M z (pack a b) = born ψ M z a * born ψ M z b :=
  born_factor ψ M z (pack a b)

theorem joint_nonneg (ψ : QState A) (M : QMeasurements A) (z : Fin 4 → A) (t : Joint) :
    0 ≤ jointBorn ψ M z t :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem joint_total (ψ : QState A) (hψ : QNormalized ψ)
    (M : QMeasurements A) (hM : ∀ i u, QBinary (M i u)) (z : Fin 4 → A) :
    ∑ t, jointBorn ψ M z t = 1 := by
  simp only [born_factor]
  rw [sum_factors (born ψ M z) (born ψ M z), born_total ψ hψ M hM, one_mul]

end Four.TwoCopies
