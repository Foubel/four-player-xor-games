import Four.ThreeTensorMatrix
import Four.QuantumThreeDef

/-! The three local matrices act by inserting the identity on the other
two legs. Their common-space action has exactly the tensor coordinates
used to define the signed bias. -/
noncomputable section
namespace Four.Three.Tensor
open scoped BigOperators ComplexConjugate Classical
open Four.Entangled (Binary)

variable {I J K : Type}

/-- The product basis is indexed by arbitrary triples of local basis vectors. -/
def kron (A : Mat I) (B : Mat J) (C : Mat K) : Mat (I × J × K) :=
  fun x y => A x.1 y.1 * B x.2.1 y.2.1 * C x.2.2 y.2.2

theorem kron_ident :
    kron (ident : Mat I) (ident : Mat J) (ident : Mat K) = ident := by
  funext x y
  by_cases hx : x.1 = y.1 <;> by_cases hy : x.2.1 = y.2.1 <;>
    by_cases hz : x.2.2 = y.2.2 <;> simp [kron, ident, Prod.ext_iff, hx, hy, hz]

variable [Fintype I] [Fintype J] [Fintype K]

theorem kron_compose (A D : Mat I) (B F : Mat J) (C G : Mat K) :
    compose (kron A B C) (kron D F G) =
      kron (compose A D) (compose B F) (compose C G) := by
  funext x y
  simp only [compose, kron, Fintype.sum_prod_type, mul_assoc]
  simp only [Finset.sum_mul_sum]
  simp only [Finset.mul_sum]
  apply Fintype.sum_congr
  intro i
  apply Fintype.sum_congr
  intro j
  apply Fintype.sum_congr
  intro k
  ring

theorem kron_binary {A : Mat I} {B : Mat J} {C : Mat K}
    (ha : Binary A) (hb : Binary B) (hc : Binary C) : Binary (kron A B C) := by
  constructor
  · intro x y
    simp only [kron, map_mul, ← ha.1, ← hb.1, ← hc.1]
  · have hh : compose (kron A B C) (kron A B C) = ident := by
      rw [kron_compose, compose_self ha, compose_self hb, compose_self hc, kron_ident]
    exact fun x y => congrFun (congrFun hh x) y

/-- The state need not be a product state. The observables use only
the questions of their respective players. -/
def correlation (ψ : I × J × K → ℂ) (A : Mat I) (B : Mat J) (C : Mat K) : ℂ :=
  ∑ x, conj (ψ x) * ∑ y, (A x.1 y.1 * B x.2.1 y.2.1 * C x.2.2 y.2.2) * ψ y

theorem correlation_eq (ψ : I × J × K → ℂ) (A : Mat I) (B : Mat J) (C : Mat K) :
    correlation ψ A B C = inner ℂ (vec ψ) (act (kron A B C) (vec ψ)) := by
  rw [inner_eq]
  rfl

theorem joint_action (A : Mat I) (B : Mat J) (C : Mat K) (v : Space (I × J × K)) :
    act (kron A ident ident) (act (kron ident B ident) (act (kron ident ident C) v)) =
      act (kron A B C) v := by
  rw [← act_compose, ← act_compose]
  simp only [kron_compose, compose_ident, ident_compose]

variable {X Y Z : Type} {ψ : I × J × K → ℂ} {A : X → Mat I} {B : Y → Mat J} {C : Z → Mat K}

/-- Extend each local involution by the identity. Both the common unit
vector and each operator are the arrays from the finite strategy. -/
def strategy (hψ : Dimension.Normalized ψ) (hA : ∀ x, Binary (A x))
    (hB : ∀ y, Binary (B y)) (hC : ∀ z, Binary (C z)) :
    Three.Strategy X Y Z (Space (I × J × K)) where
  ψ := vec ψ
  norm_ψ := vec_norm hψ
  A x := iso (kron_binary (hA x) ident_binary ident_binary)
  B y := iso (kron_binary ident_binary (hB y) ident_binary)
  C z := iso (kron_binary ident_binary ident_binary (hC z))
  binaryA _ := iso_square _
  binaryB _ := iso_square _
  binaryC _ := iso_square _
  ab _ _ := iso_commute _ _ (by simp only [kron_compose, compose_ident, ident_compose])
  ac _ _ := iso_commute _ _ (by simp only [kron_compose, compose_ident, ident_compose])
  bc _ _ := iso_commute _ _ (by simp only [kron_compose, compose_ident, ident_compose])

variable {E : Type}

theorem strategy_correlation (hψ : Dimension.Normalized ψ) (hA : ∀ x, Binary (A x))
    (hB : ∀ y, Binary (B y)) (hC : ∀ z, Binary (C z))
    (a : E → X) (b : E → Y) (c : E → Z) (i : E) :
    let D := strategy hψ hA hB hC
    inner ℂ D.ψ (D.clause a b c i D.ψ) = correlation ψ (A (a i)) (B (b i)) (C (c i)) := by
  change inner ℂ (vec ψ) (act (kron (A (a i)) ident ident)
    (act (kron ident (B (b i)) ident) (act (kron ident ident (C (c i))) (vec ψ)))) = _
  rw [joint_action, correlation_eq]

end Four.Three.Tensor
