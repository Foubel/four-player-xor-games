import Four.EntangledTensor
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A finite row-column array acts on its complex Euclidean space.
A Hermitian involution acts by a linear isometric involution. -/
noncomputable section
namespace Four.Three.Tensor
open scoped BigOperators ComplexConjugate Classical
open Four.Entangled (Binary)

abbrev Mat (I : Type) := I → I → ℂ
abbrev Space (I : Type) := EuclideanSpace ℂ I

variable {I : Type}

def ident : Mat I := fun i j => if i = j then 1 else 0

variable [Fintype I]

def compose (A B : Mat I) : Mat I := fun i j => ∑ k, A i k * B k j

@[simp] theorem ident_compose (A : Mat I) : compose ident A = A := by
  funext i j
  simp [compose, ident, ite_mul]

@[simp] theorem compose_ident (A : Mat I) : compose A ident = A := by
  funext i j
  simp [compose, ident, mul_ite]

theorem ident_binary : Binary (ident : Mat I) := by
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · by_cases h : i = j <;> simp [ident, h, eq_comm]
  · exact congrFun (congrFun (ident_compose ident) i) j

theorem compose_self {A : Mat I} (h : Binary A) : compose A A = ident :=
  funext fun i => funext fun j => h.2 i j

/-- The state is an arbitrary array of coordinates in the common product basis. -/
def vec (v : I → ℂ) : Space I := WithLp.toLp 2 v

theorem vec_norm {v : I → ℂ} (hv : Dimension.Normalized v) : ‖vec v‖ = 1 := by
  have he : ‖vec v‖^2 = 1 :=
    (EuclideanSpace.norm_sq_eq _).trans (Dimension.norm_sq_sum hv)
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (he.trans (one_pow _).symm)

theorem inner_eq (u v : Space I) : inner ℂ u v = ∑ i, conj (u i) * v i := by
  rw [PiLp.inner_apply]
  apply Fintype.sum_congr
  intro i
  rw [RCLike.inner_apply, mul_comm]

/-- Matrix action, with row index first and column index second. -/
def act (A : Mat I) : Module.End ℂ (Space I) where
  toFun v := vec fun i => ∑ j, A i j * v j
  map_add' u v := by
    apply PiLp.ext
    intro i
    simp [vec, mul_add, Finset.sum_add_distrib]
  map_smul' c v := by
    apply PiLp.ext
    intro i
    simp only [vec, PiLp.toLp_apply, PiLp.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Fintype.sum_congr _ _ fun j => mul_left_comm _ _ _

theorem act_apply (A : Mat I) (v : Space I) (i : I) :
    act A v i = ∑ j, A i j * v j := rfl

theorem act_ident (v : Space I) : act ident v = v := by
  apply PiLp.ext
  intro i
  simp [act_apply, ident, ite_mul]

theorem act_compose (A B : Mat I) (v : Space I) :
    act (compose A B) v = act A (act B v) := by
  apply PiLp.ext
  intro i
  simp only [act_apply, compose, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem act_hermitian {A : Mat I} (h : Binary A) (u v : Space I) :
    inner ℂ (act A u) v = inner ℂ u (act A v) := by
  simp only [inner_eq, act_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Fintype.sum_congr
  intro i
  apply Fintype.sum_congr
  intro j
  rw [← h.1 i j]
  ring

theorem act_involutive {A : Mat I} (h : Binary A) : Function.Involutive (act A) := by
  intro v
  rw [← act_compose, compose_self h, act_ident]

theorem act_norm {A : Mat I} (h : Binary A) (v : Space I) : ‖act A v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), act_hermitian h, act_involutive h,
      inner_self_eq_norm_sq]

/-- The array itself is both the operator and its inverse. -/
def iso {A : Mat I} (h : Binary A) : Space I ≃ₗᵢ[ℂ] Space I :=
  ⟨LinearEquiv.ofInvolutive (act A) (act_involutive h), act_norm h⟩

theorem iso_apply {A : Mat I} (h : Binary A) (v : Space I) : iso h v = act A v := rfl

theorem iso_square {A : Mat I} (h : Binary A) : iso h * iso h = 1 := by
  apply LinearIsometryEquiv.ext
  exact act_involutive h

theorem iso_commute {A B : Mat I} (ha : Binary A) (hb : Binary B)
    (hc : compose A B = compose B A) : Commute (iso ha) (iso hb) := by
  show iso ha * iso hb = iso hb * iso ha
  apply LinearIsometryEquiv.ext
  intro v
  change act A (act B v) = act B (act A v)
  rw [← act_compose, hc, act_compose]

end Four.Three.Tensor
