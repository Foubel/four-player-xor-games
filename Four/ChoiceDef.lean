import Four.LayerDef

namespace Four
open Matrix
variable {d : ℕ}

structure Coeff (J : IntMat d) (M : Fin 4 → Fin 4 → IntMat d) : Prop where
  skew : Jᵀ = -J
  sq : J * J = -1
  diag : ∀ i, M i i = 0
  adj : ∀ i j, (M j i)ᵀ * J = J * M i j

def Hard (J : IntMat d) (M : Fin 4 → Fin 4 → IntMat d) : Prop :=
  ∀ C : Fin 4 → Mat₂ d, (∀ i, C i - (C i)ᵀ = red J) →
  ∀ n : ℕ, (∀ i j, i ≠ j → (C i * red (M i j) - (red (M j i))ᵀ * C j).rank ≤ n) →
  d < 48 * n
end Four
