import Four.XORGame
import Four.Question

/-! Push the uniform hidden seed forward to a joint law on all four
questions. The generic XOR game has exactly the two biases computed in
the construction, including zero-mass tuples and all finite local bases. -/
noncomputable section
namespace Four.XOR
open scoped BigOperators Classical
open Quantum
open Filter Topology

section
variable {A : Type} [AddCommGroup A] [Fintype A]
  (P : Fin 4 → A × A →+ A) (s : A × A → ℂ)

def joint (z : Fin 4 → A) : ℝ := 𝔼 v, if questions P v = z then (1:ℝ) else 0

theorem joint_sum (f : (Fin 4 → A) → ℝ) :
    ∑ z, joint P z * f z = 𝔼 v, f (questions P v) := by
  simp only [joint, Fintype.expect_eq_sum_div_card, div_mul_eq_mul_div, Finset.sum_mul,
    ite_mul, one_mul, zero_mul, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp

def game : Game 4 where
  X := fun _ => A
  fin := fun _ => inferInstance
  target := fun z => decide (totalSign P s z = -1)
  law := joint P
  nonneg := by
    intro z
    apply Finset.expect_nonneg
    intro v _
    split <;> norm_num
  mass := by simpa using joint_sum P (fun _ => 1)

variable {P s} (hP : PairBij P) (hs : ∀ v, Sign (s v))

include hP hs in
theorem payoff_eq (f : (Fin 4 → A) → ℂ) :
    (game P s).payoff f = 𝔼 v, (s v * f (questions P v)).re := by
  refine (joint_sum P (fun z => ((game P s).sign z * f z).re)).trans ?_
  refine Finset.expect_congr rfl fun v _ => ?_
  change (toSign (decide (totalSign P s (questions P v) = -1)) * f _).re = _
  rw [total_on hP, toSign_decode (hs v)]

include hP hs in
theorem classical_eq :
    (game P s).classicalBias = Four.classicalBias P s := by
  apply congrArg sSup
  ext t
  constructor
  · rintro ⟨f,hf,rfl⟩
    refine ⟨f, hf, ?_⟩
    rw [Complex.re_expect]
    exact payoff_eq hP hs (fun z => ∏ i, f i (z i))
  · rintro ⟨f,hf,rfl⟩
    refine ⟨f, hf, ?_⟩
    rw [Complex.re_expect]
    exact (payoff_eq hP hs (fun z => ∏ i, f i (z i))).symm

include hP hs in
theorem entangled_eq :
    (game P s).entangledBias = Four.entangledBias P s := by
  apply congrArg sSup
  ext t
  constructor
  · rintro ⟨D,_,ψ,M,hψ,hM,rfl⟩
    refine ⟨D, inferInstance, ψ, M, hψ, hM, ?_⟩
    exact payoff_eq hP hs (correlation ψ M)
  · rintro ⟨D,_,ψ,M,hψ,hM,rfl⟩
    refine ⟨D, inferInstance, ψ, M, hψ, hM, ?_⟩
    exact (payoff_eq hP hs (correlation (X := fun _ => A) ψ M)).symm

end

theorem four : Solvable 4 := by
  obtain ⟨G,hG,hlim,_⟩ := Four.question_1_1
  refine ⟨fun n => game (proj (G n).T) (G n).s, fun n => ?_, ?_⟩
  · exact (entangled_eq (G n).pairs (G n).sign).trans (hG n)
  · exact hlim.congr' (Eventually.of_forall fun n => (classical_eq (G n).pairs (G n).sign).symm)

end Four.XOR
