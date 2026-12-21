import Four.XORGame

/-! Adding one player with a single question preserves the full set of
classical biases and takes every finite entangled strategy to one with the
same signed mean. Only the reverse classical inclusion uses k > 0. -/
noncomputable section
namespace Four.XOR
open scoped BigOperators Classical
open Four.Dimension (Normalized)
open Four.Entangled (Binary)
open Filter Topology

variable {k : ℕ}

abbrev more (X : Fin k → Type) : Fin (k+1) → Type := Fin.cases Unit X

local instance moreFin (X : Fin k → Type) [∀ i, Fintype (X i)] : ∀ i, Fintype (more X i) :=
  Fin.cases (inferInstance : Fintype Unit) (fun i => inferInstanceAs (Fintype (X i)))

def drop (X : Fin k → Type) : (∀ i, more X i) ≃ (∀ i, X i) where
  toFun z i := z i.succ
  invFun z := Fin.cons () z
  left_inv z := by
    funext i
    cases i using Fin.cases with
    | zero => exact Subsingleton.elim (α := Unit) _ _
    | succ i => rfl
  right_inv _ := rfl

def Game.pad (G : Game k) : Game (k+1) where
  X := more G.X
  fin := moreFin G.X
  target := G.target ∘ drop G.X
  law := G.law ∘ drop G.X
  nonneg := fun z => G.nonneg (drop G.X z)
  mass := ((drop G.X).sum_comp G.law).trans G.mass

theorem Game.pad_payoff (G : Game k) (f : G.Inputs → ℂ) :
    G.pad.payoff (fun z => f (drop G.X z)) = G.payoff f :=
  (drop G.X).sum_comp (fun z => G.law z * (G.sign z * f z).re)

theorem Game.classValues_pad (G : Game k) (hk : 0 < k) :
    G.pad.classValues = G.classValues := by
  ext b
  constructor
  · rintro ⟨f,hf,rfl⟩
    let j : Fin k := ⟨0,hk⟩
    let g : G.Replies := fun i x => (if i = j then f 0 () else 1) * f i.succ x
    refine ⟨g, ?_, ?_⟩
    · intro i x
      dsimp only [g]
      by_cases hi : i = j
      · rcases hf 0 () with h | h <;> rcases hf i.succ x with h' | h' <;>
          simp [hi, h, h', Sign]
      · simp only [ite_eq_right hi, one_mul]
        exact hf _ _
    · rw [← G.pad_payoff (fun z => ∏ i, g i (z i))]
      apply congrArg G.pad.payoff
      funext z
      have hz : z 0 = () := Subsingleton.elim (α := Unit) _ _
      rw [Fin.prod_univ_succ, hz]
      dsimp only [g]
      rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq' j (fun _ => f 0 ())]
      rfl
  · rintro ⟨g,hg,rfl⟩
    let f : G.pad.Replies := Fin.cases (fun _ => 1) g
    refine ⟨f, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact fun _ => Or.inl rfl
      | succ i => exact hg i
    · rw [← G.pad_payoff (fun z => ∏ i, g i (z i))]
      apply congrArg G.pad.payoff
      funext z
      rw [Fin.prod_univ_succ, show f 0 (z 0) = 1 from rfl, one_mul]
      rfl

def extend {X D : Fin k → Type} (M : Family X D) : Family (more X) (more D) :=
  Fin.cases (fun _ _ _ => 1) M

theorem extend_corr {X D : Fin k → Type} [∀ i, Fintype (D i)]
    (ψ : (∀ i, D i) → ℂ) (M : Family X D) (z : ∀ i, more X i) :
    correlation (ψ ∘ drop D) (extend M) z = correlation ψ M (drop X z) := by
  refine Fintype.sum_equiv (drop D) _ _ fun x => ?_
  simp only [Function.comp_apply]
  congr 1
  refine Fintype.sum_equiv (drop D) _ _ fun y => ?_
  rw [Fin.prod_univ_succ, show extend M 0 (z 0) (x 0) (y 0) = 1 from rfl, one_mul]
  rfl

theorem Game.entValues_subset (G : Game k) : G.entValues ⊆ G.pad.entValues := by
  rintro _ ⟨D,_,ψ,M,hψ,hM,rfl⟩
  refine ⟨more D, moreFin D, ψ ∘ drop D, extend M, ?_, ?_, ?_⟩
  · exact ((drop D).sum_comp _).trans hψ
  · intro i
    cases i using Fin.cases with
    | zero =>
      intro u
      change Binary (fun _ _ : Unit => (1:ℂ))
      simp [Binary]
    | succ i => exact hM i
  · rw [← G.pad_payoff (correlation ψ M)]
    exact congrArg G.pad.payoff (funext fun z => (extend_corr ψ M z).symm)

theorem Game.pad_perfect (G : Game k) (h : G.entangledBias = 1) :
    G.pad.entangledBias = 1 := by
  refine le_antisymm G.pad.entangledBias_le_one ?_
  exact h.ge.trans (csSup_le_csSup ⟨1,G.pad.entUpper⟩ G.entNonempty G.entValues_subset)

theorem Solvable.succ (h : Solvable k) (hk : 0 < k) : Solvable (k+1) := by
  obtain ⟨G,hG,hlim⟩ := h
  refine ⟨fun n => (G n).pad, fun n => (G n).pad_perfect (hG n), ?_⟩
  exact hlim.congr' (Eventually.of_forall fun n => congrArg sSup ((G n).classValues_pad hk).symm)

end Four.XOR
