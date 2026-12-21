import Four.XORGame
import Four.ThreeTensor

/-! The three-player lower bound in the full-product model. Reindexing
the local bases does not require the three dimensions to be equal. -/
noncomputable section
namespace Four.XOR
open scoped BigOperators Classical
open Four.Dimension (Normalized)
open Filter Topology

def triple (D : Fin 3 → Type) : (∀ i, D i) ≃ D 0 × D 1 × D 2 :=
  (Fin.consEquiv D).symm.trans
    (Equiv.prodCongr (Equiv.refl _) (piFinTwoEquiv (fun i : Fin 2 => D i.succ)))

theorem triple_apply (D : Fin 3 → Type) (v : ∀ i, D i) :
    triple D v = (v 0, v 1, v 2) := rfl

theorem triple_corr {X D : Fin 3 → Type} [∀ i, Fintype (D i)]
    (ψ : (∀ i, D i) → ℂ) (M : Family X D) (z : ∀ i, X i) :
    correlation ψ M z = Three.Tensor.correlation (ψ ∘ (triple D).symm)
      (M 0 (z 0)) (M 1 (z 1)) (M 2 (z 2)) := by
  refine Fintype.sum_equiv (triple D) _ _ fun x => ?_
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  congr 1
  refine Fintype.sum_equiv (triple D) _ _ fun y => ?_
  simp only [Fin.prod_univ_three, Equiv.symm_apply_apply]
  rfl

theorem Game.approx_three (G : Game 3) (h : G.entangledBias = 1) :
    Three.Tensor.SupOne (fun z : G.Inputs => z 0) (fun z => z 1) (fun z => z 2)
      G.sign G.law := by
  intro ε hε
  obtain ⟨t, ⟨D,_,ψ,M,hψ,hM,rfl⟩, ht⟩ := exists_lt_of_lt_csSup G.entNonempty
    (show 1-ε < G.entangledBias by rw [h]; exact sub_lt_self _ hε)
  refine ⟨_,⟨D 0, D 1, D 2, inferInstance, inferInstance, inferInstance,
    ψ ∘ (triple D).symm, M 0, M 1, M 2, ?_, hM 0, hM 1, hM 2, ?_⟩, ht.le⟩
  · exact ((triple D).symm.sum_comp _).trans hψ
  · apply Fintype.sum_congr
    intro z
    rw [triple_corr]

theorem Game.three_classical (G : Game 3) (h : G.entangledBias = 1) :
    (1:ℝ) / 2 ≤ G.classicalBias := by
  obtain ⟨_, ⟨f,g,k,hf,hg,hk,rfl⟩, he⟩ :=
    (G.approx_three h).witness G.nonneg G.mass G.isSign
  let F : G.Replies := (triple (fun i => G.X i → ℂ)).symm (f,g,k)
  have heq : (F 0, F 1, F 2) = (f,g,k) :=
    (triple (fun i => G.X i → ℂ)).apply_symm_apply _
  obtain ⟨h0,h1,h2⟩ := Prod.mk.inj heq |>.imp_right Prod.mk.inj
  refine he.trans (le_csSup ⟨1,G.classUpper⟩ ⟨F,?_,?_⟩)
  · intro i
    fin_cases i
    · exact h0.symm ▸ hf
    · exact h1.symm ▸ hg
    · exact h2.symm ▸ hk
  · rw [Three.Tensor.classicalValue, Complex.re_sum, Game.payoff]
    apply Fintype.sum_congr
    intro z
    rw [Fin.prod_univ_three, h0, h1, h2]
    simp [Complex.mul_re, mul_assoc]

theorem not_three : ¬ Solvable 3 := by
  rintro ⟨G,hG,hlim⟩
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num))).exists
  exact not_lt_of_ge ((G n).three_classical (hG n)) hn

end Four.XOR
