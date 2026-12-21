import Four.CSIter
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Pairwise bijections give a direction for every elimination and explicit conditional means. -/
noncomputable section
namespace Four
open scoped BigOperators ComplexConjugate

variable {A : Type} [AddCommGroup A] {P : Fin 4 → A × A →+ A}

namespace CS

lemma indexOrder (i : Fin 4) :
    ∃ j k l : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧
      ∀ a : Fin 4 → ℂ, (∏ r, a r) = a j * (a k * (a l * a i)) := by
  fin_cases i
  · refine ⟨1,2,3,by decide,by decide,by decide,?_⟩
    intro a; simp [Fin.prod_univ_four]; ring
  · refine ⟨0,2,3,by decide,by decide,by decide,?_⟩
    intro a; simp [Fin.prod_univ_four]; ring
  · refine ⟨0,1,3,by decide,by decide,by decide,?_⟩
    intro a; simp [Fin.prod_univ_four]; ring
  · refine ⟨0,1,2,by decide,by decide,by decide,?_⟩
    intro a; simp [Fin.prod_univ_four]; ring

lemma direction (hP : PairBij P) {i j : Fin 4} (hij : i ≠ j)
    (u : A → ℂ) (hu : ∀ x, ‖u x‖ ≤ 1) :
    ∃ d : A →+ A × A, (∀ a, P i (d a) = a) ∧ Stable d (fun v ↦ u (P j v)) := by
  let t := AddEquiv.ofBijective ((P i).prod (P j)) (hP i j hij)
  let d := t.symm.toAddMonoidHom.comp (AddMonoidHom.inl A A)
  have he (a : A) : (P i (d a), P j (d a)) = (a, 0) := t.apply_symm_apply (a, 0)
  refine ⟨d, fun a ↦ congrArg Prod.fst (he a), fun v ↦ hu _, ?_⟩
  intro v a
  have hz : P j (d a) = 0 := congrArg Prod.snd (he a)
  simp only [map_add, hz, add_zero]

end CS

variable [Fintype A] {Q : A × A → Ang}

/-- Generalized von Neumann estimate (17), in eighth-moment form. -/
theorem cs_u3 (hP : PairBij P) (hQ : Quad Q) (f : Fin 4 → A → ℂ)
    (hf : ∀ i x, ‖f i x‖ ≤ 1) (i : Fin 4) :
    ‖𝔼 v, e (Q v) * ∏ j, f j (P j v)‖ ^ 8 ≤ u3 (f i) := by
  obtain ⟨j,k,l,hij,hik,hil,horder⟩ := CS.indexOrder i
  obtain ⟨d₁,hd₁,hu₁⟩ := CS.direction hP hij (f j) (hf j)
  obtain ⟨d₂,hd₂,hu₂⟩ := CS.direction hP hik (f k) (hf k)
  obtain ⟨d₃,hd₃,hu₃⟩ := CS.direction hP hil (f l) (hf l)
  have he (v : A × A) :
      e (Q v) * ∏ r, f r (P r v) =
        f j (P j v) * (f k (P k v) * (f l (P l v) * (e (Q v) * f i (P i v)))) := by
    rw [horder (fun r ↦ f r (P r v))]
    ring
  simp_rw [he]
  exact CS.eliminateQuad _ _ _ _ _ _ _ hd₁ hd₂ hd₃ hu₁ hu₂ hu₃ Q hQ _

namespace CS

def game (P : Fin 4 → A × A →+ A) (Q : A × A → Ang) (f : Fin 4 → A → ℂ) : ℂ :=
  𝔼 v, e (Q v) * ∏ j, f j (P j v)

omit [Fintype A] in
lemma boundProd (f : Fin 4 → A → ℂ) (hf : ∀ i x, ‖f i x‖ ≤ 1)
    (s : Finset (Fin 4)) (v : A × A) :
    ‖e (Q v) * ∏ j ∈ s, f j (P j v)‖ ≤ 1 := by
  rw [norm_mul, norm_e, one_mul, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hf j _)

lemma game_bound (f : Fin 4 → A → ℂ) (hf : ∀ i x, ‖f i x‖ ≤ 1) :
    ‖game P Q f‖ ≤ 1 :=
  normOne _ (boundProd f hf _)

omit [AddCommGroup A] [Fintype A] in
lemma updateBound (f : Fin 4 → A → ℂ) (hf : ∀ i x, ‖f i x‖ ≤ 1) (i : Fin 4)
    (g : A → ℂ) (hg : ∀ x, ‖g x‖ ≤ 1) : ∀ j x, ‖Function.update f i g j x‖ ≤ 1 := by
  intro j x
  by_cases hj : j = i
  · subst j; rw [Function.update_self]; apply hg
  · rw [Function.update_of_ne hj]; apply hf

lemma dual (hP : PairBij P) (Q : A × A → Ang) (f : Fin 4 → A → ℂ)
    (hf : ∀ i x, ‖f i x‖ ≤ 1) (i : Fin 4) :
    ∃ h : A → ℂ, (∀ x, ‖h x‖ ≤ 1) ∧
      ∀ g : A → ℂ, game P Q (Function.update f i g) = 𝔼 x, h x * g x := by
  obtain ⟨j,_,_,hij,_⟩ := indexOrder i
  let t := Equiv.ofBijective (fun v ↦ (P i v, P j v)) (hP i j hij)
  let s := Finset.univ.erase i
  let F : A × A → ℂ := fun v ↦ e (Q v) * ∏ r ∈ s, f r (P r v)
  refine ⟨fun x ↦ 𝔼 y, F (t.symm (x, y)), fun x ↦ normOne _ (fun y ↦ boundProd f hf s _), ?_⟩
  intro g
  have hv (v : A × A) :
      e (Q v) * ∏ r, Function.update f i g r (P r v) = F v * g (P i v) := by
    have hs : (∏ r ∈ s, Function.update f i g r (P r v)) = ∏ r ∈ s, f r (P r v) := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hr).1]
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, ← mul_assoc]
    exact congrArg (fun z ↦ e (Q v) * z * g (P i v)) hs
  unfold game
  simp_rw [hv, Finset.expect_mul]
  let J : A × A → ℂ := fun z ↦ F (t.symm z) * g z.1
  calc
    _ = 𝔼 z, J z := by
      refine Fintype.expect_equiv t _ _ fun v ↦ ?_
      dsimp only [J]
      rw [t.symm_apply_apply]
      rfl
    _ = _ := Finset.expect_product _ _ J

end CS
end Four
