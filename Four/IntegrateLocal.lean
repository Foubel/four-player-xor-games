import Four.IntegrateMean

/-! The local inequality (16) with a single choice of coset for all directions. -/
noncomputable section
namespace Four
open scoped BigOperators ComplexConjugate Classical

variable {A : Type} [AddCommGroup A]

namespace Integrate

lemma factorAtom (K : AddSubgroup A) (C : Bi K) (f g : A → ℂ)
    (a z : A × AddChar A ℂ) (u : A) (h t : K) (hz : z.1 = ↑h)
    (he : z.2 (t : A) = e (C h t)) :
    atom f g (a + z) (u + ↑t) =
      conj (z.2 u) * (conj (e (C h t)) * f ((u + a.1) + ↑(t + h)) *
        conj (a.2 (u + ↑t) * g (u + ↑t))) := by
  have hx : u + (t : A) + (a.1 + z.1) = u + a.1 + ↑(t + h) := by
    rw [hz, AddSubgroup.coe_add]
    abel
  rw [atom, Prod.fst_add, Prod.snd_add, hx, AddChar.add_apply, z.2.map_add_eq_mul, he]
  simp only [map_mul]
  ring

variable [Fintype A]

lemma factorMean (K : AddSubgroup A) (C : Bi K) (f g : A → ℂ)
    (a z : A × AddChar A ℂ) (u : A) (h : K) (hz : z.1 = ↑h)
    (he : ∀ t : K, z.2 (t : A) = e (C h t)) :
    ‖𝔼 t : K, atom f g (a + z) (u + ↑t)‖ =
      ‖𝔼 t : K, conj (e (C h t)) * f ((u + a.1) + ↑(t + h)) *
        conj (a.2 (u + ↑t) * g (u + ↑t))‖ := by
  simp_rw [fun t ↦ factorAtom K C f g a z u h t hz (he t)]
  rw [← Finset.mul_expect, norm_mul, Complex.norm_conj, z.2.norm_apply, one_mul]

end Integrate

variable [Fintype A]

/-- Inequality (16). We choose arbitrary lifts of K into the radical. Translating each
lift by the same uniform a in H and averaging recovers the full initial mean. -/
theorem local_of_radical (H : AddSubgroup (A × AddChar A ℂ)) (K : AddSubgroup A)
    (hK : K ≤ (radical H).map (AddMonoidHom.fst _ _)) (f g : A → ℂ)
    (hg : ∀ x, ‖g x‖ ≤ 1) :
    ∃ (u : A) (G : K → ℂ) (C : Bi K), (∀ t, ‖G t‖ ≤ 1) ∧ IsSymm C ∧
      radicalTheta H f g ≤
        𝔼 h : K, ‖𝔼 t : K, conj (e (C h t)) * f (u + ↑(t+h)) * conj (G t)‖ ^ 2 := by
  obtain ⟨s,C,hs,hC,he⟩ := Integrate.lifts H K hK
  obtain ⟨a,u,hu⟩ := Integrate.pickBoth H K s f g
  let G := fun t : K ↦ a.val.2 (u + ↑t) * g (u + ↑t)
  refine ⟨u + a.val.1,G,C,?_,hC,?_⟩
  · intro t
    dsimp only [G]
    rw [norm_mul, a.val.2.norm_apply, one_mul]
    exact hg _
  · apply hu.trans
    refine Finset.expect_le_expect fun h _ ↦ ?_
    exact le_of_eq (congrArg (fun r : ℝ ↦ r ^ 2)
      (Integrate.factorMean K C f g a.val (s h).val u h (hs h) (he h)))

end Four
