import Four.IntegrateLift

/-! Average over translates of the chosen lifts, then over cosets of the direct factor. -/
noncomputable section
namespace Four.Integrate
open scoped BigOperators ComplexConjugate Classical

variable {A : Type} [AddCommGroup A] [Fintype A]

lemma pick {V : Type} [Fintype V] [Nonempty V] (f : V → ℝ) :
    ∃ x : V, (𝔼 v, f v) ≤ f x := by
  obtain ⟨x,_,hx⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty
    (le_refl (𝔼 v, f v))
  exact ⟨x,hx⟩

/-- For any fixed h, translation by s h preserves the uniform law on H.
The averaging identity does not require s to be additive. -/
lemma pickShift {V W : Type} [Fintype V] [Fintype W] [AddCommGroup V] [Nonempty W]
    (s : W → V) (f : V → ℝ) : ∃ a : V, (𝔼 z, f z) ≤ 𝔼 h, f (a + s h) := by
  have hs (h : W) : (𝔼 a, f (a + s h)) = 𝔼 z, f z :=
    Fintype.expect_equiv (Equiv.addRight _) _ _ fun _ ↦ rfl
  obtain ⟨a,ha⟩ := pick (fun a ↦ 𝔼 h, f (a + s h))
  rw [Finset.expect_comm] at ha
  simp_rw [hs, Fintype.expect_const] at ha
  exact ⟨a,ha⟩

lemma boundClass (K : AddSubgroup A) (f : A → ℂ) :
    ‖𝔼 x, f x‖ ^ 2 ≤ 𝔼 u, ‖𝔼 t : K, f (u + ↑t)‖ ^ 2 := by
  have he : (𝔼 u, 𝔼 t : K, f (u + ↑t)) = 𝔼 x, f x := by
    rw [Finset.expect_comm]
    simp_rw [CS.meanShift, Fintype.expect_const]
  rw [← he]
  exact CS.normMeanSq _

/-- Jensen's inequality is applied before choosing u. In particular u is independent
of the direction h. -/
lemma pickClass (K : AddSubgroup A) (F : K → A → ℂ) :
    ∃ u : A, (𝔼 h, ‖𝔼 x, F h x‖ ^ 2) ≤ 𝔼 h, ‖𝔼 t : K, F h (u + ↑t)‖ ^ 2 := by
  have he : (𝔼 h, ‖𝔼 x, F h x‖ ^ 2) ≤ 𝔼 h, 𝔼 u, ‖𝔼 t : K, F h (u + ↑t)‖ ^ 2 :=
    Finset.expect_le_expect fun h _ ↦ boundClass K (F h)
  rw [Finset.expect_comm (f := fun h u ↦ ‖𝔼 t : K, F h (u + ↑t)‖ ^ 2)] at he
  obtain ⟨u,hu⟩ := pick (fun u ↦ 𝔼 h, ‖𝔼 t : K, F h (u + ↑t)‖ ^ 2)
  exact ⟨u,he.trans hu⟩

omit [Fintype A] in
def atom (f g : A → ℂ) (z : A × AddChar A ℂ) (x : A) :=
  conj (z.2 x) * f (x + z.1) * conj (g x)

lemma pickBoth (H : AddSubgroup (A × AddChar A ℂ)) (K : AddSubgroup A)
    (s : K → H) (f g : A → ℂ) :
    ∃ (a : H) (u : A), radicalTheta H f g ≤
      𝔼 h, ‖𝔼 t : K, atom f g (a + s h).val (u + ↑t)‖ ^ 2 := by
  obtain ⟨a,ha⟩ := pickShift s (fun z ↦ ‖𝔼 x, atom f g z.val x‖ ^ 2)
  obtain ⟨u,hu⟩ := pickClass K (fun h ↦ atom f g (a + s h).val)
  exact ⟨a,u,ha.trans hu⟩

end Four.Integrate
