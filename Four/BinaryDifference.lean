import Four.Base

/-! The mixed third difference of a function vanishing on both axes at zero
is its additivity defect in one argument. This argument needs no finiteness
or exponent hypothesis. -/

noncomputable section
namespace Four
namespace BinaryDifference

variable {E : Type} [AddCommGroup E] {W : Fin 4 → Type} [∀ i, AddCommGroup (W i)]

private lemma others : ∀ i : Fin 4, ∃ j k l : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧
    ∀ t : Fin 4, t = i ∨ t = j ∨ t = k ∨ t = l := by decide

/-- Lift the three directions (x,0), (y,0), (0,z) independently so that
each of the other three players misses one of the directions. -/
theorem first (P : ∀ i, E →+ W i)
    (hP : ∀ i j : Fin 4, i ≠ j → ∀ x : W i, ∀ y : W j, ∃ v, P i v = x ∧ P j v = y)
    (c : ∀ i, W i → W i → Ang) (hc : ∀ v w, ∑ i, c i (P i v) (P i w) = 0)
    (h1 : ∀ i u, c i u 0 = 0) (h2 : ∀ i u, c i 0 u = 0) :
    ∀ i x y z, c i (x + y) z = c i x z + c i y z := by
  intro i x y z
  obtain ⟨j,k,l,hij,hik,hil,cover⟩ := others i
  obtain ⟨u,hui,huj⟩ := hP i j hij x 0
  obtain ⟨v,hvi,hvk⟩ := hP i k hik y 0
  obtain ⟨w,hwi,hwl⟩ := hP i l hil z 0
  have he : ∑ t, (c t (P t (u + v)) (P t w) -
      (c t (P t u) (P t w) + c t (P t v) (P t w))) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hc, hc, hc, zero_add, sub_zero]
  rw [Finset.sum_eq_single i] at he
  · rw [map_add, hui, hvi, hwi] at he
    exact sub_eq_zero.mp he
  · intro t _ hti
    rcases cover t with hti' | rfl | rfl | rfl
    · contradiction
    · simp [huj, h2]
    · simp [hvk, h2]
    · simp [hwl, h1]
  · simp

end BinaryDifference

/-- Equation (20) and vanishing on the axes imply biadditivity of each local
function. The second additivity identity follows by swapping the two inputs. -/
theorem binary_difference {E : Type} [AddCommGroup E] {W : Fin 4 → Type}
    [∀ i, AddCommGroup (W i)] (P : ∀ i, E →+ W i)
    (hP : ∀ i j : Fin 4, i ≠ j → ∀ x : W i, ∀ y : W j, ∃ v, P i v = x ∧ P j v = y)
    (c : ∀ i, W i → W i → Ang) (hc : ∀ v w, ∑ i, c i (P i v) (P i w) = 0)
    (h1 : ∀ i u, c i u 0 = 0) (h2 : ∀ i u, c i 0 u = 0) :
    ∃ C : ∀ i, Bi (W i), ∀ i x y, C i x y = c i x y := by
  have ha := BinaryDifference.first P hP c hc h1 h2
  have hb := BinaryDifference.first P hP (fun i x y => c i y x) (fun v w => hc w v) h2 h1
  let C (i : Fin 4) : Bi (W i) :=
    AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (c i x) (fun y z => hb i y z x))
      (fun x y => AddMonoidHom.ext (ha i x y))
  exact ⟨C, fun _ _ _ => rfl⟩

end Four

#print axioms Four.binary_difference
