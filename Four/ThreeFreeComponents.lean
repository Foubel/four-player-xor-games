import Four.ThreeFreeSplit

/-! Gluing phase assignments along the connected components of a three-player game. -/

namespace Four.ThreeFree

variable {E X Y Z : Type}

/-- A path joining clauses of the same component stays in that component. -/
theorem connected_fiber {r : E → E → Prop} (d : Quot r) :
    ∀ i j : {i // Quot.mk r i = d},
      Relation.EqvGen (fun i j : {i // Quot.mk r i = d} => r i.val j.val) i j := by
  rintro ⟨i, hi⟩ ⟨j, hj⟩
  have hij := Quot.eqvGen_exact (hi.trans hj.symm)
  revert hi hj
  induction hij with
  | rel i j h => exact fun _ _ => .rel _ _ h
  | refl i => exact fun _ _ => .refl _
  | symm i j _ ih => exact fun hj hi => .symm _ _ (ih hi hj)
  | trans i j k hij _ ih ik =>
    intro hi hk
    have hj := (Quot.eqvGen_sound hij).symm.trans hi
    exact .trans _ _ _ (ih hi hj) (ik hj hk)

/-- A question that occurs selects a unique component. Assign zero on unused questions. -/
theorem glue_question {D : Type} (q : E → D) (a : E → X) (f : D → X → Ang)
    (h : ∀ i j, a i = a j → q i = q j) :
    ∃ g : X → Ang, ∀ i, g (a i) = f (q i) (a i) := by
  classical
  refine ⟨fun x => if hx : ∃ i, a i = x then f (q hx.choose) x else 0, ?_⟩
  intro i
  have hx : ∃ j, a j = a i := ⟨i, rfl⟩
  simp only [dite_eq_left hx, h _ _ hx.choose_spec]

/-- Quotienting clauses by shared questions identifies exactly the connected components. -/
abbrev Component (a : E → X) (b : E → Y) (c : E → Z) :=
  Quot (fun i j => a i = a j ∨ b i = b j ∨ c i = c j)

abbrev component (a : E → X) (b : E → Y) (c : E → Z) (i : E) : Component a b c :=
  Quot.mk _ i

/-- Phases from the individual components give phases on the original game.
The clause set can be empty, and there is no finiteness hypothesis. -/
theorem glue (a : E → X) (b : E → Y) (c : E → Z) (s : E → ℂ)
    (h : ∀ d : Component a b c, ∃ (u : X → Ang) (v : Y → Ang) (w : Z → Ang),
      ∀ i, component a b c i = d → Four.e (u (a i) + v (b i) + w (c i)) = s i) :
    ∃ (u : X → Ang) (v : Y → Ang) (w : Z → Ang),
      ∀ i, Four.e (u (a i) + v (b i) + w (c i)) = s i := by
  let q := component a b c
  choose u v w he using h
  obtain ⟨u', hu⟩ := glue_question q a u (fun _ _ h => Quot.sound (.inl h))
  obtain ⟨v', hv⟩ := glue_question q b v (fun _ _ h => Quot.sound (.inr (.inl h)))
  obtain ⟨w', hw⟩ := glue_question q c w (fun _ _ h => Quot.sound (.inr (.inr h)))
  refine ⟨u', v', w', fun i => ?_⟩
  rw [hu, hv, hw]
  exact he (q i) i rfl

end Four.ThreeFree
