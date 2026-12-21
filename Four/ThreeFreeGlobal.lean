import Four.QuantumThree
import Four.ThreeFreeComponents
import Four.ThreePhase

/-! From a family of approximately perfect strategies to phases on all clauses. -/

namespace Four.Three

variable {E X Y Z : Type} {a : E → X} {b : E → Y} {c : E → Z} {s : E → ℂ}

/-- All clauses have a common phase factorization, even when the clause graph
has several components or the clause set is empty. -/
theorem Approx.phase (h : Approx a b c s) (hs : ∀ i, Sign (s i)) :
    ∃ (u : X → Ang) (v : Y → Ang) (w : Z → Ang),
      ∀ i, Four.e (u (a i) + v (b i) + w (c i)) = s i := by
  apply ThreeFree.glue
  intro d
  induction d using Quot.inductionOn with
  | _ j =>
    let q := ThreeFree.component a b c
    let I := {i // q i = q j}
    let f : I → E := Subtype.val
    have hc : ThreeFree.Connected (a ∘ f) (b ∘ f) (c ∘ f) :=
      ThreeFree.connected_fiber (q j)
    obtain ⟨u, v, w, he⟩ := (h.comp f).phase_connected (fun i => hs (f i)) ⟨j, rfl⟩ hc
    exact ⟨u, v, w, fun i hi => he ⟨i, hi⟩⟩

end Four.Three
