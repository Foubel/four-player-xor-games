import Four.Algebra
import Four.Primitive
import Four.PrimitiveSign

/-! Local alternating forms, their cocycles and the quadratic sign lift. -/
noncomputable section
namespace Four
open scoped BigOperators Classical
variable {A : Type} [AddCommGroup A]

def localForms (T : A →+ A) (ω : Bi A) : Fin 4 → Bi A :=
  ![Layers.pullT ω T - ω, Layers.pullT ω T - Layers.pullT ω (T.comp T),
    - Layers.pullT ω T, ω]

def total (P : Fin 4 → A × A →+ A) (b : Fin 4 → Bi A) : Bi (A × A) :=
  AddMonoidHom.mk' (fun v =>
    AddMonoidHom.mk' (fun w => ∑ i, b i (P i v) (P i w)) (by
      intro x y; simp only [map_add, Finset.sum_add_distrib])) (by
        intro x y; ext z
        simp only [AddMonoidHom.mk'_apply, map_add, AddMonoidHom.add_apply,
          Finset.sum_add_distrib])

theorem total_apply (P : Fin 4 → A × A →+ A) (b : Fin 4 → Bi A) (v w : A × A) :
    total P b v w = ∑ i, b i (P i v) (P i w) := rfl

variable {d : ℕ} {T : A →+ A} {ω : Bi A}

theorem Obstruction.alts (H : Obstruction d T ω) (i : Fin 4) : IsAlt (localForms T ω i) := by
  intro x
  have ht : ω x (T (T x)) = 0 := by rw [← H.adjoint, H.alt]
  fin_cases i <;> simp [localForms, H.alt x, H.altT, ht]

theorem Obstruction.cancel (H : Obstruction d T ω) (v w : A × A) :
    total (proj T) (localForms T ω) v w = 0 := by
  simp [total_apply, Fin.sum_univ_succ, proj, localForms, map_add, H.adjoint]
  abel

theorem Obstruction.primitives [Finite A] (H : Obstruction d T ω) :
    ∃ b : Fin 4 → Bi A, (∀ i x y, b i x y - b i y x = localForms T ω i x y) ∧
      IsSymm (total (proj T) b) := by
  choose b hb using fun i => split_exists _ (H.alts i)
  refine ⟨b,hb,?_⟩
  intro x y
  apply sub_eq_zero.mp
  rw [total_apply, total_apply, ← Finset.sum_sub_distrib]
  simp only [hb]
  exact H.cancel x y

structure Lift (T : A →+ A) (ω : Bi A) (b : Fin 4 → Bi A)
    (Q : A × A → Ang) (α : Fin 4 → A → ℂ) : Prop where
  skew : ∀ i x y, b i x y - b i y x = localForms T ω i x y
  zero : Q 0 = 0
  polar : Polar Q (-total (proj T) b)
  unit : ∀ i u, ‖α i u‖ = 1
  sign : ∀ v, Sign (e (Q v) * ∏ i, α i (proj T i v))

theorem Obstruction.lift [Finite A] (H : Obstruction d T ω) :
    ∃ b Q α, Lift T ω b Q α := by
  obtain ⟨b, hb, hs⟩ := H.primitives
  have hn : IsSymm (-total (proj T) b) := by
    intro x y
    simp only [AddMonoidHom.neg_apply, hs x y]
  obtain ⟨Q,h0,hq⟩ := polar_exists _ hn
  obtain ⟨α,hα,hsg⟩ := obtain_sign T b Q h0 (by
    intro x y
    simpa only [h0, add_zero, AddMonoidHom.neg_apply, total_apply] using hq x y)
  exact ⟨b,Q,α,hb,h0,hq,hα,hsg⟩

variable {b : Fin 4 → Bi A} {Q : A × A → Ang} {α : Fin 4 → A → ℂ}

theorem Lift.cocycle (h : Lift T ω b Q α) (v w : A × A) :
    e (Q v) * e (Q w) = e (∑ i, b i (proj T i v) (proj T i w)) * e (Q (v+w)) := by
  have he := h.polar v w
  simp only [h.zero, add_zero, AddMonoidHom.neg_apply, total_apply] at he
  rw [← e_add, ← e_add]
  congr 1
  rw [eq_neg_iff_add_eq_zero] at he
  exact sub_eq_zero.mp (by
    rw [← neg_eq_zero]
    convert he using 1
    abel)

end Four
