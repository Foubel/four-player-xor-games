import Four.Pairing
import Four.Skew
import Four.MatrixAvoidChoice

/-! Algebraic data needed downstream. The row image is the invariant, so no
choice of an identification with the dual enters the lower bound. -/
noncomputable section
namespace Four
open scoped BigOperators Classical

variable {G : Type} [AddCommGroup G]

theorem IsAlt.skew {B : Bi G} (h : IsAlt B) (x y : G) : B x y = -B y x := by
  have e := h (x + y)
  simp only [map_add, AddMonoidHom.add_apply, h x, h y, add_zero, zero_add] at e
  exact eq_neg_of_add_eq_zero_right e

structure Obstruction (d : ℕ) (T : G →+ G) (ω : Bi G) : Prop where
  alt : IsAlt ω
  altT : ∀ x, ω x (T x) = 0
  pairs : PairBij (proj T)
  bound : ∀ B : Bi G, (∀ x y, B x y - B y x = ω x y) →
    2^d < (Nat.card (defect B T).range)^96

theorem Obstruction.adjoint {d : ℕ} {T : G →+ G} {ω : Bi G}
    (h : Obstruction d T ω) (x y : G) : ω (T x) y = ω x (T y) := by
  have e := h.altT (x+y)
  simp only [map_add, AddMonoidHom.add_apply, h.altT x, h.altT y, add_zero, zero_add] at e
  rw [h.alt.skew]
  exact (eq_neg_of_add_eq_zero_right e).symm

theorem pair_bij [Finite G] (T : G →+ G) (h : ∀ x, T x = 0 ∨ T x = x → x = 0) :
    PairBij (proj T) := by
  intro i j hij
  let F : G × G →+ G × G := (proj T i).prod (proj T j)
  change Function.Bijective F
  apply Finite.injective_iff_bijective.mp
  apply (injective_iff_map_eq_zero F).mpr
  rintro ⟨x,y⟩ hF
  have hx : proj T i (x,y) = 0 := congrArg Prod.fst hF
  have hy : proj T j (x,y) = 0 := congrArg Prod.snd hF
  have f1 (u v : G) (a : u = 0) (b : u+v = 0) : v = 0 := by rwa [a, zero_add] at b
  have f2 (u v : G) (a : u+v = 0) (b : u+T v = 0) : v = 0 :=
    h v (Or.inr (add_left_cancel (b.trans a.symm)))
  have f3 (u v : G) (a : v = 0) (b : u+v = 0) : u = 0 := by rwa [a, add_zero] at b
  have f4 (u v : G) (a : v = 0) (b : u+T v = 0) : u = 0 := by rwa [a, map_zero, add_zero] at b
  have f5 (u v : G) (a : u = 0) (b : u+T v = 0) : v = 0 := h v (Or.inl (f1 _ _ a b))
  suffices x = 0 ∧ y = 0 by exact Prod.ext this.1 this.2
  fin_cases i <;> fin_cases j <;> simp [proj] at hx hy hij
  · exact ⟨hx,hy⟩
  · exact ⟨hx,f1 x y hx hy⟩
  · exact ⟨hx,f5 x y hx hy⟩
  · exact ⟨hy,hx⟩
  · exact ⟨f3 x y hx hy,hx⟩
  · exact ⟨f4 x y hx hy,hx⟩
  · exact ⟨hy,f1 x y hy hx⟩
  · exact ⟨f3 x y hy hx,hy⟩
  · exact ⟨f3 x y (f2 x y hx hy) hx,f2 x y hx hy⟩
  · exact ⟨hy,f5 x y hy hx⟩
  · exact ⟨f4 x y hy hx,hy⟩
  · exact ⟨f3 x y (f2 x y hy hx) hy,f2 x y hy hx⟩

namespace Layers
variable {d : ℕ} (J : IntMat d) (M : Fin 4 → Fin 4 → IntMat d)

def form : Bi (A d) :=
  AddMonoidHom.mk' (fun x =>
    ((w J x.1).comp (AddMonoidHom.fst _ _)) - ((w J x.2).comp (AddMonoidHom.snd _ _))) (by
      intro x y
      ext z
      simp only [Prod.fst_add, Prod.snd_add, map_add, AddMonoidHom.add_apply,
        AddMonoidHom.sub_apply, AddMonoidHom.comp_apply]
      abel)

theorem form_apply (x y : A d) : form J x y = w J x.1 y.1 - w J x.2 y.2 := rfl

theorem form_contract (i : Fin 4) (a b : Fin d) : (2 ^ (ordExp i - 1) : ℕ) •
    contract (form J) (g i a) (h i a) (g i b) (h i b) = tauB (red J a b) := by
  simp only [contract, form_apply, g, h, map_zero, AddMonoidHom.zero_apply, zero_sub,
    zero_add, sub_zero, w_r, ite_true, smul_neg]
  rw [smul_comm, top_t]
  change -(J a b • ZMod.toAddCircle (1 : ZMod 2)) = ZMod.toAddCircle ((J a b : ℤ) : ZMod 2)
  rw [← map_zsmul, ← map_neg, zsmul_eq_mul, mul_one]
  congr 1
  generalize (J a b : ZMod 2) = z
  revert z
  decide

theorem obstruction (H : Coeff J M) (L : Hard J M) :
    Obstruction d (T M) (form J) where
  alt x := by rw [form_apply, w_alt J H.skew, w_alt J H.skew, sub_self]
  altT x := by
    have hu (v : R d) : w J v (U M v) = 0 := wU_alt J M H v
    have hw := w_alt J H.skew
    simp only [form_apply, T, AddMonoidHom.mk'_apply, map_sub, map_add, hu, hw x.2,
      hw.skew x.2 x.1]
    abel
  pairs := pair_bij _ (ker_or_fixed M)
  bound := skew_bound (layer M H.diag) L (form_contract J)
    (by rw [Nat.card_eq_fintype_card, card_A])

theorem obstruction_exists (d : ℕ) (hd : 0 < d) (he : Even d) :
    ∃ (T : A d →+ A d) (ω : Bi (A d)), Obstruction d T ω := by
  obtain ⟨J,M,H,L⟩ := coeff_exists d hd he
  exact ⟨T M, form J, obstruction J M H L⟩
end Layers
end Four
