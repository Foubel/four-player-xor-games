import Four.Base
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.AddCircle.Real

noncomputable section
namespace Four

abbrev Mat₂ (d : ℕ) := Matrix (Fin d) (Fin d) (ZMod 2)
abbrev IntMat (d : ℕ) := Matrix (Fin d) (Fin d) ℤ
def red {d : ℕ} (M : IntMat d) : Mat₂ d :=
  M.map (Int.castRingHom (ZMod 2))
def ordExp (i : Fin 4) := 4 + 2 * i.val
def shift (i j : Fin 4) := 3 + i.val - j.val
def tauB (b : ZMod 2) : Ang := ZMod.toAddCircle b
variable {A : Type} [AddCommGroup A] {d : ℕ}

def contract (B : Bi A) (u v x y : A) : Ang :=
  B u y + B v x + B v y
def defect (B : Bi A) (T : A →+ A) : Bi A :=
  AddMonoidHom.mk' (fun x => (B x).comp T - B (T x)) (by
    intro x y
    ext z
    simp [sub_add_sub_comm])

/-- Generator identities for four different orders and two coordinates per slot. -/
structure LayerEq (T : A →+ A) (M : Fin 4 → Fin 4 → IntMat d)
    (g : Fin 4 → Fin d → A) (h : Fin 4 → Fin d → A) : Prop where
  diag : ∀ i, M i i = 0
  g_ord : ∀ i a, (2 ^ ordExp i : ℕ) • g i a = 0
  h_ord : ∀ i a, (2 ^ ordExp i : ℕ) • h i a = 0
  Tg : ∀ j a, T (g j a) = h j a +
    ∑ i : Fin 4, ∑ b : Fin d, (2 ^ shift i j * M i j b a : ℤ) • g i b
  Th : ∀ j a, T (h j a) = -g j a - h j a +
    ∑ i : Fin 4, ∑ b : Fin d, (2 ^ shift i j * M i j b a : ℤ) • h i b

def LowDefect (T : A →+ A) (B : Bi A) (n : ℕ) : Prop :=
  Nat.card (defect B T).range ≤ 2 ^ n

def Residue (B : Bi A) (g h : Fin 4 → Fin d → A) (C : Fin 4 → Mat₂ d) : Prop :=
  ∀ i a b, tauB (C i a b) = (2 ^ (ordExp i - 1) : ℕ) •
    contract B (g i a) (h i a) (g i b) (h i b)
end Four
