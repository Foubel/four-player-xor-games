import Four.BinaryGroupExtend

/-! The commutator pairing of an extended character. -/
noncomputable section
namespace Four.BinaryGroup
open scoped commutatorElement

variable {F : Type} [Group F]

def comm (x y : F) : commutator F :=
  ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)⟩

@[simp] lemma comm_val (x y : F) : (comm x y).val = ⁅x, y⁆ := rfl
@[simp] lemma comm_one_left (x : F) : comm 1 x = 1 :=
  Subtype.ext (commutatorElement_one_left x)
@[simp] lemma comm_one_right (x : F) : comm x 1 = 1 :=
  Subtype.ext (commutatorElement_one_right x)
@[simp] lemma comm_self (x : F) : comm x x = 1 :=
  Subtype.ext (commutatorElement_self x)

lemma comm_mul_left (x y z : F) :
    comm (x * y) z = comm x (⁅y, z⁆) * comm y z * comm x z := by
  apply Subtype.ext
  change ⁅x * y, z⁆ = ⁅x, ⁅y, z⁆⁆ * ⁅y, z⁆ * ⁅x, z⁆
  rw [commutatorElement_mul_left_eq_conj_mul, commutatorElement_def x ⁅y, z⁆, inv_mul_cancel_right]

lemma comm_mul_right (x y z : F) :
    comm x (y * z) = comm x y * (comm y (⁅x, z⁆) * comm x z) := by
  apply Subtype.ext
  change ⁅x, y * z⁆ = ⁅x, y⁆ * (⁅y, ⁅x, z⁆⁆ * ⁅x, z⁆)
  rw [commutatorElement_mul_right_eq_mul_conj, commutatorElement_def y ⁅x, z⁆,
    inv_mul_cancel_right]
  simp only [mul_assoc]

variable {G : Fin 4 → Type} [∀ i, Group (G i)] {S : Subgroup (∀ i, G i)} {χ : Character S}

def singleComm (i : Fin 4) (x y : G i) : commutator (∀ i, G i) :=
  comm (MonoidHom.mulSingle G i x) (MonoidHom.mulSingle G i y)

lemma comm_decomp (x y : ∀ i, G i) :
    comm x y = singleComm 0 (x 0) (y 0) * singleComm 1 (x 1) (y 1) *
      singleComm 2 (x 2) (y 2) * singleComm 3 (x 3) (y 3) := by
  apply Subtype.ext
  funext i
  fin_cases i <;> simp [singleComm, commutatorElement_def, Pi.mulSingle_eq_of_ne]

namespace Extension
variable (e : Extension S χ)

def C (i : Fin 4) (x y : G i) : Ang := (e.φ (singleComm i x y)).toAdd

@[simp] lemma alternate (i : Fin 4) (x : G i) : e.C i x x = 0 := by
  simp [C, singleComm]

@[simp] lemma one_left (i : Fin 4) (x : G i) : e.C i 1 x = 0 := by
  simp [C, singleComm]

@[simp] lemma one_right (i : Fin 4) (x : G i) : e.C i x 1 = 0 := by
  simp [C, singleComm]

lemma vanishes (x : ∀ i, G i) (hx : x ∈ S) (y : ∀ i, G i) (hy : y ∈ S) :
    e.φ (comm x y) = 1 := by
  have hd := Subgroup.commutator_mem_commutator hx hy
  have hs := Subgroup.commutator_le_self S hd
  exact (e.agree _ (comm x y).property hs).trans (kills_derived χ hs hd)

lemma triple (h : PairFull S) (x y z : ∀ i, G i) : e.φ (comm x (⁅y, z⁆)) = 1 := by
  have hd : ⁅x, ⁅y, z⁆⁆ ∈ ⁅S, S⁆ := by
    apply third_le S h
    rw [Subgroup.commutator_comm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (comm y z).property
  have hs := Subgroup.commutator_le_self S hd
  exact (e.agree _ (comm x (⁅y, z⁆)).property hs).trans (kills_derived χ hs hd)

lemma mul_left (h : PairFull S) (i : Fin 4) (x y z : G i) :
    e.C i (x * y) z = e.C i x z + e.C i y z := by
  unfold C singleComm
  rw [map_mul, comm_mul_left, map_mul e.φ, map_mul e.φ, e.triple h, one_mul, mul_comm]
  rfl

lemma mul_right (h : PairFull S) (i : Fin 4) (x y z : G i) :
    e.C i x (y * z) = e.C i x y + e.C i x z := by
  unfold C singleComm
  rw [map_mul, comm_mul_right, map_mul e.φ, map_mul e.φ, e.triple h, one_mul]
  rfl

lemma sum_eq (x y : ∀ i, G i) :
    (∑ i, e.C i (x i) (y i)) = (e.φ (comm x y)).toAdd := by
  rw [Fin.sum_univ_four, comm_decomp, map_mul e.φ, map_mul e.φ, map_mul e.φ]
  rfl

lemma sum_zero (x : ∀ i, G i) (hx : x ∈ S) (y : ∀ i, G i) (hy : y ∈ S) :
    (∑ i, e.C i (x i) (y i)) = 0 := by
  rw [e.sum_eq, e.vanishes x hx y hy]
  rfl

end Extension
end Four.BinaryGroup
