import Four.BinaryGroupPair

/-! Equality of extended characters follows from their values on commutators
of pairs of generators of each local group. -/

noncomputable section
namespace Four.BinaryGroup

theorem eq_on_comm {F : Type} [Group F] {φ ψ : Character (commutator F)}
    (h : ∀ x y, φ (comm x y) = ψ (comm x y)) : φ = ψ := by
  have hd : Subgroup.closure ((commutator F).subtype ⁻¹' commutatorSet F) = ⊤ := by
    rw [commutator_eq_closure F]
    exact Subgroup.closure_preimage_eq_top _
  apply MonoidHom.eq_of_eqOn_dense hd
  intro t ht
  obtain ⟨x, y, he⟩ := ht
  rw [show t = comm x y from Subtype.ext he.symm]
  exact h x y

namespace Extension
variable {G : Fin 4 → Type} [∀ i, Group (G i)] {S : Subgroup (∀ i, G i)} {χ χ' : Character S}
    (e : Extension S χ) (h : PairFull S)

def leftHom (i : Fin 4) (y : G i) : G i →* Multiplicative Ang where
  toFun x := Multiplicative.ofAdd (e.C i x y)
  map_one' := congrArg Multiplicative.ofAdd (e.one_left i y)
  map_mul' x z := congrArg Multiplicative.ofAdd (e.mul_left h i x z y)

def rightHom (i : Fin 4) (x : G i) : G i →* Multiplicative Ang where
  toFun y := Multiplicative.ofAdd (e.C i x y)
  map_one' := congrArg Multiplicative.ofAdd (e.one_right i x)
  map_mul' y z := congrArg Multiplicative.ofAdd (e.mul_right h i x y z)

variable (e' : Extension S χ') {W : Fin 4 → Type} (gen : ∀ i, W i → G i)
    (hgen : ∀ i, Subgroup.closure (Set.range (gen i)) = ⊤)
    (heq : ∀ i x y, e.C i (gen i x) (gen i y) = e'.C i (gen i x) (gen i y))

include h hgen heq

lemma C_eq (i : Fin 4) (x y : G i) : e.C i x y = e'.C i x y := by
  have hl (b : W i) : e.leftHom h i (gen i b) = e'.leftHom h i (gen i b) := by
    apply MonoidHom.eq_of_eqOn_dense (hgen i)
    rintro _ ⟨a, rfl⟩
    exact congrArg Multiplicative.ofAdd (heq i a b)
  have hr : e.rightHom h i x = e'.rightHom h i x := by
    apply MonoidHom.eq_of_eqOn_dense (hgen i)
    rintro _ ⟨b, rfl⟩
    exact DFunLike.congr_fun (hl b) x
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hr y)

theorem φ_eq : e.φ = e'.φ := by
  apply eq_on_comm
  intro x y
  apply Multiplicative.toAdd.injective
  rw [← e.sum_eq, ← e'.sum_eq]
  exact Finset.sum_congr rfl fun i _ ↦ e.C_eq h e' gen hgen heq i (x i) (y i)

theorem unique (x : ∀ i, G i) (hx : x ∈ commutator (∀ i, G i)) (hs : x ∈ S) :
    χ ⟨x, hs⟩ = χ' ⟨x, hs⟩ := by
  rw [← e.agree x hx hs, ← e'.agree x hx hs, e.φ_eq h e' gen hgen heq]

end Extension
end Four.BinaryGroup
