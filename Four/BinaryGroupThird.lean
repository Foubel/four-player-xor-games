import Four.BinaryGroupDef
import Mathlib.Algebra.Group.Subgroup.Finite

/-! Triple commutators in a pairwise surjective subgroup of a fourfold product. -/

namespace Four.BinaryGroup

variable {G : Fin 4 → Type} [∀ i, Group (G i)] (S : Subgroup (∀ i, G i))

/-- The subgroup of lifts which are trivial in coordinate j. -/
def omitCoord (j : Fin 4) := S ⊓ (Pi.evalMonoidHom G j).ker

lemma omit_self (j : Fin 4) :
    (omitCoord S j).map (Pi.evalMonoidHom G j) = ⊥ :=
  (Subgroup.map_eq_bot_iff _).mpr inf_le_right

lemma omit_other (h : PairFull S) (i j : Fin 4) (hij : i ≠ j) :
    (omitCoord S j).map (Pi.evalMonoidHom G i) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨s, hs, hi, hj⟩ := h i j hij x 1
  exact ⟨s, ⟨hs, MonoidHom.mem_ker.mpr hj⟩, hi⟩

private lemma others : ∀ i : Fin 4, ∃ j k l : Fin 4, i ≠ j ∧ i ≠ k ∧ i ≠ l ∧
    ∀ a : Fin 4, a ≠ i → a = j ∨ a = k ∨ a = l := by decide

/-- All of the third lower central subgroup of one coordinate, embedded in the
product, lies in the derived group of S. Use a distinct omitted coordinate
for each of the three subgroups before taking the iterated commutator. -/
lemma third_single (h : PairFull S) (i : Fin 4) :
    (⁅commutator (G i), (⊤ : Subgroup (G i))⁆).map (MonoidHom.mulSingle G i) ≤ ⁅S, S⁆ := by
  obtain ⟨j, k, l, hj, hk, hl, hall⟩ := others i
  let T := ⁅⁅omitCoord S j, omitCoord S k⁆, omitCoord S l⁆
  have ht : T ≤ ⁅S, S⁆ :=
    Subgroup.commutator_mono (Subgroup.commutator_le_of_le inf_le_left inf_le_left) inf_le_left
  have hi : T.map (Pi.evalMonoidHom G i) = ⁅commutator (G i), (⊤ : Subgroup (G i))⁆ := by
    unfold T
    rw [Subgroup.map_commutator, Subgroup.map_commutator,
      omit_other S h i j hj, omit_other S h i k hk, omit_other S h i l hl, commutator_def]
  have ha (a : Fin 4) (hai : a ≠ i) : T.map (Pi.evalMonoidHom G a) = ⊥ := by
    unfold T
    rw [Subgroup.map_commutator, Subgroup.map_commutator]
    rcases hall a hai with rfl | rfl | rfl <;> simp only [omit_self,
      Subgroup.commutator_bot_right, Subgroup.commutator_bot_left]
  rintro _ ⟨x, hx, rfl⟩
  rw [← hi] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have he : MonoidHom.mulSingle G i (Pi.evalMonoidHom G i y) = y := by
    funext a
    rw [MonoidHom.mulSingle_apply]
    by_cases hai : a = i
    · subst a
      exact Pi.mulSingle_eq_same _ _
    · rw [Pi.mulSingle_eq_of_ne hai]
      exact (MonoidHom.mem_ker.mp ((Subgroup.map_eq_bot_iff _).mp (ha a hai) hy)).symm
  rw [he]
  exact ht hy

theorem third_pi_le (h : PairFull S) :
    Subgroup.pi Set.univ (fun i ↦ ⁅commutator (G i), (⊤ : Subgroup (G i))⁆) ≤ ⁅S, S⁆ :=
  Subgroup.pi_le_iff.mpr (third_single S h)

theorem third_le (h : PairFull S) :
    ⁅commutator (∀ i, G i), (⊤ : Subgroup (∀ i, G i))⁆ ≤ ⁅S, S⁆ := by
  have htop : (⊤ : Subgroup (∀ i, G i)) = Subgroup.pi Set.univ (fun i ↦ (⊤ : Subgroup (G i))) :=
    (Subgroup.pi_top _).symm
  rw [commutator_def, htop]
  exact (Subgroup.commutator_mono_left (Subgroup.commutator_pi_pi_le _ _)).trans
    ((Subgroup.commutator_pi_pi_le _ _).trans (third_pi_le S h))

end Four.BinaryGroup
