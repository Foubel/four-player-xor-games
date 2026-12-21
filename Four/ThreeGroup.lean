import Four.ThreeGroupCentral

/-! Simultaneous lifting of three kernels from the abelianization. -/

namespace Four
variable {G : Type} [Group G] (K L M : Subgroup G)

lemma KernelSplit.top : KernelSplit K ⊤ := by
  intro T _ _
  refine ⟨1, ?_, ?_⟩
  · intro x _
    exact MonoidHom.mem_ker.mpr rfl
  · intro x
    exact ⟨T.one_mem, Subgroup.mem_sup_right (Subgroup.mem_top _)⟩

variable [K.Normal] [L.Normal] [M.Normal]

/-- Adjustment by a commutator in both of the previous kernels. -/
lemma ThreeGroup.adjust (h : K ⊔ L ⊔ M = ⊤)
    (hKL : KernelSplit K L) (hKM : KernelSplit K M) :
    ((L ⊓ M) ⊔ commutator G) ⊓ (K ⊔ commutator G) ≤
      (L ⊓ M ⊓ K) ⊔ commutator G := by
  rintro x ⟨hx, hx'⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
  have hy' := ((K ⊔ commutator G).mul_mem_cancel_right (Subgroup.mem_sup_right hz)).mp hx'
  obtain ⟨k, hk, w, hw, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hy'
  have hl : w ∈ K ⊔ L :=
    ((K ⊔ L).mul_mem_cancel_left (Subgroup.mem_sup_left hk)).mp (Subgroup.mem_sup_right hy.1)
  have hm : w ∈ K ⊔ M :=
    ((K ⊔ M).mul_mem_cancel_left (Subgroup.mem_sup_left hk)).mp (Subgroup.mem_sup_right hy.2)
  have hy'' : k * w ∈ K ⊔ ⁅L, M⁆ :=
    (K ⊔ ⁅L, M⁆).mul_mem (Subgroup.mem_sup_left hk) (derived_mem K L M h hKL hKM hw hl hm)
  obtain ⟨j, hj, c, hc, he⟩ := Subgroup.mem_sup_of_normal_left.mp hy''
  rw [← he] at hy ⊢
  have hj' := ((L ⊓ M).mul_mem_cancel_right (Subgroup.commutator_le_inf L M hc)).mp hy
  have hd : ⁅L, M⁆ ≤ commutator G := Subgroup.commutator_mono le_top le_top
  rw [mul_assoc]
  exact Subgroup.mul_mem_sup ⟨hj', hj⟩ ((commutator G).mul_mem (hd hc) hz)

/-- For three generating normal subgroups with pairwise splittings, the image of
their intersection in the abelianization is the intersection of their images. -/
theorem three_kernel (h : K ⊔ L ⊔ M = ⊤)
    (hKL : KernelSplit K L) (hKM : KernelSplit K M) (hLM : KernelSplit L M) :
    (K ⊔ commutator G) ⊓ (L ⊔ commutator G) ⊓ (M ⊔ commutator G) ≤
      (K ⊓ L ⊓ M) ⊔ commutator G := by
  have h₂ := ThreeGroup.adjust L K ⊤ (sup_top_eq _) hKL.symm (KernelSplit.top L)
  rw [inf_top_eq] at h₂
  exact (inf_le_inf h₂ le_rfl).trans
    (ThreeGroup.adjust M K L (by rw [sup_comm M K, sup_right_comm]; exact h) hKM.symm hLM.symm)

end Four
