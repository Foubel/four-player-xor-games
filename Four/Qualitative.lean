import Four.Realization
import Four.DecayThreshold
import Four.Inverse

/-! The qualitative implication uses only a group-uniform inverse threshold.
The separate last line supplies that threshold from a proved theorem. -/
noncomputable section
namespace Four
open scoped BigOperators Classical

theorem qualitative_of_threshold (hInv : UniformInverseU3) : Qualitative := by
  intro ε hε
  obtain ⟨η,hη,h⟩ := qualitative_decay_of_uniform hInv ε hε
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt ((-384 * Real.log η) / Real.log 2)
  refine ⟨n,?_⟩
  intro d hd hpos hev
  obtain ⟨G, _, Q, hQ, htest, hα⟩ := realization d hpos hev
  refine ⟨G,hα _ (h G.A G.kills G.pairs hQ ?_)⟩
  intro R hR
  apply lt_trans (htest R hR)
  have he := (div_lt_iff₀ ht).mp (hn.trans_le (Nat.cast_le.mpr hd))
  rw [Real.rpow_lt_iff_lt_log (by norm_num) hη]
  linarith

theorem qualitative : Qualitative := qualitative_of_threshold qualitative_U3

end Four
