import Four

/-! Public claims and critical lemmas. Also used as the list of export roots. -/
#print axioms Four.XOR.threshold
#print axioms Four.question_1_1
#print axioms Four.theorem_one
#print axioms Four.corollary_two
#print axioms Four.separation
#print axioms Four.quantitative
#print axioms Four.qualitative
#print axioms Four.exponential_family
#print axioms Four.qualitative_of_threshold
#print axioms Four.Layers.proposition_two
#print axioms Four.Layers.form_perfect
#print axioms Four.Layers.commutator_bound
#print axioms Four.Layers.obstruction_exists
#print axioms Four.Layers.T_pow_4096
#print axioms Four.Layers.T_iterate_4096
#print axioms Four.Layers.Z_order
#print axioms Four.Layers.invertible
#print axioms Four.Layers.order_A
#print axioms Four.Layers.card_A
#print axioms Four.Layers.exp_A
#print axioms Four.MatrixAvoid.exists_avoiding_field
#print axioms Four.coeff_exists
#print axioms Four.contract_bound_two
#print axioms Four.contract_bound
#print axioms Four.polar_exists
#print axioms Four.split_exists
#print axioms Four.Obstruction.lift
#print axioms Four.Lift.phase_bound
#print axioms Four.Lift.row_bound
#print axioms Four.gauss_exp
#print axioms Four.realization
#print axioms Four.quantum_perfect
#print axioms Four.quantum_perfect_ext
#print axioms Four.qLocal_card
#print axioms Four.Quantum.born_nonneg
#print axioms Four.Quantum.born_total
#print axioms Four.Quantum.born_signed
#print axioms Four.Quantum.born_exact
#print axioms Four.Entangled.norm_preserved
#print axioms Four.entangledBias_le_one
#print axioms Four.Perfect.entangled_eq_one
#print axioms Four.BiasBound.classical
#print axioms Four.u3_energy_strong
#print axioms Four.energy_coset
#print axioms Four.bsgExponent_eq
#print axioms Four.radical_bound
#print axioms Four.bounded_complement_all
#print axioms Four.integrate_radical
#print axioms Four.InverseAll.at_ten
#print axioms Four.InverseAll.norm
#print axioms Four.polynomial_U3_all
#print axioms Four.polynomial_U3
#print axioms Four.qualitative_U3
#print axioms Four.cs_u3
#print axioms Four.four_quad_replace
#print axioms Four.four_quad_replace_gain
#print axioms Four.strict_bias_of_quad
#print axioms Four.quadratic_decay
#print axioms Four.three_kernel
#print axioms Four.ThreeFree.three_kernel
#print axioms Four.Three.Approx.phase
#print axioms Four.Three.SupOne.classical
#print axioms Four.Three.Contractions.SupOne.classical
#print axioms Four.Three.Contractions.BinaryPOVM.contractive
#print axioms Four.Three.Contractions.BinaryPOVM.win_eq
#print axioms Four.Three.Contractions.POVMSupOne.classical
#print axioms Four.Three.SupOneTwo.classical
#print axioms Four.Three.SupOneOne.classical
#print axioms Four.Three.SupOneTwo.perfect
#print axioms Four.Three.SupOneOne.perfect
#print axioms Four.BinaryGroup.h19_eq
#print axioms Four.binary_lattice
#print axioms Four.binary_ordered
#print axioms Four.binary_classical
#print axioms Four.BinaryQuantum.Approx.phase
#print axioms Four.Lift.lattice_lt
#print axioms Four.Lift.no_local_sum
#print axioms Four.binary_reduce
#print axioms Four.communication
#print axioms Four.PerfectExt.three_bits
#print axioms Four.PerfectExt.six_bits
#print axioms Four.Perfect.twenty_seven_bits
#print axioms Four.Instance.twenty_seven_bits
#print axioms Four.Instance.promise_upper
#print axioms Four.Instance.total_upper
#print axioms Four.Blackboard.Mix.promise_bits
#print axioms Four.Blackboard.Mix.total_bits
#print axioms Four.TwoCopies.local_projective
#print axioms Four.TwoCopies.joint_projective
#print axioms Four.TwoCopies.normalized
#print axioms Four.TwoCopies.born_pair
#print axioms Four.TwoCopies.tree_spec
#print axioms Four.TwoCopies.error_eq
#print axioms Four.PerfectExt.tensor_six_bits
#print axioms Four.dimension_bound
#print axioms Four.dimension_mixture
#print axioms Four.dimension_average
#print axioms Four.dimension_log
#print axioms Four.dimension_log_mixture
#print axioms torsion_PFR
#print axioms BSG_self'
#print axioms Four.expected_communication
#print axioms Four.Instance.expected_classical
#print axioms Four.Blackboard.expected_promise_bits
#print axioms Four.Blackboard.expected_total_bits
#print axioms Four.Blackboard.bounded_promise_bits
#print axioms Four.Blackboard.bounded_total_bits
#print axioms Four.Blackboard.expected_prefix_bits
#print axioms Four.Blackboard.expected_prefix_total_bits
#print axioms Four.Blackboard.expected_bias_bits
#print axioms Four.Blackboard.weighted_bound
#print axioms Four.InverseAll.moment
#print axioms Four.InverseAll.loss
#print axioms Four.Certificate.column_count
#print axioms Four.Certificate.dual_columns
#print axioms Four.Certificate.dual_rhs
#print axioms Four.Certificate.form_span
#print axioms Four.Certificate.contradiction
#print axioms Four.Certificate.no_solution
#print axioms Four.Certificate.T_preserves
#print axioms Four.Certificate.preserves_iff
#print axioms Four.Certificate.commutes_iff
#print axioms Four.Certificate.no_endomorphism
#print axioms Four.Certificate.control
#print axioms Four.Certificate.control_endomorphism
#print axioms Four.exists_avoiding
#print axioms Four.Lift.word
#print axioms Four.BinaryQuantum.SupOne.approx
#print axioms Four.Obstruction.adjoint
#print axioms Four.binary_contractions_classical
#print axioms Four.binary_povm_classical
#print axioms Four.BinaryPOVM.win_eq
#print axioms Four.BinaryPOVM.Approx.phase
#print axioms Four.radical_bound_sharp
#print axioms Four.SharpRadical.row_lower
#print axioms Four.SharpRadical.row_bound
#print axioms Four.SharpRadical.transform_sq
#print axioms Four.SharpRadical.transform_bound
#print axioms Four.rate_numbers
#print axioms Four.inverse_paper
#print axioms Four.effective_rate
#print axioms Four.invExponent_eq
#print axioms Four.Lift.lattice_strict
#print axioms Four.MatrixAvoid.adjoint_admissible
#print axioms Four.MatrixAvoid.exists_triple_adjoint
#print axioms Four.PairBij.uniform
#print axioms Four.PairBij.independence
#print axioms Four.classicalValues_eq_range
#print axioms Four.classical_max
#print axioms Four.shared_randomness
#print axioms Four.u3_real_nonneg
#print axioms Four.Three.Tensor.value_le_one
#print axioms Four.Three.Tensor.mean_win
#print axioms Four.Three.Tensor.SupOne.commuting
#print axioms Four.Three.Tensor.SupOne.classical
#print axioms Four.Three.Tensor.classicalBias_ge_half
#print axioms Four.Three.Tensor.no_separation
#print axioms Four.XOR.four
#print axioms Four.XOR.not_three
#print axioms Four.XOR.Game.three_classical
#print axioms Four.XOR.Game.approx_three
#print axioms Four.XOR.triple_corr
#print axioms Four.XOR.entangled_eq
#print axioms Four.XOR.classical_eq
#print axioms Four.XOR.payoff_eq
#print axioms Four.XOR.joint_sum
#print axioms Four.XOR.Solvable.mono
#print axioms Four.XOR.Solvable.succ
#print axioms Four.XOR.Game.pad_perfect
#print axioms Four.XOR.Game.entValues_subset
#print axioms Four.XOR.Game.classValues_pad
#print axioms Four.XOR.extend_corr
#print axioms Four.XOR.Game.classValues_success
#print axioms Four.XOR.Game.bias_success
#print axioms Four.XOR.xorBits_sign
#print axioms Four.XOR.Game.entangledBias_le_one
#print axioms Four.XOR.correlation_bound

#check Four.XOR.threshold
#check Four.question_1_1
#check Four.theorem_one
#check Four.corollary_two
#check Four.separation
#check Four.quantitative
#check Four.qualitative
#check Four.exponential_family
#check Four.qualitative_of_threshold
#check Four.Layers.proposition_two
#check Four.Layers.form_perfect
#check Four.Layers.commutator_bound
#check Four.Layers.obstruction_exists
#check Four.Layers.T_pow_4096
#check Four.Layers.T_iterate_4096
#check Four.Layers.Z_order
#check Four.Layers.invertible
#check Four.Layers.order_A
#check Four.Layers.card_A
#check Four.Layers.exp_A
#check Four.MatrixAvoid.exists_avoiding_field
#check Four.coeff_exists
#check Four.contract_bound_two
#check Four.contract_bound
#check Four.polar_exists
#check Four.split_exists
#check Four.Obstruction.lift
#check Four.Lift.phase_bound
#check Four.Lift.row_bound
#check Four.gauss_exp
#check Four.realization
#check Four.quantum_perfect
#check Four.quantum_perfect_ext
#check Four.qLocal_card
#check Four.Quantum.born_nonneg
#check Four.Quantum.born_total
#check Four.Quantum.born_signed
#check Four.Quantum.born_exact
#check Four.Entangled.norm_preserved
#check Four.entangledBias_le_one
#check Four.Perfect.entangled_eq_one
#check Four.BiasBound.classical
#check Four.u3_energy_strong
#check Four.energy_coset
#check Four.bsgExponent_eq
#check Four.radical_bound
#check Four.bounded_complement_all
#check Four.integrate_radical
#check Four.InverseAll.at_ten
#check Four.InverseAll.norm
#check Four.polynomial_U3_all
#check Four.polynomial_U3
#check Four.qualitative_U3
#check Four.cs_u3
#check Four.four_quad_replace
#check Four.four_quad_replace_gain
#check Four.strict_bias_of_quad
#check Four.quadratic_decay
#check Four.three_kernel
#check Four.ThreeFree.three_kernel
#check Four.Three.Approx.phase
#check Four.Three.SupOne.classical
#check Four.Three.Contractions.SupOne.classical
#check Four.Three.Contractions.BinaryPOVM.contractive
#check Four.Three.Contractions.BinaryPOVM.win_eq
#check Four.Three.Contractions.POVMSupOne.classical
#check Four.Three.SupOneTwo.classical
#check Four.Three.SupOneOne.classical
#check Four.Three.SupOneTwo.perfect
#check Four.Three.SupOneOne.perfect
#check Four.BinaryGroup.h19_eq
#check Four.binary_lattice
#check Four.binary_ordered
#check Four.binary_classical
#check Four.BinaryQuantum.Approx.phase
#check Four.Lift.lattice_lt
#check Four.Lift.no_local_sum
#check Four.binary_reduce
#check Four.communication
#check Four.PerfectExt.three_bits
#check Four.PerfectExt.six_bits
#check Four.Perfect.twenty_seven_bits
#check Four.Instance.twenty_seven_bits
#check Four.Instance.promise_upper
#check Four.Instance.total_upper
#check Four.Blackboard.Mix.promise_bits
#check Four.Blackboard.Mix.total_bits
#check Four.TwoCopies.local_projective
#check Four.TwoCopies.joint_projective
#check Four.TwoCopies.normalized
#check Four.TwoCopies.born_pair
#check Four.TwoCopies.tree_spec
#check Four.TwoCopies.error_eq
#check Four.PerfectExt.tensor_six_bits
#check Four.dimension_bound
#check Four.dimension_mixture
#check Four.dimension_average
#check Four.dimension_log
#check Four.dimension_log_mixture
#check torsion_PFR
#check BSG_self'
#check Four.expected_communication
#check Four.Instance.expected_classical
#check Four.Blackboard.expected_promise_bits
#check Four.Blackboard.expected_total_bits
#check Four.Blackboard.bounded_promise_bits
#check Four.Blackboard.bounded_total_bits
#check Four.Blackboard.expected_prefix_bits
#check Four.Blackboard.expected_prefix_total_bits
#check Four.Blackboard.expected_bias_bits
#check Four.Blackboard.weighted_bound
#check Four.InverseAll.moment
#check Four.InverseAll.loss
#check Four.Certificate.column_count
#check Four.Certificate.dual_columns
#check Four.Certificate.dual_rhs
#check Four.Certificate.form_span
#check Four.Certificate.contradiction
#check Four.Certificate.no_solution
#check Four.Certificate.T_preserves
#check Four.Certificate.preserves_iff
#check Four.Certificate.commutes_iff
#check Four.Certificate.no_endomorphism
#check Four.Certificate.control
#check Four.Certificate.control_endomorphism
#check Four.exists_avoiding
#check Four.Lift.word
#check Four.BinaryQuantum.SupOne.approx
#check Four.Obstruction.adjoint
#check Four.binary_contractions_classical
#check Four.binary_povm_classical
#check Four.BinaryPOVM.win_eq
#check Four.BinaryPOVM.Approx.phase
#check Four.radical_bound_sharp
#check Four.SharpRadical.row_lower
#check Four.SharpRadical.row_bound
#check Four.SharpRadical.transform_sq
#check Four.SharpRadical.transform_bound
#check Four.rate_numbers
#check Four.inverse_paper
#check Four.effective_rate
#check Four.invExponent_eq
#check Four.Lift.lattice_strict
#check Four.MatrixAvoid.adjoint_admissible
#check Four.MatrixAvoid.exists_triple_adjoint
#check Four.PairBij.uniform
#check Four.PairBij.independence
#check Four.classicalValues_eq_range
#check Four.classical_max
#check Four.shared_randomness
#check Four.u3_real_nonneg
#check Four.Three.Tensor.value_le_one
#check Four.Three.Tensor.mean_win
#check Four.Three.Tensor.SupOne.commuting
#check Four.Three.Tensor.SupOne.classical
#check Four.Three.Tensor.classicalBias_ge_half
#check Four.Three.Tensor.no_separation
#check Four.XOR.four
#check Four.XOR.not_three
#check Four.XOR.Game.three_classical
#check Four.XOR.Game.approx_three
#check Four.XOR.triple_corr
#check Four.XOR.entangled_eq
#check Four.XOR.classical_eq
#check Four.XOR.payoff_eq
#check Four.XOR.joint_sum
#check Four.XOR.Solvable.mono
#check Four.XOR.Solvable.succ
#check Four.XOR.Game.pad_perfect
#check Four.XOR.Game.entValues_subset
#check Four.XOR.Game.classValues_pad
#check Four.XOR.extend_corr
#check Four.XOR.Game.classValues_success
#check Four.XOR.Game.bias_success
#check Four.XOR.xorBits_sign
#check Four.XOR.Game.entangledBias_le_one
#check Four.XOR.correlation_bound

#print Four.Instance
#print Four.proj
#print Four.Sign
#print Four.PairBij
#print Four.BiasBound
#print Four.QBinary
#print Four.QNormalized
#print Four.Perfect
#print Four.PerfectExt
#print Four.Quantitative
#print Four.Qualitative
#print Four.classicalValues
#print Four.classicalBias
#print Four.Entangled.values
#print Four.entangledBias
#print Four.Separation
#print Four.ThreeBit
#print Four.SixBit
#print Four.TensorSixBit
#print Four.TwentySevenBit
#print Four.ClassicalCost
#print Four.ExpectedClassicalCost
#print Four.u3
#print Four.Quad
#print Four.Obstruction
#print Four.decayCutoff
#print Four.decayRate
#print Four.Certificate.T
#print Four.Certificate.Ω
#print Four.Certificate.dual
#print Four.Certificate.Compatible
#print Four.Certificate.Commutes
#print Four.Three.SupOne
#print Four.Three.Contractions.POVMSupOne
#print Four.BinaryQuantum.SupOne
#print Four.BinaryPOVM.POVMSupOne
#print Four.Three.Tensor.entangledBias
#print Four.Three.Tensor.classicalBias
#print Four.Three.Tensor.values
#print Four.XOR.Game
#print Four.XOR.Game.sign
#print Four.XOR.Game.payoff
#print Four.XOR.Game.classValues
#print Four.XOR.Game.entValues
#print Four.XOR.Game.classicalBias
#print Four.XOR.Game.entangledBias
#print Four.XOR.Game.success
#print Four.XOR.toSign
#print Four.XOR.xorBits
#print Four.XOR.correlation
#print Four.XOR.Solvable
