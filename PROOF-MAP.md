# Manuscript and Lean declarations

The local namespace is `Four`. The table omits this prefix. The upstream results `torsion_PFR` and `BSG_self'` are at the root. Start with [XORGame.lean](Four/XORGame.lean), [Base.lean](Four/Base.lean), [QuantumDef.lean](Four/QuantumDef.lean) and [Targets.lean](Four/Targets.lean). See [Checks.lean](Checks.lean) for the complete list of checked declarations.

| English paper | Lean entry points | Mathematical content |
|---|---|---|
| Section 1 and Theorem 10 | `XOR.threshold`, `XOR.four`, `XOR.not_three`, `XOR.Solvable.mono` | Exact equivalence for every fixed positive player count, including arbitrary finite alphabets and joint laws |
| Section 1, bit semantics | `XOR.Game.classValues_success`, `XOR.Game.bias_success`, `XOR.xorBits_sign` | Boolean XOR of the replies and twice the success probability minus one |
| Section 1, law on tuples | `XOR.joint_sum`, `XOR.payoff_eq`, `XOR.classical_eq`, `XOR.entangled_eq` | Pushforward preserves the attainable payoffs and both signed suprema |
| Section 1, dummy players | `XOR.Game.classValues_pad`, `XOR.Game.entValues_subset`, `XOR.Game.pad_perfect`, `XOR.Solvable.succ` | Classical equality and quantum extension suffice for padding |
| Theorem 10, joint law on tuples | `XOR.triple_corr`, `XOR.Game.approx_three`, `XOR.Game.three_classical` | Reindex the three Hilbert spaces, approximate the supremum, then round |
| Theorem 1 | `theorem_one`, `separation`, `question_1_1` | All existential witnesses together, signed suprema and the limit for one sequence |
| Section 1, input distribution | `PairBij.uniform`, `PairBij.independence`, `classical_max`, `shared_randomness` | Uniform hidden pair, uniform independent question pairs and deterministic maximum |
| Proposition 3 | `Layers.proposition_two`, `Layers.form_perfect`, `Layers.invertible`, `Layers.commutator_bound` | Perfection, invertibility and a strict bound for every additive endomorphism with the specified skew equation |
| Lemma 4 | `MatrixAvoid.exists_avoiding_field`, `MatrixAvoid.adjoint_admissible`, `MatrixAvoid.exists_triple_adjoint` | Arbitrary finite field first, then adjoint in characteristic two |
| Section 2, integral matrices | `exists_avoiding`, `coeff_exists`, `Layers.card_A`, `Layers.order_A`, `Layers.exp_A` | Binary specialization, existence of coefficients, size and exact exponent |
| Section 2, order-three action | `Layers.T_pow_4096`, `Layers.T_iterate_4096`, `Layers.Z_order` | Both the endomorphism-ring identity and its pointwise version |
| Section 2, contraction | `contract_bound_two`, `Layers.obstruction_exists`, `Obstruction.adjoint` | Eliminate the rotation, isolate each binary edge and bound its rank by twice the logarithmic image size |
| Lemma 5 | `polar_exists`, `split_exists`, `Obstruction.lift` | Integrate symmetric forms and realize the prescribed alternating forms |
| Section 3, perfect play | `quantum_perfect_ext`, `qLocal_card`, `Quantum.born_nonneg`, `Quantum.born_total`, `Quantum.born_signed`, `Quantum.born_exact` | Born probabilities, exact signs, zero parity bias off support |
| Section 3, quantum optimum | `Entangled.norm_preserved`, `entangledBias_le_one`, `Perfect.entangled_eq_one` | The supremum over finite local bases is attained and equals one |
| Lemma 6 | `Lift.row_bound`, `gauss_exp`, `Lift.phase_bound`, `realization` | The two cross restrictions and the quadratic bound for the same game |
| Theorem 7 | `inverse_paper`, `polynomial_U3_all`, `InverseAll.moment`, `InverseAll.norm` | Explicit eighth-moment threshold and the corresponding norm statement at every fixed exponent |
| Section 4, Fourier and covering | `u3_real_nonneg`, `u3_energy_strong`, `energy_coset`, `BSG_self'`, `torsion_PFR` | Counting measure in the dual, probability on the group, exact energy normalization and a translate of a subgroup |
| Section 4, radical | `SharpRadical.transform_sq`, `SharpRadical.transform_bound`, `SharpRadical.row_lower`, `SharpRadical.row_bound`, `radical_bound_sharp` | The sharp exponent two by a finite character calculation |
| Lemma 8, integration | `bounded_complement_all`, `integrate_radical` | Direct summand inside the projection, lift independence and recovery of a global phase |
| Lemma 9 and replacement | `cs_u3`, `four_quad_replace_gain`, `four_quad_replace` | Three independent directions, four successive conditional replacements |
| Section 5, asymptotics | `qualitative_of_threshold`, `qualitative_U3`, `qualitative` | The first entry is an implication. The other two close it within the project |
| Section 5, rate | `rate_numbers`, `effective_rate`, `quadratic_decay`, `strict_bias_of_quad`, `exponential_family`, `quantitative` | An explicit large-size rate and an existential rate covering all sizes |
| Corollary 2 | `corollary_two`, `communication`, `expected_communication` | All communication conclusions for one family |
| Section 5, quantum protocols | `PerfectExt.three_bits`, `PerfectExt.six_bits`, `PerfectExt.tensor_six_bits`, `TwoCopies.born_pair`, `TwoCopies.tree_spec`, `Instance.twenty_seven_bits` | Private trit, independent copies, tensor realization, two character tests |
| Section 5, classical cost | `Blackboard.Mix.promise_bits`, `Blackboard.Mix.total_bits`, `Instance.expected_classical`, `Instance.promise_upper`, `Instance.total_upper` | Binary trees with private output and arbitrary random tapes, promise mean cost and deterministic upper bounds |
| Section 5, dimension | `dimension_bound`, `dimension_mixture`, `dimension_log`, `dimension_log_mixture` | Product of local dimensions, pure and mixed strategies |
| Theorem 10 | `three_kernel`, `ThreeFree.three_kernel`, `Three.Approx.phase`, `Three.SupOne.classical`, `Three.Contractions.POVMSupOne.classical` | Group proof and rounding, including arbitrary commuting binary effects |
| Theorem 10, signed bias | `Three.Tensor.mean_win`, `Three.Tensor.SupOne.commuting`, `Three.Tensor.classicalBias_ge_half`, `Three.Tensor.no_separation` | Passage from a finite tensor supremum, zero-weight clauses allowed, and varying games |
| Theorem 10, padding | `Three.SupOneOne.perfect`, `Three.SupOneTwo.perfect` | One and two active players are classically perfect on the positive support |
| Proposition 11 and Lemma 12 | `binary_reduce`, `BinaryGroup.h19_eq`, `binary_lattice`, `binary_ordered`, `binary_povm_classical` | Complete linear support, all pair projections onto, equality of ordered and marginal lattices and bias at least 1/4 |
| Section 7, strict inclusion | `Lift.word`, `Lift.no_local_sum`, `Lift.lattice_lt` | Strictness for the constructed coefficients |
| Section 8, exact test | `Certificate.dual_columns`, `Certificate.dual_rhs`, `Certificate.form_span`, `Certificate.no_solution`, `Certificate.no_endomorphism`, `Certificate.control`, `Certificate.control_endomorphism` | The 136 columns, right side, endomorphism weights and identity control |

## How to read the graphs

The optional clean build in the README generates these files.

`runs/independent/dependencies.tsv` is the topological module list with direct imports. `runs/independent/terms.tsv.gz` lists the actual constants reached from all roots. Each row has a name, defining module, kind and zero or more tab-separated direct references in the Lean environment. An inductive declaration can refer to its constructors. The module graph is acyclic. The term index is a reference graph, not an ordering of kernel declarations. `runs/independent/routes.tsv` gives the number of constants per root and the next named roots reached on each path. Counts are not additive because of shared dependencies. They measure neither the length nor the novelty of a proof. `runs/independent/checks.log` gives the exact statements and selected definitions.

`Four.XOR.threshold` combines `Four.XOR.four` with `Four.XOR.not_three` by monotonicity. The positive branch uses the construction through `Four.question_1_1`. The negative branch invokes the three-party calculation via `Four.XOR.Game.three_classical`. `Four.XOR.Game.classValues_success` independently checks the Boolean success interpretation of the classical definition.

The named theorem `Four.qualitative_of_threshold` has no reference to either external combinatorics package. Its hypothesis is proved by `Four.qualitative_U3`. Thus `Four.qualitative` and `Four.question_1_1` do use both packages. The latter is assembled from `Four.separation`, which bundles several stronger properties. The separation theorem does not assume minimality, the binary-support proposition or the finite certificate. For the algebra and perfect strategy read `Four.Layers.proposition_two` and `Four.realization`. Neither needs PFR or AddCombi.

### Conventions for outcomes

`XOR.toSign` sends the Boolean answer bit `true` to −1, so ordinary Boolean XOR represents multiplication of signs. In the measurement modules `Quantum.bitSign` indexes the *positive projector* by `true`, and a binary effect pair is read as its positive effect minus its negative one. Converting a projector label to an answer bit therefore takes its Boolean negation. This is a local relabeling, with no change to the signed observable. In particular every product of four signs also agrees if all four labels are reversed together. For three players one must use the relabeling when reading the effects as XOR bits. The three-player transport uses the signed matrices directly. The equivalence of the two entangled payoffs at four players is `Four.XOR.entangled_eq`.

### Numerical conventions

`u3 f` denotes the real part of the eighth moment. `u3_real_nonneg` checks reality and nonnegativity. The variables for inverse exponents and the arithmetical cutoff are naturals, and exponential bias decay uses real powers. Inequalities of the form `2 ^ d < (Nat.card image) ^ 96` encode base-two log-image growth without taking any logarithm of zero. The formal certificate over `ZMod 1024` treats the two row orders of a form and the target row order of an endomorphism separately.
