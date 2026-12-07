# VerifiedIdent Theorem Catalog

This catalog maps standard concepts in causal partial identification, probabilistic coupling, and hidden-state system identifiability to their verified Lean 4 declarations. Every module compiles under Lean `4.19.0` with `-DwarningAsError=true` and passes kernel axiom auditing strictly within `propext`, `Classical.choice`, and `Quot.sound` (3,363 audited project declarations across 184 modules).

---

## 1. `VerifiedIdent.CausalBounds` — Partial Identification, Mediation & Calibration

Import `VerifiedIdent.CausalBounds` to load all 18 seed modules (30 modules in transitive closure, 2,142 LOC; zero dependence on `SourceState`, `Hierarchy`, `Generator`, or `Time`).

| Topic | Module | Key Verified Declarations | Mathematical Scope |
| --- | --- | --- | --- |
| Two-stage mediation bounds | `VerifiedIdent/Causality/TwoStageFeedback.lean` | `compose_gap_eq_expectation`, `riskGap_bounds` | Exact Fréchet–Hoeffding-style sharp bounds on end-to-end risk gap from two binary stages. |
| Sharpness witnesses | `VerifiedIdent/Causality/TwoStageFeedbackSharpness.lean` | `exists_exact_arm_rates` | Constructive attainability of every rate pair within the two-stage bounds. |
| Proxy misclassification calibration (Rogan–Gladen) | `VerifiedIdent/Causality/FeedbackProxyCalibration.lean` | `proxy_true_eq_affine`, `recover_true_rate`, `proxy_true_bounds`, `recover_true_gap`, `proxy_true_eq_of_zero_slope` | Affine recovery of true prevalence and risk gap from sensitivity/specificity; zero-slope non-identifiability boundary. |
| Bypass & structural-gap robust interval | `VerifiedIdent/Causality/FeedbackRobustInterval.lean` | `robust_interval_iff`, `robust_interval_realizable_iff` | Exact feasible end-to-end interval under bounded direct-bypass deviation and structural shift. |
| Matched-playback two-round feedback | `VerifiedIdent/Causality/MatchedFeedback.lean` | `matched_marginals`, `matched_both_true_sub`, `matched_joint_eq_iff`, `common_cause_joint_eq_self`, `forced_feedback_vs_common_cause` | Separating active feedback from common-cause confounding via matched playback and forced-input interventions. |
| Joint mediator exclusion bounds | `VerifiedIdent/Causality/JointExclusionBounds.lean` | `joint_arm_cells_le_one_add_exclusion_violation`, `abs_outlet_gap_le_exceptional` | Sharp lower bounds on exclusion-violating mass from joint `(mediator, outcome)` arm tables. |
| Multi-arm (three-arm) exclusion | `VerifiedIdent/Causality/ThreeArmExclusion.lean` | `three_arm_event_sum_le_two_add_violation` | Three-arm inequality exposing global exclusion conflicts missed by pairwise checks. |
| Mediator coarsening & refinement | `VerifiedIdent/Causality/RefinedMediator.lean` | `refined_violation_le_coarse`, `tagged_mediator_violation_eq_zero` | Quantifying spurious exclusion violations induced by coarse mediator aggregation. |
| History coupling & recording budgets | `VerifiedIdent/Causality/HistoryCouplingBudget.lean`, `HistoryRecordingBudget.lean` | `abs_rate_gap_le_history_budget`, `abs_true_gap_le_reported_gap` | Worst-case output gap under unaligned history couplings and bounded timing/sensor recording error. |
| Paired outcome noise & crossover carryover | `VerifiedIdent/Causality/PairedOutcomeNoise.lean`, `CrossoverCarryover.lean` | `independent_disagreement_le`, `abs_balanced_contrast_error_le` | Separating outcome-noise disagreement from mean shift; balanced-crossover carryover error bound. |
| Ordinary-channel transcript overlap & response bounds | `VerifiedIdent/Causality/TranscriptOverlapBudget.lean`, `CleanTranscriptResponse.lean`, `TranscriptResponseRange.lean` | `abs_rate_gap_le_transcript_overlap`, `common_clean_response_iff`, `abs_rate_gap_le_response_width` | Total-variation overlap budgets, cross-product condition for shared Bernoulli response, and response-width scaling. |
| Audited reset overlap | `VerifiedIdent/Causality/AuditedResetOverlap.lean` | `total_variation_le_audited_overlap` | Transition-row contraction certificate from independently audited reset subrows. |
| Monotone & interval input identification | `VerifiedIdent/Causality/MonotoneInputIdentification.lean`, `IntervalInputIdentification.lean` | `consistent_iff_exists_compatible`, `lower_compatible`, `upper_compatible`, `intervalInputLower_compatible`, `intervalInputUpper_compatible` | Exact sharp envelope for partially observed monotone Boolean or interval-valued probability tables on arbitrary preorders. |

---

## 2. `VerifiedIdent.ProbabilisticCoupling` — Markov Kernels, Projective Limits & Bayes Risk

Import `VerifiedIdent.ProbabilisticCoupling` to load all 17 seed modules (55 modules in transitive closure, 4,853 LOC).

| Topic | Module | Key Verified Declarations | Mathematical Scope |
| --- | --- | --- | --- |
| Finite observation coupling | `VerifiedIdent/Branching/ObservationCoupling.lean` | `exists_observation_coupling_iff_reading_probabilities_agree`, `exists_observation_coupling_iff_pushforward_eq` | Necessary and sufficient pushforward agreement for coupling two finite marginals on a shared readout. |
| Controlled Markov-kernel coupling | `VerifiedIdent/Branching/ControlledObservationCoupling.lean` | `exists_controlled_observation_coupling_iff`, `trace_probability_eq_of_transition_projection` | Row-wise coupling of controlled Markov transitions preserving exact finite-horizon local traces. |
| Projective initial laws & trajectories | `VerifiedIdent/Branching/ProjectiveInitialLaw.lean`, `ProjectiveTransition.lean`, `ProjectiveTrajectory.lean` | `globalTransition_marginal`, `globalTransition_unique`, `globalTrajectory_projection`, `exists_common_trajectory` | Kolmogorov-style construction of a unique common initial law and global trajectory Markov kernel realizing compatible multi-scale local dynamics. |
| Countable & infinite traces | `VerifiedIdent/Branching/CountableTrace.lean`, `InfiniteTrace.lean` | `same_next_reading_iff_projected_traces`, `path_laws_eq_iff_prefix_laws_eq`, `exists_unique_observed_trajectory_law` | Equivalence of finite-prefix laws and full measurable path laws on discrete-time processes. |
| Compact snapshot realizability | `VerifiedIdent/Branching/SnapshotCompactness.lean` | `dated_snapshot_attainable_iff_finite_on_compact`, `dated_snapshot_attainable_iff_finite_on_compact_of_continuous` | Compactness criterion lifting finite-subset snapshot consistency to global source realizability. |
| Joint-record graph identifiability | `VerifiedIdent/Branching/JointRecordIdentifiability.lean`, `JointRecordForest.lean` | `eq_weights_of_leafPeelable`, `leafPeelable_iff_isAcyclic`, `identifiesJoint_iff_isAcyclic`, `disjoint_laws_of_cycle` | Exact graph-theoretic characterization: marginals + observed pair probabilities identify a joint law iff the unobserved support graph is acyclic (a forest). |
| Finite-sample discrimination | `VerifiedIdent/Branching/ObservationDiscrimination.lean` | `observed_laws_eq_iff_event_probabilities_agree`, `event_midpoint_error_bounds`, `randomized_errors_sum_one_of_equal_observed_laws` | Finite-sample error bounds for distinct laws and impossibility (`α + β = 1`) for indistinguishable laws. |
| Bayes decision risk & channel contraction | `VerifiedIdent/Branching/ObservationBayesRisk.lean`, `ObservationBayesRiskCoarsening.lean`, `ObservationBayesRiskChannel.lean`, `ObservationChannelContraction.lean` | `optimal_likelihood_decision_error_eq`, `optimal_likelihood_decision_error_le_pushforward`, `total_variation_sub_mixture_eq_channel_excess`, `row_total_variation_le_channel_contraction_coefficient`, `channel_contraction_coefficient_attained` | Exact Bayes risk `(1 - TV)/2`, data-processing loss decomposition, and Dobrushin channel contraction coefficient attainment. |
| Conditional entropy & Brier risk | `VerifiedIdent/Entropy/Categorical.lean`, `ConditionalBrier.lean` | `categorical_refinement`, `positiveMass_le_cellMass` | Monotonicity and equality characterization of conditional Shannon entropy and conditional Brier score under refinement. |

---

## 3. `VerifiedIdent.SystemIdentifiability` — Automata, Horizon Rank & Refinement Deciders

Import `VerifiedIdent.SystemIdentifiability` to load all 14 seed modules (62 modules in transitive closure, 4,402 LOC).

| Topic | Module | Key Verified Declarations | Mathematical Scope |
| --- | --- | --- | --- |
| Minimal finite autonomous realization | `VerifiedIdent/Causality/AutonomousTrace.lean` | `finite_autonomous_realization_iff`, `canonical_autonomous_realizes`, `suffix_card_le_state_card` | Nerode-suffix characterization of finite-state deterministic autonomous realization and exact minimal state lower bound. |
| Finite-history horizon rank bound | `VerifiedIdent/Causality/FiniteHistoryRank.lean` | `horizon_matrix_rank_le` | Matrix factorization rank bound on multi-horizon observation tables by hidden-state cardinality. |
| Binary homogeneous horizon roots & shared readout | `VerifiedIdent/Causality/BinaryHorizonRoot.lean`, `BinaryHorizonReadout.lean` | `binary_square_root_iff`, `first_contrast_sq_eq_detector_mul_second_contrast`, `mixed_preparation_two_horizon_forms` | Necessary and sufficient condition for a 2-step binary stochastic kernel to admit a homogeneous Markov square root, including shared noisy readout and mixed preparations. |
| Pairwise vs. shared synchronizing reunion | `VerifiedIdent/Branching/SharedReunion.lean` | `pairwise_reunion_iff_shared_reunion` | Equivalence of pairwise mergeability and existence of a global synchronizing word on finite state spaces. |
| Verified refinement & equivalence decision procedures | `VerifiedIdent/Hierarchy/FiniteDistinguisher.lean`, `RelationalDecision.lean`, `RelationalLimit.lean`, `VerifiedIdent/Branching/ProbabilityDecision.lean`, `FluxProbabilityDecision.lean` | `find_difference_none_iff_response_eq`, `check_branching_equivalence_correct`, `all_relational_rounds_iff_branching_of_finite_successors`, `check_probability_equivalence_correct`, `check_flux_probability_equivalence_correct` | Sound and complete computable deciders for deterministic distinguishability, relational bisimulation, Markov lumping, and flux-preserving probabilistic refinement. |
| Finite return stability & binary mixture identification | `VerifiedIdent/Causality/FiniteReturnStability.lean`, `BinaryWordIdentification.lean`, `BinaryBiasIdentification.lean`, `UniformBinaryIdentification.lean` | `finite_return_total_variation_inverse_bound_iff`, `binary_word_return_injective_iff`, `binary_word_return_identifies_bias_prior_iff`, `uniform_binary_bias_identification_iff` | Stability constants for prior recovery through finite channels and sharp moment/word identifiability bounds for binary mixtures. |

---

## 4. Worked Examples & Counterexamples (`Examples/`)

68 self-contained modules under `Examples/` provide concrete non-vacuous witnesses and boundary counterexamples (removing hypotheses to show sharpness), including:
- `Examples/AutonomousTrace.lean` — saturating clock attaining the minimal autonomous state bound.
- `Examples/JointExclusionBounds.lean` & `Examples/MatchedFeedback.lean` — concrete mediation exclusion and matched-playback vs. common-cause witnesses.
- `Examples/MonotoneInputIdentification.lean` & `Examples/IntervalInputIdentification.lean` — consistent/inconsistent monotone and interval input tables.
- `Examples/TripleObservationCoupling.lean` — pairwise-compatible binary marginals with no global three-way coupling.
- `Examples/ProjectiveInitialLaw.lean` & `Examples/ProjectiveTrajectory.lean` — concrete multi-scale projective initial laws and trajectories.
- `Examples/SharedReunion.lean` — finite synchronizing witness vs. infinite-state countdown counterexample.
