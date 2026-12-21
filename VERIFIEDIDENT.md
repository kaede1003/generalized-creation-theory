# VerifiedIdent — Reproducible & Citable Specification

**VerifiedIdent** is a de-shelled Lean 4 mathematical library for **causal partial identification**, **probabilistic Markov-kernel coupling**, and **hidden-state system identifiability**, accompanied by three standalone exact-arithmetic Python CLI calculators.

| Attribute | Value |
| --- | --- |
| Library / Lake Package | `VerifiedIdent` (`package verifiedident`) |
| Canonical Repository | <https://github.com/kaede1003/generalized-creation-theory> (default branch `main`) |
| Audited Lean Baseline | Commit `3dd0280fecb23f4f6eb0cb653baa5261cf71af11` (`main`, 2026-12-07) |
| Pinned Toolchain | `leanprover/lean4:v4.19.0` + Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` |
| Compiler & Kernel Audit | `-DwarningAsError=true`; **3,363** declarations audited strictly to `[propext, Classical.choice, Quot.sound]` |
| Verified CI Snapshot | GitHub Actions `Lean CI` run [`47776105723`](https://github.com/kaede1003/generalized-creation-theory/actions/runs/47776105723) (`ubuntu-24.04`, `10m10s`, passed) |
| Scope | `111` core modules (`9,167` LOC; `8,041` non-empty), `3` barrel entrypoints, `68` example modules (`5,570` LOC), `3` Python CLI tools |
| License | [Apache-2.0](LICENSE) (`Copyright 2026 kaede1003`) |
| Citation Metadata | [`CITATION.cff`](CITATION.cff) (CFF 1.2.0; no standalone release tag or DOI yet) |

> **Provenance:** `main` holds the extracted mathematical core without domain-specific narrative or research logs. The historical GCT v1.0 phase is archived on branch **`archive/gct-v1`** and tag **`v1.0-gct-archive`**, containing **342 original Lean modules** (`343` `.lean` files including `lakefile.lean`: `178` in `GCT/`, `162` in `Examples/`, `GCT.lean`, `Examples.lean`), **189 files** under `ResearchLogs/`, `docs/FINAL_CLOSEOUT.md`, and `docs/LEAN_SPINOFF_BLUEPRINT.md`. An unrelated remote branch `work` also exists; cite `main` pinned to a commit SHA.

---

## 1. Library Entrypoints & Dependency Structure

All `111` core modules under `VerifiedIdent/` are covered by the union of three domain barrel modules (`185` total `.lean` files including `lakefile.lean`, `184` importable modules). `VerifiedIdent` has zero imports from `Examples`.

| Barrel Entrypoint | Direct Seeds | Transitive Closure | Exclusive Core | Scope |
| --- | ---: | ---: | ---: | --- |
| [`VerifiedIdent.CausalBounds`](VerifiedIdent/CausalBounds.lean) | 18 | 30 modules (2,142 LOC) | 18 | Two-stage mediation bounds, Rogan–Gladen proxy calibration, exclusion-violation bounds, transcript overlap, audited reset overlap, monotone/interval input identification. |
| [`VerifiedIdent.ProbabilisticCoupling`](VerifiedIdent/ProbabilisticCoupling.lean) | 17 | 55 modules (4,853 LOC) | 28 | Finite & controlled Markov-kernel couplings, projective initial laws/trajectories, Ionescu–Tulcea infinite traces, joint-record forest identifiability, Bayes risk & Dobrushin contraction. |
| [`VerifiedIdent.SystemIdentifiability`](VerifiedIdent/SystemIdentifiability.lean) | 14 | 62 modules (4,402 LOC) | 36 | Minimal finite autonomous trace realization, finite-history horizon rank bounds, binary Markov square roots, pairwise/shared reunion, verified refinement deciders. |

- **Overlap structure**: `CB ∩ PC = 10`, `CB ∩ SI = 9`, `PC ∩ SI = 24`; all three share **7** foundation modules (`ObservationLaw`, `ProbabilisticProjection`, `ProbabilisticFeedback`, `Categorical`, `Expectation`, `Shannon`, `TotalVariation`).
- **Isolation of `CausalBounds`**: imports only `Branching`, `Causality`, and `Entropy` (zero dependence on `SourceState`, `Hierarchy`, `Generator`, or `Time`).
- **Example coverage**: `68` modules under `Examples/` provide concrete witnesses and sharpness counterexamples. Note that **30 of the 111 core modules** are not transitively imported by any module in `Examples/`—including `JointRecordIdentifiability`/`JointRecordForest`, `ObservationBayesRiskChannel`, `ObservationChannelContraction`, `AuditedResetOverlap`, `FeedbackProxyCalibration`, `FeedbackRobustInterval`, `ThreeArmExclusion`, `BinaryHorizonRoot`, `BinaryHorizonReadout`, and `FiniteHistoryRank`.

---

## 2. Selected Verified Theorems

See [`THEOREMS.md`](THEOREMS.md) for the full module-by-module index. Representative theorems verified in Lean 4:

| Domain | Module | Key Declaration(s) | Statement Summary |
| --- | --- | --- | --- |
| Causal | [`TwoStageFeedback.lean`](VerifiedIdent/Causality/TwoStageFeedback.lean) | `compose_gap_eq_expectation`, `riskGap_bounds` | Sharp Fréchet–Hoeffding-style bounds on end-to-end risk gap for composed monotone binary stages. |
| Causal | [`FeedbackProxyCalibration.lean`](VerifiedIdent/Causality/FeedbackProxyCalibration.lean) | `recover_true_rate`, `recover_true_gap`, `proxy_true_eq_of_zero_slope` | Affine Rogan–Gladen recovery of prevalence/gap from sensitivity & specificity; zero-slope non-identifiability boundary. |
| Causal | [`JointExclusionBounds.lean`](VerifiedIdent/Causality/JointExclusionBounds.lean) | `joint_arm_cells_le_one_add_exclusion_violation`, `abs_outlet_gap_le_exceptional` | Pairwise opposite-outcome cell bound and clean-trial marginal gap bound under exclusion violations. |
| Causal | [`ThreeArmExclusion.lean`](VerifiedIdent/Causality/ThreeArmExclusion.lean) | `three_arm_event_sum_le_two_add_violation` | Three-arm inequality exposing exclusion conflicts missed by pairwise checks. |
| Causal | [`TranscriptOverlapBudget.lean`](VerifiedIdent/Causality/TranscriptOverlapBudget.lean) | `abs_rate_gap_le_transcript_overlap` | Total-variation overlap budget with kernel-discrepancy weighting on shared transcript mass. |
| Causal | [`CleanTranscriptResponse.lean`](VerifiedIdent/Causality/CleanTranscriptResponse.lean) | `common_clean_response_iff` | Cross-product iff condition for two nonnegative clean transcript rows to share a Bernoulli response. |
| Coupling | [`JointRecordForest.lean`](VerifiedIdent/Branching/JointRecordForest.lean) | `identifiesJoint_iff_isAcyclic`, `disjoint_laws_of_cycle` | Marginals + observed pair masses identify a finite joint law iff the unobserved support graph is acyclic. |
| Coupling | [`ObservationDiscrimination.lean`](VerifiedIdent/Branching/ObservationDiscrimination.lean) | `event_midpoint_error_bounds`, `randomized_errors_sum_one_of_equal_observed_laws` | Finite-sample Chebyshev midpoint error bounds and impossibility ($\alpha + \beta = 1$) for equal observed laws. |
| Coupling | [`ObservationBayesRisk.lean`](VerifiedIdent/Branching/ObservationBayesRisk.lean) | `optimal_likelihood_decision_error_eq` | Exact equal-prior Bayes decision risk $(1 - \mathrm{TV})/2$ attained by the likelihood-ratio rule. |
| Coupling | [`ObservationChannelContraction.lean`](VerifiedIdent/Branching/ObservationChannelContraction.lean) | `total_variation_mixture_le_contraction`, `channel_contraction_coefficient_isLeast` | Dobrushin contraction coefficient as the least TV contraction factor, attained by point inputs when positive. |
| Identifiability | [`AutonomousTrace.lean`](VerifiedIdent/Causality/AutonomousTrace.lean) | `finite_autonomous_realization_iff`, `suffix_card_le_state_card` | Nerode-suffix characterization of finite-state deterministic autonomous realization and minimal state bound. |
| Identifiability | [`BinaryHorizonRoot.lean`](VerifiedIdent/Causality/BinaryHorizonRoot.lean) | `binary_square_root_iff` | A 2-step binary stochastic kernel $(a, b)$ has a homogeneous Markov square root iff $a + b \le 1$. |
| Identifiability | [`SharedReunion.lean`](VerifiedIdent/Branching/SharedReunion.lean) | `pairwise_reunion_iff_shared_reunion` | On finite state spaces, pairwise mergeability is equivalent to a single global synchronizing word. |

---

## 3. Exact-Arithmetic CLI Calculators & Verification Boundary

Three zero-dependency Python 3 standard-library tools (`fractions.Fraction`, `decimal.Decimal`; tested under Python `3.12`) compute concrete numerical checks:

| Script | Purpose | Reproducible Smoke Check |
| --- | --- | --- |
| [`scripts/check_mediator_exclusion.py`](scripts/check_mediator_exclusion.py) | Exact rational minimum exclusion-violating mass for binary multi-arm `(M, Y)` tables (exact, `--intervals`, `--ambiguous`). | `printf '%s\n' '[["1/2","0","0","1/2"],["0","1/2","1/2","0"],["1/2","0","1/2","0"]]' \| python3 -E scripts/check_mediator_exclusion.py` → `{"minimum_exclusion_violation": "1/2", "clean_type_weights": ["1/2", "0", "0", "0"]}` |
| [`scripts/check_transcript_tv.py`](scripts/check_transcript_tv.py) | Exact min/max total variation and output-gap bounds over two normalized probability boxes with `--exceptions E0 E1`. | `printf '%s\n' '[[["1/2","1/4"],["1/2","1/2"]],[["1/4","1/2"],["1/2","1/2"]]]' \| python3 -E scripts/check_transcript_tv.py --exceptions 1/4 1/4` → `{"minimum_total_variation": "0", "maximum_total_variation": "0", "maximum_output_gap_with_exceptions": "1/2"}` |
| [`scripts/check_autonomous_trace.py`](scripts/check_autonomous_trace.py) | Exact minimal deterministic autonomous lasso `(state count, transient, period)` from finite JSON observation traces. | `printf '%s\n' '[{"actual_input":0,"output":0},{"actual_input":0,"output":0},{"actual_input":0,"output":0},{"actual_input":0,"output":1},{"actual_input":0,"output":1}]' > /tmp/trace.json && python3 -E scripts/check_autonomous_trace.py /tmp/trace.json --max-states 3` → `{"observations": 5, "minimum_states": 4, "transient": 3, "period": 1, "max_states": 3, "compatible": false}` |

**Important verification boundary (do not overclaim when citing):**
- **Not extracted from or formally proved equivalent to Lean**: All three Python CLIs are standalone exact-arithmetic implementations validated by [`tests/test_cli_tools.py`](tests/test_cli_tools.py) (`10` unit tests), not code-extracted from Lean or formally verified.
  - `check_mediator_exclusion.py` solves an exact 4-type polytope LP; the Lean modules (`JointExclusionBounds`, `ThreeArmExclusion`) prove selected inequalities rather than tightness/completeness of the full polytope solver.
  - `check_transcript_tv.py` enumerates all $2^n$ subsets over probability boxes (exponential in cell count $n$), whereas `TranscriptOverlapBudget.lean` proves bounds for point distributions rather than the box-enumeration identity. Note also that `check_transcript_tv.py` omits `parse_constant=reject_nonfinite` in `json.load` (non-finite `NaN` inputs still fail cleanly with exit code 2 via `Fraction`, though with a different error message than the other two scripts).
  - `check_autonomous_trace.py` computes the minimal lasso on a finite prefix, whereas `AutonomousTrace.lean` formalizes infinite traces `Scenario → ℕ → Reading` without proving the finite-prefix lasso bridge theorem.
- **Policy script vs. kernel audit**: [`scripts/check_lean_policy.py`](scripts/check_lean_policy.py) performs a substring scan for `axiom`, `sorry`, `native_decide`, and `admit` (it does not scan `unsafe`, `extern`, or `implemented_by`, though manual inspection of commit `3dd0280` confirms zero occurrences). Mathematical foundation soundness is enforced by the Lean kernel's `collectAxioms` check inside the generated `VerifiedIdentAudit.lean`.
- **Minor naming remnants**: A few comments/parameter names retain lightweight legacy terminology (e.g., `outlet` in `JointExclusionBounds.lean`/`RefinedMediator.lean`, `sensor` in `HistoryRecordingBudget.lean`); they carry no domain narrative and do not affect theorem generality.

---

## 4. Full End-to-End Reproduction

The commands below mirror [`.github/workflows/lean-ci.yml`](.github/workflows/lean-ci.yml) on Linux (`ubuntu-24.04`, `x86_64`). Passing `--root="$AUDIT_DIR"` lets the generated audit script resolve outside the repository root without altering project files.

```bash
# 1. Clone and check out the audited baseline commit
git clone https://github.com/kaede1003/generalized-creation-theory.git
cd generalized-creation-theory
git checkout 3dd0280fecb23f4f6eb0cb653baa5261cf71af11

# 2. Static source policy + emit standalone kernel audit + Python CLI tests
AUDIT_DIR="$(mktemp -d)"
python3 -E scripts/check_lean_policy.py --emit-audit "$AUDIT_DIR/VerifiedIdentAudit.lean"
python3 -E -m unittest discover -s tests -v

# 3. Install pinned elan v4.1.2 (SHA-256 verified) and Lean 4.19.0
curl -fsSL https://github.com/leanprover/elan/releases/download/v4.1.2/elan-x86_64-unknown-linux-gnu.tar.gz -o "$AUDIT_DIR/elan.tar.gz"
echo "f81c2e48c1588d4612cd2c8851947898a45ac8d72748a07dff3a5694f1cf589b  $AUDIT_DIR/elan.tar.gz" | sha256sum -c -
tar -xzf "$AUDIT_DIR/elan.tar.gz" -C "$AUDIT_DIR" elan-init
"$AUDIT_DIR/elan-init" -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install "$(cat lean-toolchain)"

# 4. Fetch prebuilt Mathlib cache (2,410 files; avoids compiling Mathlib from source)
lean --version
lake exe cache get Mathlib.Data.Nat.Basic Mathlib.Analysis.SpecialFunctions.BinaryEntropy \
  Mathlib.Probability.ProbabilityMassFunction.Constructions Mathlib.Probability.Distributions.Geometric \
  Mathlib.Probability.Kernel.IonescuTulcea.Traj
git diff --exit-code -- lake-manifest.json

# 5. Compile all targets (-DwarningAsError=true) and run kernel axiom audit
lake build
lake env lean --root="$AUDIT_DIR" -DwarningAsError=true "$AUDIT_DIR/VerifiedIdentAudit.lean"
git diff --exit-code -- lake-manifest.json
```

**Expected verification signals** (observed in CI run `47776105723`, total wall time `10m10s`):

| Phase | Observed CI Output | Approx. Duration |
| --- | --- | ---: |
| Setup, policy, unit tests, `elan`, Mathlib cache (`2,410` files) | `Lean spelling policy passed: 185 files, 184 modules.` / `Ran 10 tests` / `OK` | `~1m27s` |
| `lake build` | `Build completed successfully.` | `~4m00s` |
| `VerifiedIdentAudit.lean` | `Checked foundations of 3363 project declarations.` | `~4m38s` |

---

## 5. How to Cite

Machine-readable metadata is provided in [`CITATION.cff`](CITATION.cff). Because no standalone `VerifiedIdent` release tag or DOI exists yet, cite a fixed commit SHA (shown below for the audited Lean baseline `3dd0280fecb23f4f6eb0cb653baa5261cf71af11`):

```bibtex
@software{kaede1003_verifiedident_2026,
  author  = {{kaede1003}},
  title   = {VerifiedIdent: Formally Verified Theorems for Causal Partial Identification, Markov-Kernel Coupling, and Hidden-State System Identifiability},
  year    = {2026},
  month   = dec,
  url     = {https://github.com/kaede1003/generalized-creation-theory},
  note    = {Lean 4.19.0 / Mathlib c44e0c8; Apache-2.0. Audited baseline commit 3dd0280fecb23f4f6eb0cb653baa5261cf71af11 (Lean CI run 47776105723).},
  version = {3dd0280}
}
```

**Checklist before permanent archival publication (optional):**
1. Tag a dedicated `VerifiedIdent` release (e.g., `verifiedident-v0.1.0`) and publish a GitHub Release.
2. Archive that release (e.g., via Zenodo) to mint a persistent DOI, and populate `version` and `doi` in `CITATION.cff`.
3. If citing under a personal/institutional name, update the copyright/author entry in `CITATION.cff` (and `LICENSE` if desired) with full name, affiliation, and ORCID.
