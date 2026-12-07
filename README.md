# VerifiedIdent

Formally verified Lean 4 theorems for **causal partial identification**, **probabilistic Markov-kernel coupling**, and **hidden-state system identifiability**, paired with exact-arithmetic Python verifiers.

- **Scope**: **111 core Lean modules** (9,167 LOC), **3 domain barrel entrypoints**, **68 worked example/counterexample modules** under `Examples/`, and **3 exact-arithmetic Python CLI tools**.
- **Pinned toolchain**: Lean `4.19.0` + Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
- **Kernel verification**: Compiled cleanly on GitHub Actions CI under `-DwarningAsError=true` with **3,363 project declarations** audited strictly to standard Lean foundations (`propext`, `Classical.choice`, `Quot.sound`), zero unfinished proofs, and zero custom foundations.

See [`THEOREMS.md`](THEOREMS.md) for the complete module-by-module theorem index.

## Library Entrypoints

| Barrel Module | Direct Seed Modules | Transitive Closure | Scope |
| --- | ---: | ---: | --- |
| `VerifiedIdent.CausalBounds` | 18 | 30 modules (2,142 LOC) | Two-stage mediation sharp bounds, Rogan–Gladen proxy misclassification calibration, multi-arm/transcript exclusion bounds, audited reset overlap, monotone/interval input identification. |
| `VerifiedIdent.ProbabilisticCoupling` | 17 | 55 modules (4,853 LOC) | Finite & controlled Markov-kernel couplings, projective initial laws & trajectories, joint-record forest identifiability, finite-sample discrimination, Bayes risk & Dobrushin channel contraction. |
| `VerifiedIdent.SystemIdentifiability` | 14 | 62 modules (4,402 LOC) | Minimal finite autonomous trace realization, finite-history horizon rank bounds, binary Markov square roots, pairwise/shared synchronizing reunion, relational & probabilistic refinement deciders. |

### Lean Quickstart

```lean
import VerifiedIdent.CausalBounds
-- or:
-- import VerifiedIdent.ProbabilisticCoupling
-- import VerifiedIdent.SystemIdentifiability
```

## Exact-Arithmetic CLI Calculators

All calculators use Python standard-library `fractions.Fraction` or `decimal.Decimal` (zero external dependencies):

- `scripts/check_mediator_exclusion.py` — Exact rational minimum exclusion-violating mass for binary multi-arm `(M, Y)` tables (supports exact rows, `--intervals`, and `--ambiguous` mediator labels):
  ```bash
  printf '%s\n' '[["1/2","0","0","1/2"],["0","1/2","1/2","0"],["1/2","0","1/2","0"]]' \
    | python3 -E scripts/check_mediator_exclusion.py
  # {"minimum_exclusion_violation": "1/2", ...}
  ```
- `scripts/check_transcript_tv.py` — Exact total-variation and output-gap bounds for normalized probability boxes with exception caps:
  ```bash
  printf '%s\n' '[[["1/2","1/4"],["1/2","1/2"]],[["1/4","1/2"],["1/2","1/2"]]]' \
    | python3 -E scripts/check_transcript_tv.py --exceptions 1/4 1/4
  # {"minimum_total_variation": "0", "maximum_total_variation": "0", "maximum_output_gap_with_exceptions": "1/2"}
  ```
- `scripts/check_autonomous_trace.py` — Exact minimal deterministic autonomous state count (lasso transient + period) from finite JSON observation traces:
  ```bash
  printf '%s\n' '[{"actual_input":0,"output":0},{"actual_input":0,"output":0},{"actual_input":0,"output":0},{"actual_input":0,"output":1},{"actual_input":0,"output":1}]' > /tmp/trace.json
  python3 -E scripts/check_autonomous_trace.py /tmp/trace.json --max-states 3
  # {"observations": 5, "minimum_states": 4, "transient": 3, "period": 1, "max_states": 3, "compatible": false}
  ```

## Build, Test & Kernel Audit

```bash
# Static Lean source policy + Python CLI unit tests
python3 -E scripts/check_lean_policy.py --emit-audit /tmp/VerifiedIdentAudit.lean
python3 -E -m unittest discover -s tests -v

# Full Lean 4 compilation and foundation dependency audit
lake build
lake env lean --root=/tmp -DwarningAsError=true /tmp/VerifiedIdentAudit.lean
```

## Provenance & Archive

`main` holds the de-shelled mathematical library `VerifiedIdent`, extracted mechanically from the archived GCT v1.0 research phase without domain-specific narrative or private logs. The complete historical archive—all 340 original Lean modules, 189 research logs, the formal closeout report (`docs/FINAL_CLOSEOUT.md`), and the extraction blueprint (`docs/LEAN_SPINOFF_BLUEPRINT.md`)—is permanently preserved on branch **`archive/gct-v1`** and tag **`v1.0-gct-archive`**.

## License

Licensed under the [Apache License, Version 2.0](LICENSE) (matching Lean 4 and Mathlib 4).

