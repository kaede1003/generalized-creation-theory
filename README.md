# VerifiedIdent

Formally verified Lean 4 theorems for **causal partial identification**, **probabilistic Markov-kernel coupling**, and **hidden-state system identifiability**, paired with exact-arithmetic Python verifiers.

- **Export profile**: `full` (111 core Lean modules, 9,167 LOC and **68 worked example/counterexample modules** under `Examples/`)
- **Pinned toolchain**: Lean `4.19.0` + Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`
- **Verification discipline**: `-DwarningAsError=true`, zero unfinished proofs, zero custom foundations (audited strictly to `propext`, `Classical.choice`, `Quot.sound`).

## Library Entrypoints

| Barrel Module | Direct Seed Modules | Scope |
| --- | ---: | --- |
| `VerifiedIdent.CausalBounds` | 18 | Two-stage mediation sharp bounds, proxy misclassification calibration, multi-arm/transcript exclusion bounds, monotone/interval input identification. |
| `VerifiedIdent.ProbabilisticCoupling` | 17 | Finite & controlled Markov-kernel couplings, projective initial laws & trajectories, joint-record forest identifiability, Bayes risk channel contraction. |
| `VerifiedIdent.SystemIdentifiability` | 14 | Minimal finite autonomous trace realization, finite-history horizon rank bounds, pairwise/shared reunion, relational & probabilistic refinement decision procedures. |

## Exact-Arithmetic CLI Calculators

- `scripts/check_mediator_exclusion.py`: Exact rational minimum exclusion-violating mass for binary multi-arm mediator tables.
- `scripts/check_transcript_tv.py`: Exact total-variation and output-gap bounds for normalized probability boxes.
- `scripts/check_autonomous_trace.py`: Exact minimum deterministic autonomous state count (lasso transient + period) from finite traces.

## Build & Kernel Audit

```bash
python3 -E scripts/check_lean_policy.py --emit-audit /tmp/VerifiedIdentAudit.lean
lake build
lake env lean --root=/tmp -DwarningAsError=true /tmp/VerifiedIdentAudit.lean
```

## Provenance & Archive

Extracted mechanically via `scripts/export_lean_spinoff.py` from the archived GCT v1.0 research phase, isolating pure mathematical theorems and synthetic counterexamples without domain-specific narrative or private logs. The complete historical archive (all 340 original Lean modules, 189 research logs, and closeout report `docs/FINAL_CLOSEOUT.md`) is preserved on branch `archive/gct-v1` and tag `v1.0-gct-archive`.
