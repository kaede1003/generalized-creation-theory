# GCT Operational Convergence Implementation Plan

> **For agentic workers:** Use Superpowers subagent-driven development or native execution for the independent proof packages. Use checkboxes for acceptance.

**Goal**　Deliver exact scoped model results, the evidence replay, and a seven-claim conclusion matrix.

**Architecture**　Keep autonomous realization, order-constrained input identification, and shared-word merging independent. Use fixed experiment releases for the separate timing replay.

**Tech stack**　Lean 4.19.0 and locked Mathlib, standard Python for reproducible tabular replay. Follow the existing Lean policy and release from `main`.

**Spec**　[Operational convergence design](../specs/2026-11-26-gct-operational-convergence-design.md).

### WP-G1

- [x] Use `GCT/Causality/AutonomousTrace.lean` to factor a trace suffix through its state, build the canonical suffix state, and prove existence and cardinal optimality. Separate shared dynamics from the stronger same-start claim.
- [x] Replay a periodic trace, a delayed first true readout with the sharp state lower bound, and a pair of scenarios with different initial readouts. Compare with the existing controlled path and source response results.

### WP-G2

- [x] Use `GCT/Causality/MonotoneInputIdentification.lean` to prove exact completion and extremes for a partial input table in a preorder. Review empty, contradictory, and incomparable rows.
- [x] Replay two binary causal laws equal under a natural policy and distinct under override, and a Boolean ordered example where one missing row is forced and another is ambiguous.

### WP-G3

- [x] Use `GCT/Branching/SharedReunion.lean` to prove shrinking the image under concatenated input words and the finite exact equivalence. Verify empty and singleton conventions, collective merge via two actions, and an unbounded decrement counterexample.

### Evidence and release

- [x] Pin the BonVision source and timing formula, replay accessible photodiode data by mode, and check the stated absence or presence of end-to-end timing and playback inputs.
- [x] Check the new theorem declarations and examples against all three packages. Build, audit, and push each accepted release on `main`. Freeze the final sources and report all seven claim outcomes with replay references.
