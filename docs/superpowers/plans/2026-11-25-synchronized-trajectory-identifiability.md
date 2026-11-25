# Synchronized Trajectory Identifiability Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [x]`) syntax for tracking.

**Goal:** Exhibit infinite scheduled records whose individual and instantaneous paired laws match while a synchronized cross-time readout distinguishes them.

**Architecture:** Draw three independent fair bits at time zero. Build local response maps with prescribed Boolean action schedules. Compare laws via permutation of the shared seed. Evaluate one cross-time event and a same-level direct-transfer representation.

**Tech Stack:** Lean 4.19.0; pinned Mathlib; WP-C3 measurable trajectory and WP-O1 joint readouts.

**Spec:** [Unity, joint records, and common generation](../specs/2026-11-25-unity-joint-records-design.md#wp-o3-跨时联合轨迹和可辨识边界)

## Global Constraints

- Keep the same scheduled actions across compared models, and include time zero.
- Use exact laws for full paths, not just their pointwise marginals.
- Include a prescribed action that changes an observable probability and a competing same-level explanation.
- Audit frozen modules and finish with the whole-round replay.

## Review Focus

- The fair-bit input must be normalized, with all eight seeds possible.
- Either party's schedule can vary at every time.
- Same-time paired distributions and entire individual path distributions must both agree.
- Readout comparison across time compensates for the known local action flips.
- A shared seed and a same-level direct transfer can yield identical observed joint paths.

### Task 1 · Complete-path witness

**Files:** `Examples/SynchronizedTrajectory.lean`.

- [x] Observe a failing standalone import, then implement the fair-seed trajectory witness and measurable maps.
- [x] Prove equality of the two individual full path laws and of the paired marginal at every time, for any matched schedules.
- [x] Prove a specified cross-time event has mass one in one mode and zero in the other, and supply a nontrivial local action witness.
- [x] Give a second realization with an explicit transfer from a prior left input and verify its joint path law agrees under all matched schedules.
- [x] Replay exact and boundary statements, record interpretation, then run the frozen round acceptance and publish.
