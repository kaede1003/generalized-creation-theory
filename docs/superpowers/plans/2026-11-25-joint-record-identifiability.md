# Joint Record Identifiability Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [x]`) syntax for tracking.

**Goal:** Verify that leaf elimination recovers a finite joint record law from its two individual marginals, with an exact cyclic-support counterexample.

**Architecture:** Work over the existing finite probability carrier. Compare real edge weights using elementary sums. Induct on a proof witnessing successive leaf removals and instantiate it on finite probability laws. The Boolean rectangle compares diagonal and off-diagonal joints.

**Tech Stack:** Lean 4.19.0, fixed Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

**Spec:** [Unity, joint records, and common generation](../specs/2026-11-25-unity-joint-records-design.md#wp-o1-允许配对上的有限唯一性)

## Global Constraints

- Use an explicit finite set of allowed pairs; compare mass only on these pairs.
- Use the existing probability and total variation APIs. No toolchain changes.
- Work on `main`; publish the package only after source build, independent replay and standard foundation audit.

## Review Focus

- Empty support still makes the edgewise statement well-defined for signed weights.
- Left and right records can have different types and can contain unused values.
- The proof must support peeling either side; the nonempty example uses both.
- Probability masses outside the declared support are irrelevant.
- The cyclic example must exhibit the same two marginal laws and exact joint total variation one.

### Task 1 · Finite identifiability proof

**Files:** Create `GCT/Branching/JointRecordIdentifiability.lean`. Namespace `GCT.Branching.JointRecord`.

**Interface:** For `edges : Finset (Left × Right)`, `weights : Left × Right → ℝ` and decidable equality of both types, define `leftMass edges weights x` and `rightMass edges weights y` as sums restricted to edges with the chosen coordinate. Define `LeafPeelable : Finset (Left × Right) → Prop` inductively with `empty`, `addLeft`, `addRight`: each add constructor assumes `∀ q ∈ edges, q.1 ≠ edge.1` or the right analogue, plus `LeafPeelable edges`, and builds `LeafPeelable (insert edge edges)`. Provide `eq_weights_of_leafPeelable peeled first second leftEq rightEq` giving `∀ edge ∈ edges, first edge = second edge`, taking pointwise equal marginal sums. Provide `eq_law_masses_of_leafPeelable` for the repository `Distribution edges`.

- [x] Record the failing standalone API import before implementation.
- [x] Prove the sum over a leaf coordinate equals its edge weight and use induction to remove it from all remaining sums.
- [x] Build with warnings treated as errors and run the standalone signed and probabilistic interface checks.

### Task 2 · Exact witness

**Files:** Create `Examples/JointRecordIdentifiability.lean`, import both new modules from the aggregate entry points.

- [x] Provide a nonempty Boolean-pair support with three edges which admits both types of deletion, and verify recovery for any two probability laws on it.
- [x] On all four Boolean pairs, certify the diagonal and off-diagonal probability laws, equal fair marginals, different synchronous equality-event masses, and exact total variation `1`.
- [x] Independently replay both the regular and cyclic cases, and check all new declarations against the foundation whitelist in a frozen source checkout.

### Task 3 · Source records and publication

**Files:** Add the unity source log and mathematical verification log. Update `ROADMAP.md`, `WORK_PACKAGES.md`, and `THEOREM_REGISTER.md` with the accepted scope.

- [x] Check source locators and access status for all three works and record their model-facing questions.
- [x] Record the exact acceptance inputs, frozen build and audit results for O1. Commit and push the checked package to `main`.
