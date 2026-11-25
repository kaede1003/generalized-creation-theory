# WP-C1 Conditional Brier Gain Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Verify optimal conditional Brier improvement and its zero-gain boundary for finite binary-outcome joint laws.

**Architecture:** Use the existing normalized `GCT.Entropy.Distribution` for the joint law of context, signal, and binary outcome. Complete squares on each finite cell, aggregate forecast loss, and pass conditional independence through an explicit recoding of the random input. Check exact model tables through the public risk functions.

**Tech Stack:** Lean 4.19.0 and the existing Mathlib pin `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

**Spec:** [WP-C1 approved research design](../specs/2026-11-25-conditional-observation-and-common-generation-design.md#wp-c1-给定背景的条件预测增益).

## Global Constraints

- Reuse the repository's finite probability representation. Keep the accepted hypotheses explicit and handle zero-mass cells.
- Use the pinned toolchain and the checks in [Lean policy](../../../LEAN_POLICY.md). Keep only the permitted standard logical dependencies.
- Preserve the scope of the accepted specification. Commit the verified package and push directly to `main` under the existing authorization.

## Review Focus

- Empty or zero-mass cells contribute zero, even when the conventional zero-cell posterior differs from its parent.
- The minimizing posteriors lie in `[0,1]`. Separate proofs verify optimality for each allowed information set.
- Many-to-one recoding of the random input preserves conditional independence under the mass-factorization hypothesis.
- Marginal independence does not suffice for zero conditional gain.
- An unchanged optimal label and classification error can coexist with a strictly better probability score.

### Task 1 — Prove the conditional score theorems

**Files**

- Create `GCT/Entropy/ConditionalBrier.lean`. A separate channel module is acceptable if the recoding proof requires its own file.

**Interfaces**

- Define `GCT.Entropy.ConditionalBrier.JointLaw Context Signal` as `Distribution (Finset.univ : Finset (Context × Signal × Bool))`.
- For `law : JointLaw Context Signal`, expose `cellMass law c z`, `finePosterior law c z`, `coarsePosterior law c`, `expectedLoss law (score : Context → Signal → ℝ)`, `coarseRisk law`, and `fineRisk law`.
- Provide `gain_eq_sum law` equating `coarseRisk law - fineRisk law` to `∑ c, ∑ z, cellMass law c z * (finePosterior law c z - coarsePosterior law c)^2`.
- Provide `gain_eq_zero_iff law` equating zero gain to equality of the two posteriors on each positive-mass cell. Prove both optimal risk claims and posterior bounds.
- Provide `gain_eq_zero_of_deterministic` when all cells away from `z = encode c` have zero mass. Provide `recodeLaw law encode` and `gain_eq_zero_of_conditional_independence` for a conditional-independent source and a map `encode : Context → Random → Signal`. Conditional independence uses the equality of the product of cell positive mass and context mass with the product of context positive mass and cell mass, for every context and random input.

- [x] Compile the independent API input before the module exists and observe the expected missing module.
- [x] Implement the definitions, square-risk proofs, and conditional recoding.
- [x] Build the module with warning-as-error, replay the API input, and check project dependency policy.

### Task 2 — Exact cases and independent review

**Files**

- Create `Examples/ConditionalBrier.lean` and add both module imports in the project's aggregation files.
- Record independent acceptance input and outputs in the WP-C1 research log. Update the theorem register and work-package conclusions only after verification.

**Cases**

- A noisy proxy shows zero conditional gain, with marginal-only gain `1/64`.
- Noisy XOR shows gain `1/16`, with zero gain from each individual signal alone.
- The equally weighted posterior table `1/8, 3/8, 5/8, 7/8` gives gain `1/64` while minimum classification error stays `1/4`.
- A null cell has a different conventional posterior and zero contribution. A constant readout and an independent-input recoding both have zero gain.

- [x] Build all project modules, run the existing spelling and dependency checks, and replay the independent input under the locked Lean version.
- [x] Verify the exact numerical cases and independently review the proof hypotheses and failure boundaries.
- [x] Record verification evidence, commit the accepted package, push `main`, and verify the remote commit.
