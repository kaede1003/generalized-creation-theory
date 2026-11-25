# Two-Stage Feedback Bounds Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [ ]`) syntax for tracking.

**Goal:** Prove exact end-to-end bounds for monotone binary two-stage feedback, attaining the entire interval while preserving four one-stage arm probabilities.

**Architecture:** Express a type’s change in a Boolean outcome as a real gap. Composition multiplies the two gaps pointwise. For monotone stages the two gaps are indicator values, so their overlap has sharp bounds. Construct coupled responder flags and conditionally inactive fallback bits to attain each feasible overlap.

**Tech Stack:** Lean 4.19.0; locked Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`; existing finite probability API.

**Spec:** [WP-F1](../specs/2026-11-25-feedback-identification-and-case-evidence-design.md#wp-f1-同一对象的两段回传锐界) and [rolling verification](../specs/2026-11-26-rolling-verification-design.md).

## Global Constraints

- A common finite normalized type law supplies both modular response maps.
- Explicitly state pointwise monotonicity for the nonnegative bounds. Verify composition without it separately.
- Preserve existing project imports and pinned Lean foundations. Work on `main` and push audited results.

## Review Focus

- All rate differences are input true minus input false.
- Bounds describe the same population responding to both legs and do not require the indicators to be independent.
- Sharpness holds with all four arm rates fixed, including responder mass zero or one.
- Anti-monotone responses and a direct bypass give different end-to-end behavior.
- Retrospective real-data replay must compare actual implementation and logs before interpreting its endpoint.

### Task 1 · Pointwise composition and general bounds

**Files:** `GCT/Causality/TwoStageFeedback.lean`. Namespace `GCT.Causality.TwoStageFeedback`.

**Interface:** For `Trial : Type u`, `Law Trial` abbreviates `GCT.Entropy.Distribution (Finset.univ : Finset Trial)` with `[Fintype Trial]`. Define `bitValue : Bool → ℝ` with false 0, true 1. Define `armRate law (response : Trial → Bool → Bool) (input : Bool)` by `GCT.Entropy.expectation law (fun trial => bitValue (response trial input))`, and `riskGap law response := armRate law response true - armRate law response false`. Define `composeStages first second trial input := second trial (first trial input)`. Define `ResponseMonotone response := ∀ t, response t false = true → response t true = true`. Prove `compose_gap_eq_expectation` with the product of each type's two real Boolean gaps. Prove `riskGap_bounds law first second firstMono secondMono` concluding `max 0 (riskGap law first + riskGap law second - 1) ≤ riskGap law (composeStages first second) ∧ riskGap law (composeStages first second) ≤ min (riskGap law first) (riskGap law second)`.

- [x] Observe a failing standalone import, prove both public theorems, replay inputs with and without monotonicity.

### Task 2 · Full four-arm sharpness

**Files:** `GCT/Causality/TwoStageFeedbackSharpness.lean`, same namespace; expose `TrialBits := (Bool × Bool) × (Bool × Bool)`.

**Interface:** Prove `exists_exact_arm_rates (a₀ a₁ b₀ b₁ r : ℝ)` given `0 ≤ a₀`, `a₀ ≤ a₁`, `a₁ ≤ 1` and the corresponding three conditions on `b₀,b₁`, and `max 0 ((a₁-a₀)+(b₁-b₀)-1) ≤ r`, `r ≤ min (a₁-a₀) (b₁-b₀)`. Return `∃ law : Law TrialBits, ∃ first second : TrialBits → Bool → Bool, ResponseMonotone first ∧ ResponseMonotone second ∧ armRate law first false = a₀ ∧ armRate law first true = a₁ ∧ armRate law second false = b₀ ∧ armRate law second true = b₁ ∧ riskGap law (composeStages first second) = r`. Keep the constructive normalized law explicit.

- [x] Record RED. Build the 2×2 masses with responder indicators and use constant fallback probability `arm₀ / (1 - gap)`. At gap one the nonresponder mass is zero. Verify all four arms and the overlap. Independently replay gap zero and one.

### Task 3 · Exact witnesses, data, package replay

**Files:** Add `Examples/TwoStageFeedback.lean`, aggregate imports, the verification/source logs and research ledger updates.

- [x] Apply sharpness to `p=q=1/2,r=0,1/2` with all four arms identical across the pair, then `p=q=3/4,r=1/2,3/4` and the independent-indicator control at `9/16`.
- [x] Verify exact equal mixtures of identity and negation under shared types give `p=q=0,r=1`. Give direct-input bypass and same-layer realization comparisons.
- [x] Reproduce the published small recall experiment using pinned input hashes and independently check the actual assignment timing. Record the historical mediumship source provenance and its control gaps.
- [x] Build and replay after freezing source, audit dependencies, and complete the report for the direct `main` release.
