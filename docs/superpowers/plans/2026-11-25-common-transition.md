# Common Transition and Trajectories Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [x]`) syntax for tracking.

**Goal:** Construct a shared measurable transition on countably many compatible finite scales, and establish equality of the resulting complete projected trajectories.

**Architecture:** Each global kernel row extends the family of local rows by WP-C2. Every cylinder probability is a measurable function of its finest input coordinate, so the ambient row measure varies measurably and restricts to the compatible subtype. Independently, a commuting one-step projection commutes with building finite trajectory prefixes. Apply the existing infinite trajectory uniqueness criterion and integrate the path kernel against the common initial law.

**Tech Stack:** Lean 4.19.0 and locked Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

**Spec:** [Conditional observation and common generation, WP-C3](../specs/2026-11-25-conditional-observation-and-common-generation-design.md#wp-c3-多尺度共同转移与完整轨迹)

## Global Constraints

- Stay on the compatible sequence space from WP-C2. Projection commutation is exact for every adjacent pair, each action and every fine state.
- All path statements include time zero and use a common preassigned action sequence. Use the original probability and snapshot APIs and preserve Lean foundation policy.
- The same construction must support fixed starts and mixing over a joint initial law.
- Build and independently replay the package from frozen sources before committing and pushing `main`. Consolidate proofs, counterexamples, empirical evidence range and verification across the round.

## Review Focus

- Coherence of each chosen row still requires measurability in the current global state. Check an arbitrary measurable finite cylinder and recover the law on the subtype.
- Certify the time-zero component independently for fixed and mixed starts.
- Adjacent rows that agree at one current state can conflict at another. Test a witnessed reachable disagreement.
- Equal one-time readouts are weaker than equal joint trajectory laws. Check the prescribed action sequences without bounding the time window.
- The unique common law is relative to the fixed set of all coordinates. Use distinct compatible starts, equal full paths under open readouts, and unequal full expanded readouts at time zero.

### Task 1 · Common kernel

**Files:** Create `GCT/Branching/ProjectiveTransition.lean`, namespace `GCT.Branching.ProjectiveLaw`.

**Interface:** Use the same `Level`, discrete measurable instances, `project` and `surjective` as WP-C2. For `step : (n : ℕ) → Action → Kernel (Level n) (Level n)` with `[∀ n a, IsMarkovKernel (step n a)]`, define `CommutingRows project step` as `∀ n a (x : Level (n + 1)), (step (n + 1) a x).map (project n) = step n a (project n x)`. Define `globalTransition project surjective step commutes a : Kernel (Compatible project) (Compatible project)`. Expose the Markov kernel instance, `globalTransition_marginal project surjective step commutes a n x` with row equation `(globalTransition project surjective step commutes a x).map (coordinate project n) = step n a (coordinate project n x)`, and row uniqueness for any kernel with the same projections. A necessary row equality on a compatible state follows by composing adjacent coordinate maps.

- [x] Write and observe failure of the standalone API invocation before the module exists.
- [x] Extend each row by WP-C2, prove measurability of ambient cylinder evaluations and then of the row law, and restrict to the compatible subtype.
- [x] Independently apply row normalization, projection and necessary-commutation theorems with arbitrary dependent finite scales.

### Task 2 · Projection of complete time trajectories

**Files:** Create `GCT/Branching/TrajectoryProjection.lean`, namespace `GCT.Branching`.

**Interface:** For `step : Action → Kernel State State` with `[∀ a, IsMarkovKernel (step a)]` and `schedule : ℕ → Action`, define `scheduledTrajectoryKernel step schedule : Kernel State (ℕ → State)` by composing the time-zero prefix map with the existing scheduled history kernel and `Kernel.traj`. Expose its Markov instance. Given `read : State → Readout`, `readMeas : Measurable read`, compatible `localStep : Action → Kernel Readout Readout`, and `commutes : ∀ a x, (step a x).map read = localStep a (read x)`, prove `scheduledTrajectoryKernel_map step localStep schedule readMeas commutes` with result `(scheduledTrajectoryKernel step schedule).map (fun path t => read (path t)) = (scheduledTrajectoryKernel localStep schedule).comap read readMeas`. Prove the induced mixture equality `scheduledTrajectory_mixture_map step localStep schedule readMeas commutes initial` with result `((scheduledTrajectoryKernel step schedule) ∘ₘ initial).map (fun path t => read (path t)) = (scheduledTrajectoryKernel localStep schedule) ∘ₘ initial.map read`, for a probability measure `initial`. Expose `scheduledTrajectory_mixture_zero step schedule initial` with the time-zero marginal equal to `initial`.

- [x] Write and observe failure of the standalone projection statement before the module exists.
- [x] Prove commuting prefix transformations by one-step composition and closedness of the past prefix. Apply T120 prefix uniqueness.
- [x] Check fixed rows and mixtures through time zero with independent applications.

### Task 3 · Integrated model and counterexamples

**Files:** Create `GCT/Branching/ProjectiveTrajectory.lean` and `Examples/ProjectiveTrajectory.lean`. Import from both roots. Write a research log and update the theorem ledger and handbook.

- [x] Join Tasks 1 and 2 to project the fixed-start and mixed global trajectory to every finite scale. The mixture starts with the chosen C2 law and the equality holds for complete timelines.
- [x] Use a date and a persistent hidden bit retained across finite prefixes. Give a concrete random instruction changing the public state with an exact positive probability. Verify at least one compatible dated snapshot through the existing snapshot interface, a common initial law, and the full path projections. For any shared prescribed schedule, two starts with different hidden bits have identical public paths. Reveal the hidden bit to distinguish them at time zero.
- [x] On an otherwise consistent static tower, exhibit an action whose coarse and fine rows disagree after projection at a compatible current state. Prove impossibility of one kernel satisfying both.
- [x] Rebuild the frozen round, replay independent C1–C3 Lean inputs, audit project foundations, verify the empirical calculations and links, and publish the accepted package and round report.
