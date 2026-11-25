# Common Initial Law Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [x]`) syntax for tracking.

**Goal:** Construct and uniquely identify a common probability law on the compatible sequences of a countable tower of finite scales.

**Architecture:** Normalize the next level's law within each nonzero-mass projection fiber. Use a point in the fiber in zero-mass cases, then use the existing countable trajectory kernel to obtain the ambient product law. Pass to the measurable compatible subtype. Earlier coordinates are functions of the highest coordinate in any finite cylinder, and agreement on these cylinders gives uniqueness. The same coordinate relation gives a closed-support criterion.

**Tech Stack:** Lean 4.19.0, pinned Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

**Spec:** [Conditional observation and common generation, WP-C2](../specs/2026-11-25-conditional-observation-and-common-generation-design.md#wp-c2-多尺度共同初态)

## Global Constraints

- Implement adjacent surjective projections between nonempty discrete finite scales with their given probability marginals.
- Use the induced product measurable space and discrete product topology. Keep actual probability masses and all projective equalities exact.
- Preserve the existing proof policy. Run builds, independent acceptance, and a dependency whitelist audit on frozen scoped sources before recording acceptance.
- Work on `main`; commit one verified package and immediately push. Record the mathematical scope without empirical attribution.

## Review Focus

- A fiber can have zero coarse mass. The chosen row must still be normalized and concentrated on its prescribed fiber.
- Finite cylinders can have gaps or no indices. Recover all of them from the maximal coordinate, including a constant restriction for the empty cylinder.
- Distinct laws on compatible sequences cannot share all coordinate marginals. State uniqueness on that subtype.
- A closed legal subset may be empty. The necessity and sufficiency statement keeps normalization as a premise.
- A nonclosed domain of eventually zero sequences realizes every all-true finite prefix. No probability law on that domain has all the specified Dirac marginals.

### Task 1 · Ambient extension

**Files:** Create `GCT/Branching/ProjectiveLawExtension.lean`. Use namespace `GCT.Branching.ProjectiveLaw`.

**Interface:** For `Level : ℕ → Type u` with instance families `Fintype`, `MeasurableSpace` and `DiscreteMeasurableSpace`, take `project : (n : ℕ) → Level (n + 1) → Level n`, `surjective : ∀ n, Function.Surjective (project n)`, `marginal : (n : ℕ) → Measure (Level n)`, `[∀ n, IsProbabilityMeasure (marginal n)]`, and `agrees : ∀ n, (marginal (n + 1)).map (project n) = marginal n`. Provide `exists_ambientLaw` with result `∃ law : Measure (∀ n, Level n), IsProbabilityMeasure law ∧ (∀ n, law.map (fun x => x n) = marginal n) ∧ ∀ᵐ x ∂law, ∀ n, project n (x (n + 1)) = x n`.

- [x] Record the failing standalone application of `exists_ambientLaw` before the source exists.
- [x] Construct the finite fiber kernel, prove its law of total probability and exact projection behavior, and glue all scales via the existing trajectory API.
- [x] Build the module with warnings as errors, check the full interface, and independently audit the zero-mass row.

### Task 2 · Compatible law and closed support

**Files:** Create `GCT/Branching/ProjectiveInitialLaw.lean` and import it from `GCT.lean`.

**Interface:** In `GCT.Branching.ProjectiveLaw`, expose `Compatible project` as the subtype of `∀ n, Level n` satisfying `∀ n, project n (x (n + 1)) = x n`. Coordinate `coordinate project n : Compatible project → Level n` extracts level `n`. Expose `exists_unique_initial_law project surjective marginal agrees` with result `∃! law : Measure (Compatible project), IsProbabilityMeasure law ∧ ∀ n, law.map (coordinate project n) = marginal n`. In the same namespace expose `law_eq_of_coordinate_laws` for two compatible-state measures with the first finite. Expose `closed_support_iff` under discrete level topologies for a probability measure on compatible states, with conclusion `law legal = 1 ↔ ∀ n, (law.map (coordinate project n)) (coordinate project n '' legal) = 1` for `IsClosed legal`.

- [x] Record failing independent applications of the compatible-state theorems.
- [x] Restrict the ambient law to the compatible subtype and identify unspecified finite cylinder marginals using the furthest coordinate.
- [x] For each sequence with all coordinates in the appropriate legal projections, choose a legal sequence matching its coordinate at level `n`. Earlier coordinates then agree as well, so the sequence of witnesses converges to the original sequence in the product subspace topology. Use closure and the countable full-measure intersection.
- [x] Check both directions of the marginal compatibility condition and the closed-support criterion against independent inputs.

### Task 3 · Exact witnesses and frozen replay

**Files:** Create `Examples/ProjectiveInitialLaw.lean` and import it from `Examples.lean`. Add a research log and update `WORK_PACKAGES.md`, `THEOREM_REGISTER.md` and `ROADMAP.md`.

- [x] Exhibit legal finite binary prefixes excluding adjacent true coordinates, show successive truncation is surjective, and verify a nondegenerate law on two distinct legal paths plus a third legal prefix of zero mass. Apply the common-law and closed-support theorems.
- [x] For unrestricted binary prefixes, show all-true Dirac marginals are compatible and realized at every level by eventually false paths. Verify that the all-true sequence is a limit of such paths and no law concentrated on eventually false paths has those marginals.
- [x] Run the full build, proof spelling check, and independent frozen replay and kernel dependency audit. Record output and restrictions, commit the verified package, push and verify the remote head.
