# Joint Record Forest Criterion Implementation Plan

> **For agentic workers:** REQUIRED SUB-SKILL: Use superpowers:subagent-driven-development (recommended) or superpowers:executing-plans to implement this plan task-by-task. Steps use checkbox (`- [x]`) syntax for tracking.

**Goal:** Characterize finite bipartite record supports whose marginal laws identify the joint, and identify which added synchronized atom readings suffice.

**Architecture:** Build a bipartite SimpleGraph on the tagged records. Prove forests can be peeled. A simple cycle gives a signed circulation by oriented traversal, then two normalized laws on alternate edges. Subtract observed chords and run the forest characterization on the unmeasured edges.

**Tech Stack:** Lean 4.19.0 and pin `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

**Spec:** [Unity, joint records, and common generation](../specs/2026-11-25-unity-joint-records-design.md#wp-o2-森林循环与必要补测)

## Global Constraints

- Support is a finite set of pairs, even when the record types have further unused values.
- Quantify over all normalized laws on the allowed support. A fixed source family may admit fewer laws.
- Reuse WP-O1 filtered marginal definitions and its edgewise recovery theorem.
- Freeze and audit the verified package, then push `main`.

## Review Focus

- Empty support has trivially identifiable entries even though it admits no probability law.
- A disconnected graph with nonempty finite edges still has a leaf when it is acyclic.
- An arbitrary simple cycle must produce witnesses supported only on its edges.
- Measuring an atom outside a surviving cycle must leave witnesses that agree on all measured atoms.
- Redundant extra observations do not prevent uniqueness when every unmeasured cycle is cut.

### Task 1 · Support graph and forest peeling

**Files:** `GCT/Branching/JointRecordSupportGraph.lean` and `GCT/Branching/JointRecordForestPeeling.lean`.

**Interface:** Namespace `GCT.Branching.JointRecord`. Define `supportGraph (edges : Finset (Left × Right)) : SimpleGraph (Sum Left Right)`. Adjacent tags are precisely `Sum.inl l` and `Sum.inr r` with `(l,r) ∈ edges`, or the reverse. Expose `supportGraph_mono`. Prove `leafPeelable_of_isAcyclic {edges} (forest : (supportGraph edges).IsAcyclic) : LeafPeelable edges`. Choose a longest simple path using the finite supported edge bound, then find a leaf using acyclic path uniqueness and induct on the edge count.

- [x] Observe failing standalone calls before building the modules.
- [x] Compile the graph interface and longest-path leaf proof.
- [x] Test empty support, disconnected support and heterogeneous types.

### Task 2 · Cycle circulation

**Files:** `GCT/Branching/JointRecordCycle.lean`.

**Interface:** In the same namespace expose `exists_balanced_weights_of_not_acyclic {edges} (cycle : ¬ (supportGraph edges).IsAcyclic) : ∃ weights : Left × Right → ℝ, (∀ l, leftMass edges weights l = 0) ∧ (∀ r, rightMass edges weights r = 0) ∧ ∃ e ∈ edges, weights e ≠ 0`. Build signed traversal counts with distinct undirected cycle edges. Check left and right sums by conservation at intermediate vertices and equality of the endpoints. Each traversed edge then has weight of magnitude one.

- [x] Observe failing standalone API import before implementation.
- [x] Derive the exact signed weight and prove both balance equations and a nonzero allowed entry.
- [x] Replay the general interface independently.

### Task 3 · Laws, uniqueness and observed edge set

**Files:** `GCT/Branching/JointRecordForest.lean` and `Examples/JointRecordForest.lean`.

- [x] Normalize the positive and negative parts of the nonzero balanced weights. Prove that their two marginals agree and total variation equals one.
- [x] Prove `leafPeelable_iff_isAcyclic` and the forest equivalence for universal uniqueness over `Distribution edges`.
- [x] Prove uniqueness from two marginals and all measured atom masses if and only if the graph of unmeasured allowed pairs is acyclic. Subtract measured weights, and extend cycle witnesses by zero on measured edges for the converse.
- [x] Exercise a disconnected forest, a four-cycle and a six-cycle, with successful and unsuccessful additional measurements.
- [x] Freeze proof sources, replay independent points, audit and publish.
