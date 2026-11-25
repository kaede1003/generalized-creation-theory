# Calibration and Matched Feedback Implementation Plan

**Goal**　Complete WP-F2 and WP-F3 with exact bounds, independently replayed controls and an executable protocol.

**Baseline**　`09d47d5` on `main`; Lean 4.19.0 and the existing pinned dependencies. Continue from the [approved rolling design](../specs/2026-11-26-rolling-verification-design.md).

## WP-F2

- [x] Formalize the affine binary proxy, gap scaling, exact recovery off the zero-slope boundary and transport error amplification. Review fixed calibration against both observed arm levels.
- [x] Prove that the projected Fréchet and discrepancy interval is exact when the only restrictions are the stated true-gap boxes and a bounded endpoint difference. Reuse WP-F1 to construct finite witnesses. Cover empty and wide intervals in the procedure.
- [x] Replay ordinary controls for unstable calibration and failed setting. Screen a public data candidate for an independent calibration target and realized inputs. Record what it measures and what must be added to test feedback.
- [x] Run independent Lean acceptance, full build and source dependency review. Publish the accepted package on `main`.

## WP-F3 and final replay

- [ ] Formalize two-round self-feedback and an independent prerecorded input with the same marginal. Check matching one-round marginals, the joint-event difference and exact degeneracies. Compare passive common-state and same-layer alternatives.
- [ ] Freeze the exact trial ledger, admissibility checks, preset joint endpoint and predictive controls in the replay. Include the steps needed to transfer the protocol to measurement.
- [ ] Screen a distinct public record for both rounds, input source, calibration and comparison controls. Report reproducible evidence or specific reopening conditions.
- [ ] Rebuild all three packages from one frozen source revision. Run the full declaration audit and independent examples, publish the final package on `main` and synchronize the evidence record.
