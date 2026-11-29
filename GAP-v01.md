# Gap file, Physics in Lean 6, lean-cosmology

- Version: GAP-v01
- Date: 2026-11-28
- Run: handover-physics-in-lean-06-cosmology-2026-11-28
- Fixed: 0. Queued: 10. Accepted: 0.

## Queued

- G1 Mathlib integration: no Mathlib file exists for this floor, standalone Lean core only. Next run.
- G2 Einstein equations: Physlib defines the Friedmann equations as Props. It does not derive them from the Einstein field equations. Next run.
- G3 FLRW metric curvature: Solutions.lean states the curvature of the FLRW metric is not available yet. Next run.
- G4 Perturbation theory: Solutions.lean states no perturbation theory of the Friedmann equations is available yet. Next run.
- G5 Perfect-fluid stress-energy tensor: MatterContent.lean lists it as a TODO item. Next run.
- G6 Present-day Hubble constant: Basic.lean line 353 lists H_0, H(a), and H(z) as TODO items. This run adds an abstract H(z) only. Next run.
- G7 Conformal metric form: this run proves the conformal Friedmann form and the change of variables. It does not state the FLRW metric in conformal time as a squared scale factor times a static metric. Next run.
- G8 Low-redshift expansions: Distances.lean lists the low-redshift expansions of chi, d_L, and d_A in powers of z as TODO items. This run proves the exact duality only. Next run.
- G9 Inflation dynamics: this run proves slow-roll, e-folds, and de Sitter e-folds in an abstract model. It does not prove an inflaton potential, reheating, or a CMB spectrum. Next run.
- G10 Mathlib version: plan baseline is Lean 4.23.0 and Mathlib v4.23.0, lean-geometry-pde uses Mathlib v4.36.0 and toolchain v4.36.0. Not locked.

## Fixed

- None.

## Accepted

- D1 Fix-cycle cap breach, 9 of 5, 4 over the cap. Accepted by the parent 2026-11-29. Reason recorded by the parent's tap: close the run as DONE on the same evidence. Lean substance passed fully on the judge's own re-check, 31 theorems, exit 0, no axioms. The overrun is accepted, not fixed: cycles spent cannot be unspent. The judge verdict stays GAP on its own record; this acceptance closes the run DONE by parent authority.
- None other.
