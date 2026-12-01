# lean-cosmology

[![Lean](https://github.com/richardsondx/lean-cosmology/actions/workflows/lean.yml/badge.svg)](https://github.com/richardsondx/lean-cosmology/actions/workflows/lean.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.23.0-blue)](https://github.com/leanprover/lean4/releases/tag/v4.23.0)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](https://opensource.org/licenses/MIT)


Cosmology in standalone Lean core, with no Mathlib import. It proves abstract results for conformal time, distance duality, and inflation. Lean checks every theorem.

## Part of Physics in Lean

This project is part of [Physics in Lean](https://github.com/richardsondx/physics-in-lean). Physics in Lean builds the Lean libraries that physics needs. Lean checks every definition in the program.

## Where it sits

| **UPSTREAM** · [Mathlib](https://github.com/leanprover-community/mathlib4) ↑ |
| --- |
| Mathlib gives the base: manifolds, analysis, and algebra. This project builds on that base. |
| **THIS PROJECT** |
| A Tier 1 pilot. It uses standalone Lean core, with no Mathlib import. It builds on no floor repo. |
| **ADJACENT** · [Physlib](https://github.com/leanprover-community/physlib) → · [CSLib](https://github.com/leanprover/cslib) → |
| Physlib is the community physics library in Lean. CSLib is the community computer science library in Lean. This project is separate from both. |

## Status

Pilot done. Tier 1, 28 Nov 2026, judge verdict v01.

Judge ruled GAP on the fix-cycle envelope only, 9 cycles used against a cap of 5. Lean passes, 31 theorems, no axioms. Richardson accepted the overrun on 29 Nov 2026, so the run closes as DONE on the same evidence.

## What Lean has checked

31 theorems, all with no axioms:

- `div_eq` in [lean/Cosmology.lean](lean/Cosmology.lean): division is multiplication by the inverse. Axioms: none.
- `div_self` in [lean/Cosmology.lean](lean/Cosmology.lean): a value divided by itself is one. Axioms: none.
- `mul_div_cancel` in [lean/Cosmology.lean](lean/Cosmology.lean): division by a product cancels one factor. Axioms: none.
- `mul_div_cancel_left` in [lean/Cosmology.lean](lean/Cosmology.lean): division of a product by its first factor cancels it. Axioms: none.
- `div_pos` in [lean/Cosmology.lean](lean/Cosmology.lean): division of a positive by a positive is positive. Axioms: none.
- `log_div` in [lean/Cosmology.lean](lean/Cosmology.lean): the logarithm of a quotient is the difference of logarithms. Axioms: none.
- `div_lt_one_of_lt` in [lean/Cosmology.lean](lean/Cosmology.lean): a quotient below one means the numerator is below the denominator. Axioms: none.
- `sq_nonneg` in [lean/Cosmology.lean](lean/Cosmology.lean): the square of any value is nonnegative. Axioms: none.
- `mul_mul_mul_comm` in [lean/Cosmology.lean](lean/Cosmology.lean): a product rearrangement used for squares. Axioms: none.
- `confDeriv_const` in [lean/Cosmology.lean](lean/Cosmology.lean): the conformal derivative of a constant is zero. Axioms: none.
- `confDeriv_add` in [lean/Cosmology.lean](lean/Cosmology.lean): the conformal derivative is additive. Axioms: none.
- `confDeriv_mul` in [lean/Cosmology.lean](lean/Cosmology.lean): the conformal derivative obeys the Leibniz rule. Axioms: none.
- `confDeriv_change` in [lean/Cosmology.lean](lean/Cosmology.lean): the conformal derivative is a times the cosmic derivative. Axioms: none.
- `confHubble_eq_dt` in [lean/Cosmology.lean](lean/Cosmology.lean): the conformal Hubble factor equals the cosmic derivative of a. Axioms: none.
- `confHubble_eq_mul` in [lean/Cosmology.lean](lean/Cosmology.lean): the conformal Hubble factor equals a times the Hubble parameter. Axioms: none.
- `confFriedmannSq` in [lean/Cosmology.lean](lean/Cosmology.lean): the conformal Friedmann equation. H squared equals a squared times the cosmic right side. Axioms: none.
- `confHubble_sq_nonneg` in [lean/Cosmology.lean](lean/Cosmology.lean): the conformal Hubble factor squared is nonnegative. Axioms: none.
- `confDeriv_eta_eq_one` in [lean/Cosmology.lean](lean/Cosmology.lean): conformal time. A function whose cosmic derivative is 1 over a has conformal derivative one. Axioms: none.
- `one_add_redshift` in [lean/Cosmology.lean](lean/Cosmology.lean): one plus the redshift is the ratio of the scale factors. Axioms: none.
- `redshift_pos_of_lt` in [lean/Cosmology.lean](lean/Cosmology.lean): a source that emitted when the universe was smaller is redshifted. Axioms: none.
- `etherington` in [lean/Cosmology.lean](lean/Cosmology.lean): Etherington distance duality. d_L equals (1 plus z) squared times d_A. Axioms: none.
- `dist_diff` in [lean/Cosmology.lean](lean/Cosmology.lean): the gap between luminosity and angular-diameter distance. Axioms: none.
- `lookback_add` in [lean/Cosmology.lean](lean/Cosmology.lean): lookback time adds across intermediate epochs. Axioms: none.
- `hubbleRadius_pos` in [lean/Cosmology.lean](lean/Cosmology.lean): the Hubble radius 1 over (a H) is positive for an expanding model. Axioms: none.
- `hubbleOfZ_div` in [lean/Cosmology.lean](lean/Cosmology.lean): the expansion function is H(z) over H0. Axioms: none.
- `accel_pos_of_neg` in [lean/Cosmology.lean](lean/Cosmology.lean): a negative matter combination means positive acceleration. Axioms: none.
- `slowroll_lt_one` in [lean/Cosmology.lean](lean/Cosmology.lean): slow roll holds when the Hubble rate falls slower than H squared. Axioms: none.
- `efolds_eq` in [lean/Cosmology.lean](lean/Cosmology.lean): e-folds are the difference of the logarithms. Axioms: none.
- `div_mul_div` in [lean/Cosmology.lean](lean/Cosmology.lean): a quotient of quotients telescopes. Axioms: none.
- `efolds_add` in [lean/Cosmology.lean](lean/Cosmology.lean): e-folds add across an intermediate epoch. Axioms: none.
- `desitter_efolds` in [lean/Cosmology.lean](lean/Cosmology.lean): de Sitter expansion gives N equals H times the time span. Axioms: none.

Lean exits 0, no sorry, no admit. Every theorem depends on no axioms.

## What this project covers

- Conformal time. The conformal derivative, the conformal Hubble factor, and the conformal Friedmann equation.
- Distance duality. Redshift, luminosity distance, angular-diameter distance, and Etherington duality.
- Inflation. Slow roll, e-folds, and de Sitter e-folds, in an abstract model.
- Scalar lemmas for division, logarithms, and squares, used by the proofs above.

## What this project does not claim

- It does not derive the Einstein equations. It does not derive the Friedmann equations from the Einstein field equations.
- It does not prove perturbation theory.
- It does not prove the curvature of the FLRW metric.
- It does not prove the perfect-fluid stress-energy tensor.
- It does not prove the present-day Hubble constant.
- It does not state the FLRW metric in conformal time as a squared scale factor times a static metric.
- It does not prove low-redshift expansions.
- It does not prove an inflaton potential, reheating, or a CMB spectrum.
- It does not add a Mathlib file for this layer. It uses standalone Lean core only.
- It does not touch the geometry layer. That layer stays open.
- It does not claim any open problem as proved.

Those items stay open. [GAP-v01.md](GAP-v01.md) lists G1 to G10 and D1. The judge counted 11 queued items, including D1, the fix-cycle cap breach.

## Next work

- Take G2 to G5 first: Einstein equations, FLRW metric curvature, perturbation theory, and the perfect-fluid stress-energy tensor.
- Lock one Mathlib version before writing any Mathlib code.

Each item needs its own approval and its own run.

## How to build and check it

Baseline: Lean 4.23.0, standalone Lean core, no Mathlib import.

```bash
cd lean
lean Cosmology.lean
```

Exit 0, no sorry. The check log is in the run report. The run report is [final-report.md](final-report.md). The audit is in [audit-v01.md](audit-v01.md). The judge verdict is [judge-verdict.md](judge-verdict.md).

Every file must pass with exit 0. Every file must have no sorry. Every theorem depends on no axioms.

## The rules

- Every item needs Lean exit 0, no sorry, and no axioms.
- A definition with no theorem is a definition. We label a theorem about algebra as algebra.
- We claim no proof unless Lean checks it. Each gap file lists every hypothesis with no Lean proof. For each one, it names the paper and theorem that prove it in mathematics. If no paper proves it, the file says `open`.
- AI tools draft the Lean code. Lean checks every claim. An independent judge pass checks each claim against the files. A human approves each push.

## How it relates to the other projects

This project is a Tier 1 pilot. It builds on no floor repo. It uses standalone Lean core, with no Mathlib import. The hub index is [physics-in-lean](https://github.com/richardsondx/physics-in-lean).

## Prior work

Mathlib has no cosmology library at all. A grep over the Mathlib tree at the checked commit found no match for cosmology, Friedmann, FLRW, inflation, redshift, or Hubble. Physlib has a deep FLRW floor, with 15 Cosmology files and 107 theorem and lemma lines. It defines the Friedmann equations, their solutions, redshift, horizons, and energy conditions. It has no conformal time, no distance duality, and no inflation. This repo builds the abstract layer for those three items. Full detail is in [audit-v01.md](audit-v01.md).

## References

Full detail sits in [GAP-v01.md](GAP-v01.md) and [audit-v01.md](audit-v01.md).

## Citing the project

To cite this library, use:

```bibtex
@misc{lean-cosmology,
  author = {Dackam, Richardson and the Physics in Lean community},
  title = {lean-cosmology: Cosmology in Lean},
  year = {2026},
  publisher = {GitHub},
  journal = {GitHub repository},
  howpublished = {\url{https://github.com/richardsondx/lean-cosmology}},
}
```

Cite the hub for the program as a whole. Cite this repo for this library only.

## Author

Richardson Dackam, independent researcher, Toronto, Canada.
LinkedIn: https://linkedin.com/in/richardsondx
X: https://x.com/RichardsonDx

## License

MIT. See LICENSE.
