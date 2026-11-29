# Audit, Physics in Lean 6, lean-cosmology

- Version: audit-v01
- Date: 2026-11-28 (fetches 2026-11-29, 05:00 UTC)
- Run: handover-physics-in-lean-06-cosmology-2026-11-28
- Physlib repo: leanprover-community/physlib, commit 044fec03c76fa14d51aa542517618eeb2151d4e4
- Mathlib repo: leanprover-community/mathlib4, commit 02a839bc624a28155c9f37ede1e7945c955633f4
- Method: raw fetch with curl, line counts with wc -l, SHA256 with sha256sum, key lines with grep -n. No browser-rendered line numbers were used.
- Fetch base: https://raw.githubusercontent.com/leanprover-community/physlib/<commit>/<path> and https://raw.githubusercontent.com/leanprover-community/mathlib4/<commit>/<path>.
- Owner: both repos are owned by leanprover-community on GitHub. A re-fetch under the owner leanprover fails; the owner above is the correct one.
- Physlib commit, from the GitHub API: author Tom Diem, 2026-11-28T20:32:26Z, message "feat(ProbabilisticTheory): projections as sharp effects (#2058)".
- Mathlib commit, from the GitHub API: author Yury G. Kudryashov, 2026-11-28T17:04:51Z, message "feat(MeasureTheory): `comap` of s-finite and σ-finite measures (#46104)".
- Raw copies: the 15 Physlib Cosmology Lean files, the FLRW API-map.md, and both repo trees are kept in audit-raw/ in this workspace, with the local names Physlib_Cosmology_<path with slashes as underscores>.

## Correction to the first plan

- The first plan said Physlib has no FLRW cosmology floor.
- That claim FAILED on the first test. The Physlib tree holds a Cosmology directory with 15 Lean files, 2907 lines, and 107 theorem and lemma lines.
- The plan changed. This run builds the abstract floor for the three items Physlib lacks: conformal time, distance duality, and inflation. The ladder records the change.

## Mathlib, what exists

- Tree at commit 02a839bc: 9534 blobs, 1372 trees, 10906 entries total, truncated false.
- Grep over all tree paths for cosm, Cosmolog, friedmann, Friedmann, flrw, FLRW, inflation, Inflation, redshift, Redshift, hubble, Hubble, de Sitter, DeSitter, darkEnergy, DarkEnergy found no match at all.
- The only relativ matches are unrelated: Mathlib/AlgebraicGeometry/RelativeGluing.lean, Mathlib/AlgebraicTopology/RelativeCellComplex files, Mathlib/Order/UpperLower/Relative.lean. None concern relativity.
- The only Schwarz match is Mathlib/Analysis/Complex/Schwarz.lean, which concerns complex analysis, not Schwarzschild.
- There is no Mathlib/Cosmology directory, no Mathlib/Relativity directory, and no Mathlib/Physics directory at this commit.

## Mathlib, candidate paths checked

- Mathlib/Cosmology/Basic.lean: HTTP 404, 0 lines. Full URL: https://raw.githubusercontent.com/leanprover-community/mathlib4/02a839bc624a28155c9f37ede1e7945c955633f4/Mathlib/Cosmology/Basic.lean
- Mathlib/Relativity/General/Basic.lean: HTTP 404, 0 lines. Full URL: https://raw.githubusercontent.com/leanprover-community/mathlib4/02a839bc624a28155c9f37ede1e7945c955633f4/Mathlib/Relativity/General/Basic.lean
- Mathlib/Analysis/Relativity/Basic.lean: HTTP 404, 0 lines. Full URL: https://raw.githubusercontent.com/leanprover-community/mathlib4/02a839bc624a28155c9f37ede1e7945c955633f4/Mathlib/Analysis/Relativity/Basic.lean
- Mathlib/Physics/Cosmology.lean: HTTP 404, 0 lines. Full URL: https://raw.githubusercontent.com/leanprover-community/mathlib4/02a839bc624a28155c9f37ede1e7945c955633f4/Mathlib/Physics/Cosmology.lean
- All four 404 bodies are the 14-byte text "404: Not Found".
- Control, a real path that does exist: Mathlib/Analysis/Calculus/FDeriv/Basic.lean, HTTP 200.
- Conclusion: Mathlib has no cosmology library, no relativity library, and no FLRW, Friedmann, Hubble, redshift, inflation, or dark energy path anywhere in the tree.

## Physlib, what exists

- Tree at commit 044fec03: 1816 blobs total, truncated false.
- The Cosmology directory holds 15 Lean files plus API-map.md, 16 files in all.
- Total lines across the 15 Lean files: 2907. Total theorem and lemma lines: 107.
- No file contains sorry or admit: grep over all 15 files found no match.
- Physlib/Relativity/General holds no files at all at this commit: the tree lists no path under that prefix.

- Physlib/Cosmology/Basic.lean, 51 lines, SHA256 69208c7baa81f7019ef63decc84c202de648ff87773caf7ac417a04c48cae53c
- Physlib/Cosmology/FLRW/API-map.md, 211 lines, SHA256 250ae98941a54941b2beec7086b36d609a803da534f0d1a916c8290707b6ecec
- Physlib/Cosmology/FLRW/Age.lean, 60 lines, SHA256 138d033fe20e10c9c7fe8a9f26eb9f586dca0a5b3bf363be2203d89a159894ff
- Physlib/Cosmology/FLRW/Basic.lean, 451 lines, SHA256 d146034d2e1ec573114cbe65d0e7ee8a36f0c887ab2af54f02cb9a28f91c1a46
- Physlib/Cosmology/FLRW/ConformalTime.lean, 37 lines, SHA256 3d04397f681c514625fee19fc3a6408909576420cb0b514acfb3b1fc5182e23e
- Physlib/Cosmology/FLRW/DeSitter.lean, 222 lines, SHA256 4e3db60dfacd2457eef63e965551da44960623b81b6eeaee3d64fa7fc77b65c5
- Physlib/Cosmology/FLRW/DensityParameters.lean, 153 lines, SHA256 139246538f569713d30a56848af64b0f28f4d98aa33e440341a62e18eeb6f36b
- Physlib/Cosmology/FLRW/Distances.lean, 276 lines, SHA256 aa6a6f5e24819a8057b5e4ff970bd296b44cf1058c3d23a231c9fae5ce3f7ae1
- Physlib/Cosmology/FLRW/EnergyConditions.lean, 105 lines, SHA256 ece5dcbb370b83c270fda8f30893f69854a4f2ba3e35922cf5cd3337479bbcdc
- Physlib/Cosmology/FLRW/FriedmannSolution.lean, 286 lines, SHA256 8613dd39b4ef224f203e6e538ce4ccb5b94e61548a7bd6297a4cb4cf35716a97
- Physlib/Cosmology/FLRW/MatterContent.lean, 385 lines, SHA256 342385bc50821f2abdf3d265b42d7a189aaa728e840cc90f357bd24fc764d657
- Physlib/Cosmology/FLRW/ReducedHubble.lean, 189 lines, SHA256 f6f7aade585fbbf45a08e4f7938d3204325cf15056fda4d935b336958a64f12d
- Physlib/Cosmology/FLRW/Solutions.lean, 455 lines, SHA256 dea6d687f00de587d68b73526d06c09e3fed00057a868f934b815c3acd82b919
- Physlib/Cosmology/FLRW/SpecificCases/EinsteinDeSitter.lean, 68 lines, SHA256 23247d93e1b682399576335f0f9c6677d0356f1a6f02b54f7f027f5415684857
- Physlib/Cosmology/FLRW/SpecificCases/PowerLaw.lean, 101 lines, SHA256 d733a1f0ebd02e581dfdc4e715721926ed771dd0054fc8ef4362259a64a262b2
- Physlib/Cosmology/FLRW/SpecificCases/RadiationDominated.lean, 68 lines, SHA256 e4b6b5718af511fe54d637aa752395a6451631387cb7fdb8e6ca0a2296c2c655

## Physlib, key identifiers by file

- Basic.lean (FLRW): SpatialGeometry S line 49, curvature line 101, structure FLRW line 128, structure CosmicFluid line 150, cosmologicalConstantDensity line 160, cosmologicalConstantPressure line 165, addCosmologicalConstant line 170, FirstOrderFriedmann line 310, SecondOrderFriedmann line 333, hubbleConstant line 344, decelerationParameter line 368, structure FriedmannSolution line 438.
- MatterContent.lean: ContinuityEquation line 97, continuityEquation_of_friedmann line 138, secondOrderFriedmann_of_continuityEquation line 163, barotropicPressure line 211, density_scaling line 234, density_scaling_dust line 288, density_scaling_radiation line 298, density_scaling_vacuum line 308.
- FriedmannSolution.lean: friedmannSolution_iff_addCosmologicalConstant line 78, decelerationParameter_eq_sum line 135, decelerationParameter_lambdaCDM line 173, deriv_scaleFactor_pos line 226, deriv_deriv_scaleFactor_nonpos line 252, lt_of_mem_I line 269, bddBelow_I line 280.
- Distances.lean: comovingDistance line 73, redshift line 101, one_add_redshift line 103, deriv_redshift line 108, properDistance line 145, hubbleRadius line 158, transverseComovingDistance line 176, particleHorizon line 234, eventHorizon line 240, particleHorizon_einsteinDeSitter line 244.
- DeSitter.lean: 9 theorem and lemma lines, de Sitter solution with cosmological constant.
- Solutions.lean: 23 theorem and lemma lines, power-law, radiation, Einstein-de Sitter, Milne, and Einstein static solutions.
- DensityParameters.lean: densityParameter line 77, densityParameter_addCosmologicalConstant line 104.
- EnergyConditions.lean: NullEnergyCondition line 57, WeakEnergyCondition line 61, StrongEnergyCondition line 65, DominantEnergyCondition line 70.
- Age.lean: age line 52, age_eq line 56.
- ReducedHubble.lean: 5 theorem and lemma lines, reduced Hubble function.
- SpecificCases: EinsteinDeSitter 2, PowerLaw 1, RadiationDominated 2 theorem and lemma lines.

## Physlib, what is absent

- Conformal time: ConformalTime.lean, 37 lines, holds only TODO items and no definitions or lemmas. Its TODO items name: conformal time eta with a d eta = dt, conformal Hubble factor H = a H, the FLRW metric in conformal time, the Friedmann and acceleration equations in conformal time, and the change of variables f' = a times the cosmic derivative of f.
- Distance duality: Distances.lean lines 267 to 275 list as TODO items: lookback time, luminosity distance d_L = (1 + z) r(chi), angular-diameter distance, Etherington distance-duality d_L = (1 + z)^2 d_A, and the low-redshift expansions of chi, d_L, and d_A in powers of z.
- Inflation: grep over all 15 Cosmology files for inflation and Inflaton found no match. No Physlib tree path holds the word Inflation. Inflation is absent from Physlib cosmology.
- Perturbation theory: Solutions.lean states that neither the curvature of the FLRW metric nor a perturbation theory of the Friedmann equations is available yet. The Milne curvature and the Einstein static instability are TODO items.
- Perfect-fluid stress-energy tensor: MatterContent.lean lists it as a TODO item.
- Present-day Hubble constant: Basic.lean line 353 lists H_0 as a TODO item, with H(a) and H(z).
- Einstein equations: Physlib defines the Friedmann equations as Props. It does not derive them from the Einstein field equations, and Physlib/Relativity/General holds no files.
- Conclusion: Physlib has a deep FLRW floor for the Friedmann equations, their solutions, redshift, horizons, and energy conditions. It has no conformal time, no distance duality, no inflation, no perturbation theory, and no Einstein-equation derivation.

## lean-geometry-pde, the floor below

- Local plan at ~/workspace/mathlib-geometry-plan-2026-11-26/PLAN.md, line 15: the end state is a Lean library where a researcher can write down a Lorentzian metric, compute its curvature, state the Einstein vacuum equations, state Kerr stability, and state a mass gap, with every definition checked by Lean.
- Line 36: a Lorentzian metric type does not exist in Mathlib.
- Lines 41 to 43: the plan ports a pseudo-Riemannian layer from Physicslib4, with a Lorentzian (0,2) tensor field and the Levi-Civita connection. The local repo holds lean-phase1/PseudoRiemannian.lean.
- Conclusion: the geometry floor is a plan in progress, not a finished library. This run does not build on it in Lean core; it builds the abstract cosmology layer that a Mathlib layer would need to state.

## Audit conclusion

- Mathlib has no cosmology library at all.
- Physlib has a deep FLRW floor, and it names its own gaps: conformal time, distance duality, lookback time, perturbation theory, the perfect-fluid stress-energy tensor, and H_0.
- This run builds the abstract floor for conformal time, distance duality, and inflation, the three items Physlib lacks entirely.
- This run proves nothing about the Einstein equations, Kerr stability, the Yang-Mills mass gap, or Navier-Stokes.
