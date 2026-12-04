# A matching threshold for the rotated surface code under circuit-level noise: Theorem 1.1, in Lean

This repository contains a Lean 4 proof, using Mathlib, of Theorem 1.1 of the paper *A matching threshold of 2×10⁻³ for
the rotated surface code under circuit-level noise*, version 4
([doi:10.5281/zenodo.23725694](https://doi.org/10.5281/zenodo.23725694); concept DOI of all versions
[10.5281/zenodo.23472225](https://doi.org/10.5281/zenodo.23472225)). In this proof Lean's kernel checks every
computation (`decide +kernel`). The paper's Lean development, part of its supplement, proves Theorems 1.1, 1.2 and 1.3,
and Theorem 8.1 for the models it certifies, each theorem in a kernel version and in a native version; this repository
contains the kernel version of Theorem 1.1. The `2×10⁻³` of the paper's title is the lower bound on the threshold that
its Theorem 1.2(b) proves for profile weights, a theorem that is not included here; Theorem 1.1 covers
`0 < p ≤ 1.04×10⁻³`.

Theorem 1.1 concerns the memory experiment of the rotated surface code of odd distance `d ≥ 3` over `T ≥ 1` rounds in
basis `Z` or `X`, with the eight-step syndrome-extraction circuit of the paper's Section 1.1, under circuit-level noise
in which every location fails independently with probability `p` (Section 1.2). The decoder returns a set `C` of edges
of the decoding graph of minimum weight whose boundary is the set of detectors that equal 1, with weights
`log((1 − r_e)/r_e)` for numbers `r_e` with `q_e(1 − q_e) ≤ r_e ≤ q_e`, where `q_e = c_e p` is the first-order edge
probability (`Model.q`), and predicts a logical flip if and only if `C` has an odd number of edges at the boundary
vertex `b₁` (Section 1.3). For `0 < p ≤ 1.04×10⁻³` the theorem bounds the probability that the decoder fails by
`((T + 1)(d + 1)/2) · 2√(c_max p/(1 − c_max p)) · λ^(d−1)/(1 − λ)` and by `0.104 (T + 1)(d + 1) λ^d/(1 − λ)`, where
`λ = 31√p` and `c_max = 154/15`.

The compared theorem is `QEC.Circ.thm11_circuit_kernel`. Its hypotheses are those of Theorem 1.1, and the Lean theorem
states the two bounds as two inequalities for `PfailExp d T B p r`, the probability that some set of edges of the
decoding graph of minimum weight with the observed boundary predicts the logical flip wrongly; a bound on `PfailExp`
therefore holds for every rule that selects such a set. Lean's kernel checks the proof, which uses only Lean's three
standard axioms. The paper is a preprint and has not been peer reviewed. The Lean proofs were written with the help of
generative AI tools (publicly available models). The author is responsible for the statement in `Challenge.lean` and for
its correspondence with the paper.

## Main statement

`Challenge.lean` copies the definitions that the statement uses from the modules named before each block, and states the
theorem with `sorry`. `Solution.lean` imports the theorem's proof, and `comparator.json` names the theorem.

| Lean | paper | file |
|---|---|---|
| `QEC.Circ.thm11_circuit_kernel` | Theorem 1.1, both bounds (each as an inequality for `PfailExp`; the inequality between them is not stated), for odd `d ≥ 3`, `T ≥ 1`, both bases, `0 < p ≤ 13/12500` and admissible weights | `QEC/Checks/Thm11V3.lean` |

The definitions (in `Challenge.lean`):

- the circuit (`QEC/Circuit/Frame.lean`, `Surface.lean`, `Fault.lean`, `Instance.lean`): the layout of the rotated
  surface code (`surf d`), Pauli frames and the eight steps of a round, the noise locations (`Loc d T`) with their
  outcomes (`Out`), the frame of each fault outcome, the detectors (`Det d T B`), and the circuit `circ d T B` with the
  signature, the logical effect and the edge of every outcome;
- the experiment (`QEC/Circuit/Record.lean`, which also gives the single-fault records used for the signatures,
  `Experiment.lean`, `Experiment2.lean`, `Consequences.lean`, `Final.lean`): the run of the circuit with the faults `ω`
  injected as frames (measurement errors as flips of the recorded outcomes), the detector values `physDet B ω` and the
  logical flip `physLog B ω` (computed as flips relative to the noiseless run, whose detectors and logical outcome are
  0: paper §1.1, computer-checked in its check V1 for `d ≤ 13` and `T ≤ 7`, and not proved in Lean), and the failure
  probability `PfailExp`;
- the noise and the decoder (`QEC/Prob/FaultModel.lean`, `QEC/Graph/Basic.lean`, `QEC/Decoder/Reduction.lean`,
  `QEC/Prob/Tilt.lean`, `QEC/Thm11/Main.lean`): the product distribution of the faults and `Pr`, the fault model
  `(circ d T B).model p` with its decoding graph (`Eg`) and edge probabilities (`q`), boundaries (`bd`), minimum-weight
  sets (`IsMinimizer`), admissible weights (`Admissible`), the weight `wt r = log((1 − r)/r)` and
  `aOf q = 2√(q/(1 − q))`.

Lean shares identical auxiliary match functions within one file, while each source module made its own. In
`Challenge.lean`, `set_option bootstrap.genMatcherCode false` on `endF` and `logPts` and on the inner match of
`faultFrame` gives these definitions the same match functions as in their source modules (comments in `Challenge.lean`);
apart from these options, the definitions are copied verbatim.

## Proof outline

The proof follows the paper's Sections 2-5. `thm11_circuit_of` (`QEC/Circuit/Final.lean`) proves Theorem 1.1 from two
computational ingredients, which the kernel checks: criterion (5.1) for the 58 node types of the two bases
(`checkAll_kernel` in `QEC/Criterion/TypeCheck.lean`, used through `check_kernel`), and the checks on the representative
instances (`repChecks_kernel`, assembled in `QEC/Checks/AllK.lean` from the 390 modules `QEC/Checks/F_*` and `T_*`,
each of which proves one check by `decide +kernel`).

## Trust base

Lean's kernel in Lean 4 `v4.35.0-rc3` (see `lean-toolchain`), Mathlib at the commit pinned in `lake-manifest.json`, and
the statement in `Challenge.lean` and the definitions that the statement uses. The only `sorry` term is the proof of the
theorem in `Challenge.lean`, and no Lean file of this repository declares an `axiom` or uses `native_decide` or
`implemented_by` outside comments and strings. `Axioms.lean` prints the axioms of the theorem: `propext`,
`Classical.choice` and `Quot.sound`. The definitions compute the detector values and the logical flip as flips relative
to the noiseless run; that these are the experiment's outcomes rests on the fact that without noise all detectors and
the logical outcome are 0 (paper §1.1; computer-checked for `d ≤ 13` and `T ≤ 7` in the paper's check V1), which Lean
does not prove.

## Building

```sh
lake exe cache get     # Mathlib's build products
lake build             # about 1 h 12 min on 16 CPUs
lake env lean Axioms.lean
```

In a clean build of this repository's modules on 16 CPUs (1 h 12 min), with Mathlib's build products already in place,
the largest process used 11.8 GB, and all processes of the build together peaked at about 11.9 GB (summed proportional
set sizes, which count shared pages once and were sampled every 2 seconds); memory figures here are in decimal GB. The
check modules build in a fixed order: they import one another in three chains (build order only), so that at most two of
them build at the same time, and the 16 modules that needed the most memory in the supplement's build log (13.6 to 13.9
GB each there) build one at a time after all the others.

## Comparator

`lake comparator` (with `comparator.json`) builds and exports `Challenge` and `Solution`. It checks that the statement
and the definitions that the statement uses are identical in both exports and that only the permitted axioms occur, and
it replays the Solution export through nanoda and Lean's kernel. On 16 CPUs, with the project's modules already built,
it accepted the solution after 2 h 15 min, and its processes peaked at about 19.2 GB (summed proportional set sizes, as
for the build). This peak is more than the 16.8 GB of the GitHub-hosted runner of one run of Palomar's preflight
workflow; Palomar's own runs use runners labelled `palomar-namespace-16x32-v1` by default. After Lean's kernel and
nanoda, which are the mandatory checkers, Palomar's verification (pipeline commit `351a8fd`) also replays the export
through a third checker, con-ron, with 2 workers and a limit of 30 minutes; if con-ron times out or is stopped for lack
of memory (an OOM kill or resource ceiling recorded by Palomar's supervisor), Palomar records a capacity decline, which
is a warning and does not fail the verification (a rejection, or a stop that Palomar does not recognize as a support or
capacity decline, fails it). With 2 workers on the export of the Solution's theorem (in con-ron's default mode,
`--verified`), the Lean toolchain's con-ron had not finished on our machine after 45 minutes, when it was stopped; it
had used about 36.6 GB (summed proportional set sizes; maximum resident set size 37.6 GB). Palomar runs a separately
supplied con-ron, which was not tested here; it is expected to exceed its time or memory limit as well, so that the
verification would rest on Lean's kernel and nanoda (none of these steps was tested on Palomar's runners).

## Negative controls

`lake comparator` rejects a Solution in which one of the 390 checks (`fl_Z_13_1_5` in `QEC/Checks/F_Z_13_1_5.lean`) is
proved by `sorry` ("Illegal axiom detected: 'sorryAx'"), a Challenge in which the statement allows `p ≤ 13/1250` instead
of `p ≤ 13/12500` ("Challenge and solution theorem statement do not match: 'QEC.Circ.thm11_circuit_kernel'"), and a
Challenge whose copy of `aOf` is `3√(q/(1 − q))` instead of `2√(q/(1 − q))` ("Const does not match between challenge and
target 'QEC.aOf'").

## Provenance

This repository is derived from the Lean sources in version 4 of the paper's supplement
([doi:10.5281/zenodo.23749989](https://doi.org/10.5281/zenodo.23749989), directory `lean4` of the archive
`qec-threshold-supplement-v4.zip`; concept DOI of all versions
[10.5281/zenodo.23472227](https://doi.org/10.5281/zenodo.23472227)). The paper's section *Code and data* cites version 3
([doi:10.5281/zenodo.23498518](https://doi.org/10.5281/zenodo.23498518)), whose `lean4` directory differs from that of
version 4 only in its `README.md`. This repository contains the import closure of `QEC/Checks/Thm11V3.lean`: 432 modules
of the supplement, placed under their module names. The supplement's other modules are left out.

For the Palomar registry:

- every source file taken from the supplement was ported to Lean's module system: each file starts with a `module`
  header, imports modules with `public import` (the build-order imports below are plain imports) and opens an
  `@[expose] public section`;
- in `QEC/Criterion/TypeCheck.lean`, `checkAll_native`, which the supplement proves by `native_decide`, is proved by
  `checkAll_kernel` instead (and moved after it), and the module docstring says so; `QEC/Circuit/Final.lean`
  (`check_native`), `QEC/Thm11/Main.lean` (`thm11_native`) and `criterion_types_native` in `TypeCheck.lean` itself use
  `checkAll_native`, and the supplement's circuit-level native Theorem 1.1 (`QEC/ChecksN/Thm11V2.lean`) is not part of
  this repository;
- in `QEC/Circuit/Experiment.lean`, the two cases of `runInj` are written in the other order, so that its auxiliary
  match function differs from those of `accZ` and `Event.endF` (in one file Lean would reuse that of `accZ`, and the
  second cache key that `set_option bootstrap.genMatcherCode false` gives is taken by `endF`);
- 388 of the 390 check modules have build-order imports (above): each imports the module before it in its chain, except
  `F_X_13_1_2`, the first of the third chain, which imports the last modules of the other two;
- nothing else in the proofs changed; the docstrings of the supplement's modules are unchanged apart from that of
  `TypeCheck.lean`, so that `QEC/Thm11/Main.lean` still says that `thm11_native` uses `native_decide` and
  `QEC/Checks/Thm11V3.lean` writes the two bounds as a chain, and some docstrings that `Challenge.lean` copies describe
  their definitions loosely, among them those of `Det.pos`, `physOut` and `physFin` (`Det.pos` gives the position of a
  detector only, and `physOut` and `physFin` are flips relative to the noiseless run);
- `lean-toolchain` and `lake-manifest.json` are the supplement's; `lakefile.toml` no longer has the library `QECComp`,
  defines the library `QEC` as the modules under `QEC/` and gains the libraries `Challenge` and `Solution`;
  `Challenge.lean`, `Solution.lean`, `comparator.json`, `Axioms.lean`, `formalization.yaml`, `CITATION.cff`,
  `.gitignore`, `.github/workflows/palomar-preflight.yml` and this README were written for this repository, and
  `LICENSE` is the licence file of the supplement's `lean4` directory.

## Citation and licence

Please cite the paper (T. S. Tomar, *A matching threshold of 2×10⁻³ for the rotated surface code under circuit-level
noise*, Zenodo, [doi:10.5281/zenodo.23472225](https://doi.org/10.5281/zenodo.23472225)). The repository is licensed
under the Apache License 2.0 (`LICENSE`), which is also the licence of the supplement's formal proofs according to the
supplement's README (the supplement's Zenodo record lists CC BY 4.0, which the README applies to the paper, the
certificates and the outputs).
