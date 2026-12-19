# PaviotBridgesProofs

Lean 4 verification of T. Paviot, V. Fortineau and S. Lamouri, *Toposes as Bridges for Verifying
Semantic Interoperability Across Lifecycle Bill-of-Materials Views*,
[arXiv:2612.25357v1](https://arxiv.org/abs/2612.25357v1) (2026), built on
[Mathlib](https://github.com/leanprover-community/mathlib4). The layout follows
[mycaule/lean-verifications](https://github.com/mycaule/lean-verifications).

## What is checked

The paper encodes data schemas as geometric theories and checks correspondences between them
with Z3. Its Z3 scripts are not public, so the checks are restated from the axioms and
interpretations the paper prints, as theorems about all structures in `Type` (models in `Set`).

| Paper | Lean | Status |
|---|---|---|
| Proposition 5.1, `𝕋_B`-Mod ≃ `𝕋_A`-Mod | `flatten_isEquivalence`, `nonempty_equivalence` | proved in `Set` |
| Proposition 5.1 in a category | `Categorical.flatten_isEquivalence`, `Categorical.nonempty_equivalence` | proved in every category with effective-epi/mono factorisations (every regular category, `Type`) |
| "Minimal restoring extension" | `Categorical.fd_of_restoring`, `Categorical.of_fd_of_flatten` | proved for classes of models; the subtopos statement is not |
| Appendix A, steps 1–3 | `fd_flatten`, `granularize`, `flattenGranularizeIso`, `granularizeFlattenIso` | proved in `Set` |
| Section 5.2.4, the FD as restoring axiom | `exists_iso_flatten_iff`, `exists_normalization_iff` | proved |
| "Depends essentially" on FD, injectivity, surjectivity | `not_exists_iso_flatten_fdCounterexample`, `not_fd_flatten_of_not_injective`, `flatten_eq_of_not_surjective` | proved |
| Table 14, pedagogical Tests 1–7 | `test1_consistent` … `test7_density_coherence` | proved |
| Tables 8, 9, 15, industrial B2, B5, B7, C3, C6, D1, D2, D4, D5, D7 | `Industrial.*` | proved from the printed axioms (C6 on the bridged fragment) |
| Proposition 5.1 in every Grothendieck topos | | follows once Mathlib proves that a topos is regular (listed there as future work) |
| Classifying toposes, subtopos lattice, Appendix A's definitional extension | | not formalised |
| Section 7, NIST coverage study | | not formalised (data study) |

Details, divergences and the review are in [`docs/paviot-2026/`](docs/paviot-2026/README.md).

## Layout

- `PaviotBridges/Paviot2026/`: the library.
  - `PartMaterial.lean`: Section 5 and Appendix A, in `Set`.
  - `Categorical.lean`: Section 5 and Appendix A in a category.
  - `PedagogicalChecks.lean`: Table 14.
  - `Industrial.lean`: Section 6.
- `PaviotBridges/SBOM/Basic.lean`: a first SPDX ↔ CycloneDX bridge for the software bills of materials of the Cyber Resilience Act (issue #2).
- `PaviotBridges/SBOM/Requests.lean`: the SBOMs of `requests` 2.34.2 and of the nginx 1.27.3 image from Syft; the TLS library missing from the first, the native OpenSSL of the second; counts from `scripts/sbom_compare.py`
- `PaviotBridges/SBOM/Vex.lean`: when a component proof applies to an SBOM entry, and when a VEX statement may cite it (issue #3)
- `Challenge.lean`: the trusted statements, written with Mathlib alone and left unproved.
- `Solution.lean`: the same statements, proved through the library. `lake comparator`
  (`comparator.json`) checks that they match and use only `propext`, `Quot.sound` and
  `Classical.choice`.
- `scripts/CheckAxioms.lean`: the axiom check run by the CI.

## Relation to other libraries

lean-pool's `ToposTheoreticBridges` (classifying toposes of geometric theories, Caramello's
bridges) and the `lean/bridges` examples of
[Commutator-IO/grothendieck-project](https://github.com/Commutator-IO/grothendieck-project/tree/main/lean/bridges)
work with one-sorted first-order languages (Mathlib's `FirstOrder.Language`). The paper's theories
are many-sorted, so this first version states their models directly as Lean structures and
works in `Set`. Moving the Part–Material theories onto lean-pool's syntax, to prove Proposition 5.1
at the level of classifying toposes, is open work.

## Build

```bash
lake exe cache get
```

```bash
lake build
```

Every warning is an error (`warningAsError`), so a `sorry` outside `Challenge.lean` fails the
build. The CI (`.github/workflows/build.yml`) builds, checks axioms and runs the comparator on a
GitHub-hosted runner.
