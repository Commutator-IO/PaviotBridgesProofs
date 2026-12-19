# PaviotBridgesProofs

Lean 4 verification of T. Paviot, V. Fortineau and S. Lamouri, *Toposes as Bridges for Verifying
Semantic Interoperability Across Lifecycle Bill-of-Materials Views*,
[arXiv:2612.25357v1](https://arxiv.org/abs/2612.25357v1) (2026), built on
[Mathlib](https://github.com/leanprover-community/mathlib4).

## The idea in plain terms

When two programs describe the same thing with different schemas, one can prove exactly when
data passes from one to the other without loss. When that condition fails, the translation
loses information silently.

**For a data engineer.** Take a flat table `parts(part, material, density)` and a normalised pair
`parts(id, material_id)`, `materials(id, density)`. Going from normalised to flat is a join and
always works. Going from flat to normalised works only if each material has a single density:
the functional dependency `material → density`, as in third normal form. The paper says that this
dependency, no more and no less, makes the two schemas describe the same thing. This repository:

- proves it in Lean for all data, where the paper ran Z3 on test cases;
- shows what breaks when each assumption is dropped. Without unique designations, the join can
  produce inconsistent rows. A material used by no part disappears from the flat view;
- applies the same reasoning to software bills of materials. SPDX and CycloneDX are two schemas
  of one object, and the proofs list what is lost between them, such as services or some
  distinctions of the vulnerability (VEX) statements.

**For a structural engineer.** In an IFC model each beam carries its profile (IPE 300) and
steel grade (S355), with its area and yield strength copied onto the element. The analysis
program has bars pointing to a section table and a material table. The model converts without
error only if two members of the same grade have the same yield strength, and two members of the
same profile have the same area. If one S355 beam says 355 MPa and another 345, the conversion
must be refused, not rounded silently. The proofs show that:

- this condition is sufficient and necessary;
- once it holds, the Eurocode check (here the cross-section resistance in compression,
  N ≤ A·f_y/γ_M0) gives the same verdict on the BIM model and on the analysis model;
- some elements of the BIM model, such as cladding, have no analytical bar. This is not an
  error, but it is an assumption of the conversion and has to be written down.

On a portal frame in IPE 300 S355, a column at 1200 kN passes and at 2000 kN fails, in both
models. Buckling and bending are not modelled yet.

**Why it matters.** Such conversions are usually validated by tests on a few cases. Here they are
proved correct for every input that meets the condition, and the assumptions are listed
explicitly, in the spirit of a design calculation note that a machine has checked.

## What is checked

The paper encodes data schemas as geometric theories and checks correspondences between them
with Z3. Its Z3 scripts are not public, so the checks are restated from the axioms and
interpretations the paper prints, as theorems about all structures in `Type` (models in `Set`).

| Paper | Lean | Status |
|---|---|---|
| Proposition 5.1, `𝕋_B`-Mod ≃ `𝕋_A`-Mod | `flatten_isEquivalence`, `nonempty_equivalence` | proved in `Set` |
| Proposition 5.1 in a category | `Categorical.flatten_isEquivalence`, `Categorical.nonempty_equivalence` | proved in every category with effective-epi/mono factorisations (every regular category, `Type`) |
| "Minimal restoring extension" | `Categorical.fd_of_restoring`, `Categorical.of_fd_of_flatten` | proved for classes of models |
| Section 5.2.4, `𝓔_{𝕋_A}` the largest subtopos of `𝓔_{𝕋_{A'}}` where the FD holds | `Classifying.fd_largestSubtopos` | proved, with lean-pool's classifying sites |
| `𝕋_{A'}`, `𝕋_A`, `𝕋_B` as geometric theories | `Classifying.isSetModel_encA_iff`, `Classifying.decModelA`, `Classifying.isSetModel_encB`, `Classifying.decModelB` | one-sorted encodings; set-models correspond both ways |
| Proposition 5.1 between classifying toposes | `ClassifyingUnconditional.moritaEquivalent_TA_TB`, `ClassifyingUnconditional.exists_orderIso_quotients_TA_TB`, `ClassifyingMorita.moritaEquivalent_TA_TB_of_translations` | proved: `MoritaEquivalent TA TB`, through translations between one-sorted models natural in the topos (encode, decode, flatten) |
| Appendix A, steps 1–3 | `fd_flatten`, `flatten`, `granularize`, `flattenGranularizeIso`, `granularizeFlattenIso`, `flattenEquivalence`, `flattenGranularizeAdjunction` | proved in `Set`: `F` and `G` are functors forming an adjoint equivalence |
| Section 5.2.4, the FD as restoring axiom | `exists_iso_flatten_iff`, `exists_normalization_iff` | proved |
| "Depends essentially" on FD, injectivity, surjectivity | `not_exists_iso_flatten_fdCounterexample`, `not_fd_flatten_of_not_injective`, `flatten_eq_of_not_surjective` | proved |
| Table 14, pedagogical Tests 1–7 | `test1_consistent` … `test7_density_coherence` | proved |
| Tables 8, 9, 15, industrial B2, B5, B7, C3, C6, D1, D2, D4, D5, D7 | `Industrial.*` | proved from the printed axioms (C6 on the bridged fragment) |
| Proposition 5.1 in every Grothendieck topos | `Classifying.nonempty_equivalence_sheaf`, `Classifying.exists_iso_flatten_iff_sheaf` | proved for sheaves on any small site, through lean-pool's `regular_sheaf` |
| Appendix A's common definitional extension | `PreModelC.extA_iff_extB`, `ModelC.equivB`, `ModelC.toModelB_toModelC`, `ModelC.forgetA_isEquivalence`, `ModelC.equivA`, `ModelA.extend`, `ModelC.forgetAIso` | proved in `Set`: the two extensions have the same models, and each reduct is an equivalence; preservation of classifying toposes (Johnstone 2002) not formalised |
| Section 7, NIST coverage study | | not formalised (data study) |

Details, divergences and the review are in [`docs/paviot-2026/`](docs/paviot-2026/README.md).

## Layout

- `PaviotBridges/Paviot2026/`: the library.
  - `PartMaterial.lean`: Section 5 and Appendix A, in `Set`.
  - `Categorical.lean`: Section 5 and Appendix A in a category.
  - `Classifying.lean`: the theories of Section 5 as geometric theories of lean-pool, their
    classifying toposes, and the FD as a subtopos.
  - `ClassifyingMorita.lean`: toward the Morita equivalence of `𝕋_A` and `𝕋_B`: the reduction
    to translations natural in the topos, and the decoding of one-sorted models in a sheaf topos.
  - `DisjointCover.lean`: a finite family of pairwise disjoint subobjects covering an object
    presents it as their coproduct, in an extensive balanced category with images.
  - `ClassifyingEncode.lean`: the encoding of a many-sorted structure as a one-sorted one, the
    coproduct of its sorts, and the proof that it is a model of `𝕋_A` (of `𝕋_B`).
  - `ClassifyingRoundTrip.lean`: decoding an encoding, and encoding a decoding, give the model
    back.
  - `ClassifyingCongr.lean`: encoding and decoding respect isomorphisms.
  - `ClassifyingNatural.lean`: the image of a many-sorted structure under a functor, and decoding
    commutes with inverse images.
  - `ClassifyingUnconditional.lean`: encoding commutes with inverse images, the translations
    between `𝕋_A` and `𝕋_B` in every sheaf topos, and the Morita equivalence of `𝕋_A` and `𝕋_B`.
  - `PedagogicalChecks.lean`: Table 14.
  - `Industrial.lean`: Section 6.
- `PaviotBridges/Hua/`: extensions that are not in the paper (they reuse its Part–Material
  lemma but are not claims of Paviot et al.).
  - `SBOM/Basic.lean`: an SPDX ↔ CycloneDX bridge for the software bills of materials of the
    Cyber Resilience Act (issue #2).
  - `SBOM/Requests.lean`: the SBOMs of `requests` 2.34.2 and of the nginx 1.27.3 image from Syft;
    counts from `scripts/sbom_compare.py`.
  - `SBOM/Data/Requests.lean`, `SBOM/Data/Nginx.lean`: the package lists and dependency edges of
    both SBOMs, SPDX and CycloneDX, written by `scripts/sbom_to_lean.py` from Syft's JSON files
    (those of `requests` are in `data/sbom/`).
  - `SBOM/RealDocs.lean`: on these data, checked by the kernel: both formats list the same
    package URLs (the SPDX file of the image adds the image's own) and the same dependency edges,
    the package-URL dependency holds in each, and the counts (6 and 4; 151, 150 and 400).
  - `SBOM/Data/NginxTrivy.lean`, `SBOM/ToolPair.lean`: the same image read by Trivy 0.77.0, and
    the comparison with Syft: the package URL is not a shared key (32 of 149 agree as strings), the
    name and version are; Trivy's 320 edges are among Syft's 400.
  - `SBOM/Vex.lean`: when a component proof applies to an SBOM entry, and when a VEX statement
    may cite it (issue #3).
  - `SBOM/Nginx2Root.lean`: what a bill of materials decides about CVE-2026-123007 (NGINX2Root):
    version, HTTP/2 and patch status are all needed.
  - `Eurocode/`: a BIM ↔ structural-analysis bridge, EN 1993-1-1 cross-section checks and a
    steel portal frame (issue #1; see `docs/eurocode/README.md`).
  - `Eurocode/Data/RfemDemo.lean`: the materials, profiles and bars of a public IFC4 file (the
    MIT-licensed RFEM 6 example `Mymodel.ifc` of Dlubal Software, pinned by commit and SHA-256),
    written by `scripts/ifc_to_lean.py` from the STEP text; the IFC file itself is not kept.
  - `Eurocode/RealIfc.lean`: on these data, checked by the kernel: the 39 bars as a `BimModel`,
    the profile name determines the area and the material name the Young modulus, so the
    analytical tables exist (`exists_tables_iff`); the file gives no yield strength, and one
    profile (`UU 150/75/125/8/6/12/0/0`, used by one bar) has no number for two dimensions.
  - `Process/Alkylation.lean`: a refinery stream. The alkylation `i-C₄H₁₀ + C₄H₈ → C₈H₁₈`
    balances every element, and an element balance gives the mass balance whatever the atomic
    masses; molar masses come from a table keyed by formula, but isobutane and n-butane share
    C₄H₁₀, so no formula-keyed table carries what tells them apart (the tertiary carbon where the
    reaction takes place).
- `Challenge.lean`: the trusted statements, written with Mathlib alone and left unproved.
- `Solution.lean`: the same statements, proved through the library. `lake comparator`
  (`comparator.json`) checks that they match and use only `propext`, `Quot.sound` and
  `Classical.choice`.
- `scripts/CheckAxioms.lean`: the axiom check run by the CI.
- `scripts/fdcheck.py`, `tests/`: the checks of the article on real files, without Lean (below).

## Use it without Lean

An engineer does not need to write proofs to use the method. `scripts/fdcheck.py` runs the
article's checks on real files, with Python's standard library only, and reports each offending
key with its rows and the theorem that justifies the check (a link to the file and line at a
pinned commit). The exit code is 0 when every check passes and 1 otherwise, so the tool can gate a
pipeline; `--json` gives a machine-readable report.

```
python3 -I scripts/fdcheck.py Mymodel.ifc
python3 -I scripts/fdcheck.py requests.spdx.json requests.cdx.json
python3 -I scripts/fdcheck.py sections.csv --key profile --value area
python3 -I scripts/fdcheck.py data/alkylation/feed.csv --balance nu --key formula --value component
```

On an IFC model it checks that the profile name determines the section and the material name the
material properties (`BimModel.exists_tables_iff`), that each bar is swept from its material
profile, that the profiles in use have every dimension, and that the materials state a strength.
On Dlubal's `Mymodel.ifc` the last two fail, as `RealIfc` proves. On an SPDX and a CycloneDX
document of the same artefact it checks the package-URL dependency of each
(`SpdxDoc.exists_componentTable_iff`) and compares their package URLs and dependency edges. On a
CSV table it checks any functional dependency given by `--key` and `--value`, and with
`--balance COLUMN` that the reaction with these stoichiometric coefficients balances every
element of the `formula` column (`Process.mass_balanced_of_balanced`). On the alkylation feed
the balance passes and `formula -> component` fails on isobutane and n-butane. Manifests and
lockfiles come with #12.

An IFC bar without a profile set takes the profile its geometry sweeps (through shared
representations, as Revit exports them) and its directly associated material; bars with neither
are reported, and `bars` / `bars_with_profile_set` in the report say how much the checks covered.

**Corpus.** `scripts/corpus.py fetch DIR` downloads 50 public IFC files and runs
[Syft](https://github.com/anchore/syft) on 20 container images, each pinned in `data/corpus/`
(repository and commit, or image digest); `scripts/corpus.py run DIR` runs `fdcheck` on all of
them and prints one CSV line per file. The files are not redistributed. Results (Table 1 of the
article): of the 25 IFC files with bars, 14 have bars with no profile to key a section table, 24
have materials without a strength (the other has no material), and one breaks the profile-name
dependency (`30mm_Square` names a rectangle and an arbitrary outline); the 20 pairs of bills all
agree on dependency edges and differ only by the image itself, listed in SPDX alone.

The tool is outside the proofs, as the parsing scripts are: the Lean files prove that the checks
are the right ones (when they pass the translation loses nothing, when they fail no translation is
correct), not that this script runs them correctly. Tests: `python3 -I -m unittest discover -s
tests`, with `FDCHECK_IFC` set to the IFC file for its test; the `fdcheck` workflow runs them.

## Module dependencies

Arrows go from a module to the modules it imports. Every module imports Mathlib (v4.36.0), so Mathlib is left out of the graph. The root `PaviotBridges.lean` imports every leaf, and `Solution.lean` imports the root.

```mermaid
flowchart BT
  LP["lean-pool @ 14aa6ad<br/>ClassifyingTopoi: TypeSemantics,<br/>Quotients, Bridges, Unconditional"]
  VS["Vendor.SheafRegular<br/>(lean-pool PR 1429, copied until merged)"]
  subgraph P["Paviot2026 — the paper"]
    PM[PartMaterial]
    PC[PedagogicalChecks]
    CT[Categorical]
    CL[Classifying]
    CM[ClassifyingMorita]
    DC[DisjointCover]
    CE[ClassifyingEncode]
    CR[ClassifyingRoundTrip]
    CC[ClassifyingCongr]
    CN[ClassifyingNatural]
    CU[ClassifyingUnconditional]
    IN[Industrial]
  end
  subgraph H["Hua — extensions"]
    EB[Eurocode.Basic]
    ES[Eurocode.Steel]
    EP[Eurocode.PortalFrame]
    DF[Eurocode.Data.RfemDemo]
    RI[Eurocode.RealIfc]
    SB[SBOM.Basic]
    SV[SBOM.Vex]
    SR[SBOM.Requests]
    VB[SBOM.VexBridge]
    NR[SBOM.Nginx2Root]
    DR[SBOM.Data.Requests]
    DN[SBOM.Data.Nginx]
    RD[SBOM.RealDocs]
    DT[SBOM.Data.NginxTrivy]
    TP[SBOM.ToolPair]
    PA[Process.Alkylation]
  end
  PC --> PM
  CL --> PM
  CL --> CT
  CL --> LP & VS
  CM --> CL
  CE --> CM & DC
  CR --> CE
  CC --> CR
  CN --> CC
  CU --> CN
  EB --> PM
  ES --> EB
  EP --> ES
  RI --> EB & DF
  IN --> PM
  SB --> PM
  SR --> SB
  SR --> SV
  RD --> SB & SR & DR & DN
  VB --> SV
  TP --> RD & DT
  PA --> PM
  Challenge[Challenge.lean<br/>Mathlib only]
```

What the graph shows:

- `PartMaterial` holds `exists_normalization_iff`. Six modules reuse it: `PedagogicalChecks`, `Classifying`, `Industrial` (the engineering view as a normalised table), `Eurocode.Basic` (twice, for grade and profile), `SBOM.Basic` (for the package URL) and `Process.Alkylation` (for the formula).
- `Categorical` (Proposition 5.1 in a category with effective-epi/mono factorisations) and `Industrial` (the solver checks of Section 6) depend on Mathlib alone. `Categorical` does not import `PartMaterial`; its `Type` instance covers the set case independently.
- `Classifying` and the `Classifying*` modules built on it are the only modules that depend on lean-pool, and through lean-pool on Tau Ceti (aa3cfad). `Classifying` uses `exists_isClassifyingSite`, `IsClassifyingSite.quotient`, `quotientTopology`, `quotientTopology_le_iff`, `CatStructure.isModel_map_iff_isIso`, `isSheaf_rightAdjoint_of_isModel`, `MoritaEquivalent` and `exists_orderIso_quotients_of_moritaEquivalent`. It imports `Categorical` and `Vendor.SheafRegular` (a sheaf topos is a regular category; lean-pool's `regular_sheaf`, copied until its PR merges), so Proposition 5.1 holds for many-sorted models in every sheaf topos. `ClassifyingMorita` builds on it toward the Morita equivalence, which the chain `ClassifyingEncode`, `ClassifyingRoundTrip`, `ClassifyingCongr`, `ClassifyingNatural`, `ClassifyingUnconditional` completes. `DisjointCover` depends on Mathlib alone.
- `Challenge.lean` imports Mathlib alone, so the comparator covers the statements about sets and categories. It does not cover those of `Classifying` or of `Hua/`.

## Relation to other libraries

[lean-pool](https://github.com/LeanPool/lean-pool) is a dependency, pinned in `lakefile.toml`
with its Tau Ceti. `Classifying.lean` uses its `ToposTheoreticBridges.ClassifyingTopoi`: geometric
theories over Mathlib's one-sorted `FirstOrder.Language`, their categorical semantics, classifying
sites (`exists_isClassifyingSite`), Morita equivalence, and the topology classifying a quotient
(`quotientTopology`, `quotientTopology_le_iff`, `isSheaf_rightAdjoint_of_isModel`). The paper's
theories are many-sorted; they are encoded with one predicate per sort, and the encodings are
checked against the many-sorted structures of `PartMaterial.lean`. lean-pool has no public cache:
its modules are compiled in the CI, which keeps `.lake` between runs.

The `lean/bridges` examples of
[Commutator-IO/grothendieck-project](https://github.com/Commutator-IO/grothendieck-project/tree/main/lean/bridges)
are not used.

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
