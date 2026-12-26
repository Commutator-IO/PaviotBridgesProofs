# Paviot, Fortineau and Lamouri 2026

T. Paviot, V. Fortineau, S. Lamouri, *Toposes as Bridges for Verifying Semantic Interoperability
Across Lifecycle Bill-of-Materials Views*, arXiv:2612.25357v1, 15 December 2026, 49 pages,
cs.AI. Read from the arXiv source (`toposes-arxiv.tex`) and the PDF.

The paper is mostly an engineering workflow. Its mathematical content is Section 4 (foundations,
stated with citations), Section 5 with Proposition 5.1 and its proof in Appendix A, and the Z3
checks of Sections 5–6 (Tables 8, 9, 14, 15, 18). Section 7 is a data-coverage study on NIST
lifecycle data and has nothing to prove.

## Setting

Models are taken in `Set` (Lean's `Type`): a model of a many-sorted theory is a Lean structure
with one type per sort and one function per function symbol, and a homomorphism is one map per
sort commuting with every function symbol. The axioms are fields of the structure. `Classifying.lean`
encodes the theories one-sorted in lean-pool's geometric logic and works with their classifying
sites; see the main README.

The Z3 scripts of Appendix B are not public. Each solver verdict is restated from the axioms and
interpretations the paper prints: a `sat` check becomes an explicit model, an `unsat` check a
theorem about every structure.

## Section 5: the Part–Material example

`𝕋_A`: sorts Part, String, Real; `pid`, `pname`, `mat_desig`, `manuf` : Part → String;
`mat_density`, `mass` : Part → Real; axiom (FD)
$$\mathsf{mat\\_desig}(p_1) = \mathsf{mat\\_desig}(p_2) \vdash_{p_1,p_2} \mathsf{mat\\_density}(p_1) = \mathsf{mat\\_density}(p_2).$$

`𝕋_B`: sorts Part, Material, String, Real; `part_mat` : Part → Material, `designation`,
`density` on Material; axioms `designation` injective and `part_mat` surjective.

| Item | Statement | Lean (`PaviotBridges.Paviot2026`) | Status |
|---|---|---|---|
| Prop. 5.1 | $\mathbb T_B\text{-Mod} \simeq \mathbb T_A\text{-Mod}$ | `flatten_isEquivalence`, `nonempty_equivalence` | proved in `Set` |
| App. A, step 1 | flattening satisfies FD | `PreModelB.fd_flatten`, `flatten` | proved |
| App. A, step 2 | granularization is a model of `𝕋_B` | `ModelA.granularize` | proved |
| App. A, step 3(a) | $F \circ G \cong \mathrm{Id}$ | `flattenGranularizeIso` | proved |
| App. A, step 3(b) | $G \circ F \cong \mathrm{Id}$ | `granularizeFlattenIso`, `exists_equiv_range` | proved |
| Prop. 5.1 in a category | $\mathbb T_B\text{-Mod}(\mathcal C) \simeq \mathbb T_A\text{-Mod}(\mathcal C)$ | `Categorical.flatten_isEquivalence`, `Categorical.nonempty_equivalence` | proved when every morphism of $\mathcal C$ factors as an effective epi followed by a mono (every regular category, `Type`) |
| App. A, step 2 in a category | FD ⇔ the density factors through the image of the designation | `Categorical.PreModelA.fd_iff_exists_factor` | proved |
| §5.2.4 in a category | FD is the restoring axiom | `Categorical.exists_iso_flatten_iff` | proved |
| Prop. 5.1 in a Grothendieck topos | | `Classifying.nonempty_equivalence_sheaf`, `Classifying.exists_iso_flatten_iff_sheaf` | proved for sheaves on any small site, through lean-pool's `regular_sheaf` |
| App. A, topos part | definitional extensions preserve classifying toposes | | not formalised |
| Prop. 5.1 between classifying toposes | $\mathcal E_{\mathbb T_A} \simeq \mathcal E_{\mathbb T_B}$ | `ClassifyingMorita.moritaEquivalent_TA_TB` | proved, through translations between one-sorted models (encode, decode, flatten), the encodings being lean-pool's |
| §5, encodings | $\mathbb T_{A'}$, $\mathbb T_A$, $\mathbb T_B$ as geometric theories | `Classifying.isSetModel_encA_iff`, `Classifying.decModelA`, `Classifying.isSetModel_encB`, `Classifying.decModelB` | one-sorted; set-models correspond both ways |
| §5.2.4 | FD is the restoring axiom | `exists_iso_flatten_iff`, `exists_normalization_iff` | proved |
| Prop. 5.1, "depends essentially" | each of the three axioms is needed | `not_exists_iso_flatten_fdCounterexample`, `not_fd_flatten_of_not_injective`, `flatten_eq_of_not_surjective` | proved |
| §4.5, §5.2.4 | FD is the minimal restoring condition, for classes of models | `Categorical.fd_of_restoring`, `Categorical.of_fd_of_flatten` | proved |
| §5.2.4 | $\mathcal E_{\mathbb T_A}$ is the largest subtopos of $\mathcal E_{\mathbb T_{A'}}$ in which the FD holds | `Classifying.fd_largestSubtopos` | proved; "equivalent to $\mathcal E_{\mathbb T_B}$" by the row on Prop. 5.1 between classifying toposes (see review, M2) |

## Table 14: the pedagogical checks

| Test | Z3 | Lean | Status |
|---|---|---|---|
| 1 | sat | `test1_consistent` | model given |
| 2 | unsat | `test2_fd_structural` | proved |
| 3 | unsat | `test3_roundTrip_A`, `test3_roundTrip_B` | proved |
| 4a | sat | `test4a_fd_violation` | model given |
| 4b | unsat | `test4b_no_bridge` | proved |
| 5 | sat | `test5_two_materials` | model given |
| 6 | sat | `test6_restricted_bridge` | proved for every structure |
| 7 | unsat | `test7_density_coherence` | proved, with surjectivity of `part_mat` |

## Section 6: the industrial bridges

Only the printed symbols and axioms are formalised (`PaviotBridges.Paviot2026.Industrial`): TE-1,
TE-2, TE-3, TE-5, axioms (1) and (2), B1, B2, B3, B5, B6, B9 of Table 7, and C1, C5, C8. The paper
lists 33 theory axioms, 11 B-axioms and 12 C-axioms; the others are in scripts that are not
public.

| Check | Z3 | Lean | Status |
|---|---|---|---|
| B2 | unsat | `BridgeEM.rmRawMatDensity_eq` | proved |
| B5, Table 15 row 1 | unsat | `BridgeEM.miMakeOrBuy_ne_buy`, `not_mem_range_φ_of_buy` | proved, immediate from B9 |
| B7 | unsat | `BridgeEM.ψ_injective` | proved |
| C3, Table 15 row 2 | unsat | `BridgeMS.suIsRepairable_ne_false` | proved, immediate from C5 |
| D2 | unsat | `dpId_eq_suId` | proved |
| D4 | unsat | `emDesignation_eq_skKitName` | proved |
| D5, Table 15 row 3 | unsat | `composed_conditions` | proved, immediate from B9 and C5 |
| C6 | unsat | `rmRawMatDensity_eq_of_skKitName` | proved on raw materials of engineering materials (the FD of `𝕋_M` it uses is not printed) |
| D1, D7 | sat | `mixed_model` | model given: a "buy" item and a non-repairable unit outside the bridges |
| B1, C1 | sat | `printed_consistent` with `mixedBridgeEM`, `mixedBridgeMS` | proved on the printed axioms only (the paper's B1 uses 40 axioms, most unpublished) |
| B3 | unsat | `BridgeEM.roundTrip`, `BridgeEM.exists_leftInverse_φ` | proved on the printed axioms |
| traceability (one of D1–D7, number not printed) | unsat | `exists_maintTask_of_part` | proved |
| B4a, B4b, B6, B8, C2, C4, C7, D3, D6 | | | not formalised: neither statement nor description is printed (Table 18 gives only check categories), and the scripts of Table B.19 are not public |

Also proved: `φ_injective`, `αφ_injective`, `βψ_injective`, `exists_routingStep`,
`exists_maintTask`.

## Divergences and doubts

See [`review/peer-review.md`](review/peer-review.md).

## Challenge statements

`Challenge.Paviot2026.exists_normalization_iff`, `Challenge.Paviot2026.exists_equiv_range` and
`Challenge.Paviot2026.factor_iff_of_effectiveEpi_mono` (the FD as a factorisation condition in any
category), all Mathlib-only.
