# Review of arXiv:2612.25357v1

*Working notes from the Lean verification, not a referee report. Every claim that something holds
or fails cites its Lean proof.*

## How it was done

The paper was read from its arXiv source and PDF. The Part–Material theories of Section 5 and
the printed part of the industrial theories of Section 6 were written as Lean structures, and the
paper's statements were proved for models in `Set`. The Z3 scripts (Appendix B) are not public,
so the solver checks were restated from the printed interpretations, not rerun.

## Limits

- Models in `Set`, and in any category with effective-epi/mono factorisations (every regular
  category). The Grothendieck-topos case waits for Mathlib to prove that a topos is regular;
  classifying toposes, definitional extensions and the subtopos lattice are not formalised.
- Section 6 is formalised only through the axioms the paper prints (about a fifth of them).
- Section 7 (NIST coverage) was not examined.

## Map of the claims

| Claim | Where | Verdict |
|---|---|---|
| Prop. 5.1 in `Set` | §5.2.2, App. A | holds (`flatten_isEquivalence`) |
| Prop. 5.1 in a regular category | §5.2.2, App. A | holds (`Categorical.flatten_isEquivalence`) |
| Prop. 5.1 in every Grothendieck topos | §5.2.2, App. A | reduced to "a topos is regular", not in Mathlib |
| Prop. 5.1 between classifying toposes | §5.2.2 | reduced to an equivalence of the two sheaf toposes, not proved (M1) |
| FD minimal restoring condition | §4.5, §5.2.4 | holds for classes of models and as the largest subtopos where the FD holds (M2) |
| FD necessary and sufficient | §5.2.4 | holds (`exists_iso_flatten_iff`) |
| Each axiom of 5.1 needed | §5.2.2 | holds, in the sense of M3 |
| Table 14 | §8.2 | holds (`PedagogicalChecks`) |
| B2, B5, B7, C3, C6, D1, D2, D4, D5, D7 | §6, Tables 8, 9, 15 | hold from the printed axioms (`Industrial`; C6 on the bridged fragment) |

## Comments

**M1. Proposition 5.1 beyond `Set`.** Appendix A, step 2, defines the density of a material as
"the density of any part with designation $d$", which is an argument about elements. The
statement is still true in a topos, and more generally in any category where every morphism
factors as an effective epimorphism followed by a monomorphism: the density must be defined by
factoring `mat_density` through the image of `mat_desig`, and the FD, read with generalised
elements, is exactly the condition for this factorisation (`Categorical.PreModelA.fd_iff_exists_factor`).
With surjectivity of `part_mat` read as "`part_mat` is an effective epimorphism" (a cover) and
injectivity of `designation` as "mono", flattening is an equivalence
(`Categorical.flatten_isEquivalence`). The hypothesis holds in every regular category (Mathlib's
`Regular`) and in `Type`. Mathlib does not yet prove that a Grothendieck topos is regular, so the
topos case is reduced to that missing fact, not checked. Saying in the appendix how the density is
defined without elements would make it cover the case it states. At the level of classifying toposes,
with the theories encoded one-sorted in lean-pool, both have classifying sites and their Morita
equivalence is exactly an equivalence of the two toposes of sheaves
(`Classifying.moritaEquivalent_TA_TB_iff`); building it needs the same image construction inside
an arbitrary Grothendieck topos, so it is not proved either.

**M2. "Maximal subtopos" and "minimal restoring extension" (§4.5, §5.2.4).** About models, in
any category as above: a condition on structures of `𝕋_{A'}` whose models all come from `𝕋_B`
implies the FD (`Categorical.fd_of_restoring`), and an iso-closed condition satisfied by every
flattening follows from the FD (`Categorical.of_fd_of_flatten`). So the FD-models are exactly the
structures that come from `𝕋_B`, and the FD is the weakest condition with that property. About
subtoposes, with `𝕋_{A'}` and `𝕋_A = 𝕋_{A'} + FD` encoded in lean-pool: on a classifying site
$(C, J)$ of `𝕋_{A'}`, the topology that classifies `𝕋_A` is the smallest $J_1 \geq J$ for which
the sheafified generic model satisfies the FD, and every geometric morphism whose inverse image
sends the generic model to a model of `𝕋_A` factors through it (`Classifying.fd_largestSubtopos`).
So $\mathcal E_{\mathbb T_A}$ is the largest subtopos of $\mathcal E_{\mathbb T_{A'}}$ in which the
FD holds. The paper's further claim, that this subtopos is the one equivalent to
$\mathcal E_{\mathbb T_B}$, is Proposition 5.1 at the level of toposes (M1) and stays open.
*Proved for classes of models and as a subtopos; the equivalence with $\mathcal E_{\mathbb T_B}$
waits for M1.*

**M3. "Depends essentially" on the three axioms (Prop. 5.1).** Each axiom is needed, but in
different ways, which the proposition could say:
- without the FD, a model of `𝕋_{A'}` need not come from `𝕋_B` (`test4b_no_bridge`);
- without injectivity of `designation`, the flattening of a structure with every material used
  can violate the FD (`not_fd_flatten_of_not_injective`);
- without surjectivity of `part_mat`, flattening still satisfies the FD and is still faithful (the
  material map is fixed by the string map through injective designations), but two structures
  with different numbers of materials have the same flattening
  (`flatten_eq_of_not_surjective`), so $G \circ F \not\cong \mathrm{Id}$.

**M4. The industrial obstructions are bridge axioms.** The make/buy obstruction (B5; Table 15,
row 1) follows from axiom B9 and `make ≠ buy` in one step (`miMakeOrBuy_ne_buy`), the repairable
obstruction (C3; row 2) is axiom C5 (`suIsRepairable_ne_false`), and the composed obstruction (D5;
row 3) is B9 with C5 (`composed_conditions`). The `unsat` verdicts therefore confirm that the
encoding contains these applicability axioms; they are not consequences of the three view
theories. The text ("the framework identifies which bridge applicability axiom fails") is
compatible with this, but a reader may take the obstructions for discoveries of the solver.

**M5. Test 7 needs surjectivity.** "The FD from $\mathbb T_A$ forces density coherence in
$\mathbb T_B$ even without postulating injectivity" (§8.3) holds for materials used by some part:
`test7_density_coherence` assumes `part_mat` surjective. A material used by no part is
unconstrained by the FD of the flattening.

**M6. Test 6 holds for every structure.** The restricted bridge without density is not only
consistent: every structure of the signature of `𝕋_A`, with or without the FD, matches a model of
`𝕋_B` on the five other attributes (`test6_restricted_bridge`).

**M7. Reproducibility.** Only 6 of the 11 B-axioms, 3 of the 12 C-axioms and 6 of the 33 theory
axioms are printed, and the scripts of Appendix B are not public. Publishing them would let the
remaining verdicts of Table 18 be checked.

## Bibliography

Fifty entries. The five that the formal part relies on were checked against Crossref and arXiv
([`citations.md`](citations.md)); no discrepancy was found. The cited theorems themselves
(definitional extensions in Caramello 2018, Ch. 2) were not opened.

## What the formalisation adds

- Proposition 5.1 in `Set` as an equivalence of categories, through fullness, faithfulness and
  essential surjectivity of the flattening, without constructing `G` on morphisms.
- An unbundled form of the restoring-axiom statement (`exists_normalization_iff`), Mathlib-only
  and checked by the comparator.
- The precise role of each axiom (M3) and the logical status of the industrial obstructions (M4).
- The theories as geometric theories of lean-pool, with the FD's subtopos characterised (M2).

## Overall

The mathematical claims checked hold in `Set`. The topos-level statements rest on cited results
and are plausible, with M1 and M2 as the points where the text says more than it proves.
