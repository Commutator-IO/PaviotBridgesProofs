# Review of arXiv:2612.25357v1

*Working notes from the Lean verification, not a referee report. Every claim that something holds
or fails cites its Lean proof.*

## How it was done

The paper was read from its arXiv source and PDF. The Part–Material theories of Section 5 and
the printed part of the industrial theories of Section 6 were written as Lean structures, and the
paper's statements were proved for models in `Set`. The Z3 scripts (Appendix B) are not public,
so the solver checks were restated from the printed interpretations, not rerun.

## Limits

- Models in `Set` only. The topos-level claims (every Grothendieck topos, classifying toposes,
  definitional extensions, subtopos lattice) are not formalised.
- Section 6 is formalised only through the axioms the paper prints (about a fifth of them).
- Section 7 (NIST coverage) was not examined.

## Map of the claims

| Claim | Where | Verdict |
|---|---|---|
| Prop. 5.1 in `Set` | §5.2.2, App. A | holds (`flatten_isEquivalence`) |
| Prop. 5.1 in every Grothendieck topos | §5.2.2, App. A | not checked |
| FD necessary and sufficient | §5.2.4 | holds (`exists_iso_flatten_iff`) |
| Each axiom of 5.1 needed | §5.2.2 | holds, in the sense of M3 |
| Table 14 | §8.2 | holds (`PedagogicalChecks`) |
| B2, B5, B7, C3, D2, D4, D5 | §6, Tables 8, 9, 15 | hold from the printed axioms (`Industrial`) |

## Comments

**M1. Proposition 5.1 beyond `Set`.** Appendix A, step 2, defines the density of a material as
"the density of any part with designation $d$", which is an argument about elements. In a
Grothendieck topos the statement is still true, but the density must be defined by factoring
`mat_density` through the coequaliser of the kernel pair of `mat_desig`, whose image is that
coequaliser because epimorphisms in a topos are regular; the FD is exactly the condition for
this factorisation. Saying so would make the appendix cover the general case it states. *Reported,
not formalised.*

**M2. "Maximal subtopos" and "minimal restoring extension" (§4.5, §5.2.4).** What the argument
of the paper establishes, and what Lean proves (`exists_iso_flatten_iff`), is that a model of
`𝕋_{A'}` is isomorphic to a flattened model of `𝕋_B` if and only if it satisfies the FD. The
statement that $\mathcal E_{\mathbb T_A}$ is the *largest* subtopos of $\mathcal E_{\mathbb T_{A'}}$
equivalent to $\mathcal E_{\mathbb T_B}$ is stronger: it concerns every quotient of `𝕋_{A'}` and
every equivalence, not only this flattening. The paper gives no argument for it. *Not refuted;
unproved in the paper.*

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

## Overall

The mathematical claims checked hold in `Set`. The topos-level statements rest on cited results
and are plausible, with M1 and M2 as the points where the text says more than it proves.
