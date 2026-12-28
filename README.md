# Lifting Sealing embeddings to the uB-powerset

[FullSealing.pdf](paper/FullSealing.pdf) · [FullSealing.tex](paper/FullSealing.tex) · [Müller and Sargsyan, Question 1.20](https://doi.org/10.1016/j.aim.2025.110357)

An ordinary Sealing embedding tells us how to interpret each old universally Baire set after forcing. A lift also has to decide which **new** sets belong to the images of definable families. Does it matter which ordinary embedding we start with?

## Two readings

| Requirement | Conclusion |
| --- | --- |
| Match the entire generating class of ordinary Silver indiscernibles in order. | **Theorem 1.1** (formerly D) rules out a lift under ordinary Sealing whenever the old $\omega_1$ becomes countable. This includes every weak pair. |
| Choose the ordinary witness and the lift together. | **Theorem 1.2** (formerly I) proposes coherent lifts for all successive set-generic extensions from one supercompact cardinal and a proper class of Woodin cardinals. |

The two readings impose the same restriction equation on the entire ordinary model. Only the first prescribes the indices in advance. The paper finds no explicit requirement of surjectivity in Müller–Sargsyan’s Definition 1.17 or footnote 49. The negative result therefore gives no unconditional refutation of their Theorem 1.19.

**Corollary Z.3** makes the distinction for entire coherent systems. Both systems preserve order on ordinary indiscernibles, act by canonical interpretation on every old universally Baire set, and fix all sufficiently large common cardinals on each pair. One lifts coherently everywhere. The other fails on every pair collapsing the old $\omega_1$. Identifying a particular independently prescribed iteration system remains open.

## Reading the paper

The main text occupies pages 1–8. The linked guide on page 9 groups the appendices by argument.

- **§1** gives the two formulations and states the main results on page 2.
- **§2** proves the discontinuity and locates the first disagreement.
- **§3** proves the range identity for the image of a family, including membership tests outside the pointwise image.
- **§4** constructs the coherent maps. Corollary 4.2 shows that, on a collapse pair admitting any lift, two ordinary witnesses can agree below the first disagreement and fix all sufficiently large common cardinals while only one lifts.

For the technical inputs see Appendices B–C for the obstruction and O–P for coherent existence. Corollary P.2 gives the second coherent system. Appendices V–X treat the separate comparison of independently constructed iterations. Earlier Theorems 19.2 and 19.6 are now V.2 and W.1. The stationary criterion for arbitrary functions remains open.

## What follows from the sources?

[Poveda](https://arxiv.org/abs/2612.36019v1) identifies the tower image of the pointclass and computes the sets of reals in the ordinary model in Theorems 3.4 and 3.7. Proposition 3.2 asks for a preimage of a **specified family** under a second tower. The distinction is real. For a new real $x$, the family consisting just of the singleton $\{x\}$ is definable in the target and outside the tower range (Proposition Y.1).

The proposed argument uses the ordered lists, two trees deciding membership, and the Woodin–Steel comparison on new sequences of old measures. Lemma Y.2 compares finite formulas at common fixed cardinals. Together with the comparisons across closed ultrapowers, this yields the normalized choice in Theorem 1.2. These deductions require extra arguments beyond the pointclass equality. The paper makes no priority or independence claim.

The [Berkeley manuscript](https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf) of December 27, 2026 proves in Theorem 2.10 that every set of reals in its model $N$ is universally Baire. Its proof supplies the small-extension test and a way to produce trees. Appendix Z compares that argument with Proposition 3.2 and traces the local inputs to Theorem 1.2. In particular, the one-supercompact argument uses the ordinal calculation at a single height. The Berkeley manuscript assumes a proper class of supercompacts throughout.

Under the latter hypothesis, **Proposition Z.1** extends the range calculation to every family in $B=\mathcal P(\Gamma)\cap N$. **Theorem Z.2** constructs a common ordinary system for $L(B)$ and every family collection selected by a fixed finite list of formulas over the expanded Berkeley model. One such formula selects the uB-powerset. Strict inclusion of the uB-powerset in $B$ is not asserted.

## Verification and build

This research preprint was developed with substantial AI assistance and has not undergone independent expert review. Lean checks conditional versions of Theorems 1.1 and 1.2 and Proposition 3.2. Appendix U states the precise scope. A proof from the large cardinal hypotheses alone would also need the set-theoretic constructions, the forcing and inner-model semantics, and the determinacy arguments.

| Lean declaration in `Sealing.Positive` | Checked deduction |
| --- | --- |
| [`proposition3_2`](Sealing/Range.lean) | Admissibility, simultaneous range equality, and uniqueness from tower and coding data. |
| [`CrossRank.same`](Sealing/Branches.lean) and [`Overlap.equal`](Sealing/Range.lean) | Comparison of signs and family values after recoding. |
| [`Span.diagram`](Sealing/Diagrams.lean) | Agreement on finite tests, followed by term substitution and the two marker laws. |
| [`ChainCopy.correct`](Sealing/Homogeneity.lean) and [`DecodeData.agree`](Sealing/Range.lean) | Agreement of branch tests and decoded sets on new sequences of old labels, given the measure and rank data. |
| [`invariant_ordinals`](Sealing/TowerCut.lean) | Equality of the two ordinal actions from the auxiliary forcing and seed hypotheses. |
| [`Approximation.ordered_lists`](Sealing/Lists.lean) and [`Approximation.projection`](Sealing/Projection.lean) | Agreement of domain and membership tests, and both directions of club projection along an arbitrary surjection. |
| [`GameCodes.transfer`](Sealing/Games.lean) | Transfer of determinacy given common codes and their interpretation. |
| [`simultaneous_lifts`](Sealing/Fragments.lean) | Restriction of a common term system to every uniformly named submodel with the given relativizations. |
| [`LocalTrees.baire`](Sealing/Pointclass.lean) | Complementarity in outer extensions from local trees, ranks, and agreement on reals. |
| [`theorem1_2`](Sealing/System.lean) | Coherent elementary maps and ordinary restrictions on any diagram satisfying the comparison hypotheses, together with the pointclass and determinacy conclusions relative to the stated inputs. |

- Run `make` to build the PDF with pdfLaTeX, the AMS classes, Latin Modern, geometry, microtype, xcolor and hyperref. Run `make clean` to remove auxiliary files.
- Run `make lean` with Lean 4.24.0. This runs `lake build` and `lake env lean Audit.lean`. The project uses only Lean’s standard library.

[Sealing.lean](Sealing.lean) exports `Sealing.no_lift` and `Sealing.theoremD`. The name of the latter retains the earlier lettering. [Sealing/Gap.lean](Sealing/Gap.lean) gives the discontinuity proof. [Sealing/Exact.lean](Sealing/Exact.lean) and [Sealing/Terms.lean](Sealing/Terms.lean) compute the omitted interval and construct the term map. [Audit.lean](Audit.lean) reports axiom dependencies.
