# Full Sealing for the uB-powerset

[FullSealing.pdf](paper/FullSealing.pdf) · [FullSealing.tex](paper/FullSealing.tex) · [Müller and Sargsyan, Question 1.20](https://doi.org/10.1016/j.aim.2025.110357)

**Theorem 1.1 gives a proposed affirmative solution to Question 1.20 under the order-preserving convention of footnote 49.** Assume one supercompact cardinal and a proper class of Woodin cardinals. The argument covers all successive set-generic extensions, including those of the model of Theorem 1.19. The later forcing can have arbitrary size.

For $D=L(\Gamma,\mathbb R)$ and $K=L(\mathcal A)$, where $\mathcal A$ is the uB-powerset, the paper constructs coherent elementary embeddings

$$
\pi_{EW}:K^E\longrightarrow K^W,\qquad
\pi_{EW}\upharpoonright D^E=d_{EW}.
$$

The ordinary rule $d_{EW}$ acts by canonical interpretation on universally Baire sets and sends generating ordinary indiscernibles into the corresponding class in strictly increasing order. It matches the distinguished subclubs given by the family indiscernibles bijectively. The construction also gives $K\models\mathsf{AD}^{+}$ and $\mathcal P(\mathbb R)\cap K=\Gamma$ in each extension.

## Where the proof lies

- **§2 specifies the ordinary map first.** An ordinal action $s$ determines an ordinary map $d_s^0$. Shifting the target family indiscernibles by $s$ gives a self-embedding $U_s$. The rule for $d_{EW}(x)$ is the unique ordinary $y$ satisfying $U_s(y)=d_s^0(x)$. It uses no images of old families.
- **Proposition 3.2 recovers a family.** Two trees decide membership on all codes in the comparison model, including new sequences of old labels. Transferring both decisions through a second tower proves the range identity.
- **Theorem 1.2 constructs the coherent lifts.** The family substitutions are independent of the closed ultrapowers used to compute them. Matching the indices of the family indiscernibles gives the normalized maps.
- **Lemma 4.2 proves the factorization on ordinals.** Applying it to construction descriptions proves $U_s(\pi_{EW}(x))=d_s^0(x)$ for every ordinary object. This gives totality, independence and the full restriction equation required by Definition 1.17. The initial ordinary choice $d_s^0$ also lifts on each pair.

The main argument occupies pages 1–8. The guide on page 9 links to the detailed proofs. Appendices O–P treat the one-supercompact argument. Lemma O.7 verifies the two hull and marker calculations used in Lemma 4.2.

## Stronger requirements

Theorem B.12 shows that requiring an order isomorphism on the **entire generating classes** rules out a lift when the old first uncountable ordinal becomes countable. Corollary Z.3 separates two coherent ordinary systems. The order condition alone does not characterize a unique map.

Section 10.3 of Müller–Sargsyan constructs weak witnesses using auxiliary iterations. The published question does not specify a particular such iteration. Agreement between independent iteration constructions remains a separate problem, treated in Appendices F, Q–S and V–X. The stationary criterion for arbitrary functions remains open.

## What follows from the sources?

[Poveda](https://arxiv.org/abs/2612.36019v1) identifies the tower image of the pointclass and computes the sets of reals in the ordinary model in Theorems 3.4 and 3.7. Proposition 3.2 asks for a preimage of a **specified family** under a second tower. The distinction is real. For a new real $x$, the family consisting just of the singleton $\{x\}$ is definable in the target and outside the tower range (Proposition Y.1).

The argument uses the ordered lists, two trees deciding membership, and the Woodin–Steel comparison on new sequences of old measures. Lemma Y.2 compares finite formulas at common fixed cardinals. Together with the comparisons across closed ultrapowers, this yields the normalized choice in Theorem 1.2. These deductions require extra arguments beyond the pointclass equality. The comparison concerns the statements and proofs of these results.

The [Berkeley manuscript](https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf) of December 27, 2026 proves in Theorem 2.10 that every set of reals in its model $N$ is universally Baire. Its proof supplies the small-extension test and a way to produce trees. Appendix Z compares that argument with Proposition 3.2 and traces the local inputs to Theorem 1.2. In particular, the one-supercompact argument uses the ordinal calculation at a single height. The Berkeley manuscript assumes a proper class of supercompacts throughout.

Under the latter hypothesis, **Proposition Z.1** extends the range calculation to every family in $B=\mathcal P(\Gamma)\cap N$. **Theorem Z.2** constructs a common ordinary system for $L(B)$ and every family collection selected by a fixed finite list of formulas over the expanded Berkeley model. One such formula selects the uB-powerset. Strict inclusion of the uB-powerset in $B$ is not asserted.

## Verification and build

This research preprint was developed with substantial AI assistance and has not undergone independent expert review. Lean checks conditional versions of Theorems 1.1, 1.2 and B.12 and Proposition 3.2. The audit lists the axiom dependencies of the main declarations. Appendix U states the precise scope. A proof from the large cardinal hypotheses alone would also need the set-theoretic constructions, the forcing and inner-model semantics, and the determinacy arguments.

| Lean declaration in `Sealing.Positive` | Checked deduction |
| --- | --- |
| [`question_from_support`](Sealing/Support.lean) | Derive the two hull equations and the full conditional conclusion using three elementary tests on ordinal terms, common points, marker comparisons and the model data. |
| [`Vertex.supported` and `Vertex.hull`](Sealing/Support.lean) | Choose the least possible index successively to represent each ordinal in the cut. Identify the shift on ordinals with the increasing enumeration of the cut. |
| [`question1_20`](Sealing/Question.lean) | Full graph equality for every auxiliary choice, ordinary elementarity, interpretation, increasing marker action, determinacy and both composition laws under the explicit inputs. |
| [`Successive.range` and `HullComparison.factor`](Sealing/Normalization.lean) | Construct the ordinal rule from the cuts and derive the factorization on ordinals from the two one-universe hull tests, common marker computations and comparison data. |
| [`System.unnormalized`](Sealing/Question.lean) | Pairwise lift of the ordinary rule before the target shift is removed. |
| [`subclub`](Sealing/Subclub.lean) | Fixed-point propagation from one meeting point and exact image of the distinguished subclass. |
| [`proposition3_2`](Sealing/Range.lean) | Admissibility, simultaneous range equality, and uniqueness from tower and coding data. |
| [`CrossRank.same`](Sealing/Branches.lean) and [`Overlap.equal`](Sealing/Range.lean) | Comparison of signs and family values after recoding. |
| [`Span.diagram`](Sealing/Diagrams.lean) | Agreement on finite tests, followed by term substitution and the two marker laws. |
| [`ordinal_rank`](Sealing/Enumeration.lean), [`Chain.failure` and `Decisions.concentrate`](Sealing/Homogeneity.lean) | Produce a decreasing rank from a failed thread test and a large fiber for the deciding partition from ultrafilter completeness. |
| [`ChainCopy.correct`](Sealing/Homogeneity.lean) and [`DecodeData.agree`](Sealing/Range.lean) | Agreement of branch tests and decoded sets on new sequences of old labels, given the measure data, size bound and elementary transfer. |
| [`invariant_ordinals`](Sealing/TowerCut.lean) | Equality of the two ordinal actions from the auxiliary forcing and seed hypotheses. |
| [`Approximation.ordered_lists`](Sealing/Lists.lean) and [`Approximation.projection`](Sealing/Projection.lean) | Agreement of domain and membership tests, and both directions of club projection along an arbitrary surjection. |
| [`GameCodes.transfer`](Sealing/Games.lean) | Transfer of determinacy given common codes and their interpretation. |
| [`simultaneous_lifts`](Sealing/Fragments.lean) | Restriction of a common term system to every uniformly named submodel with the given relativizations. |
| [`LocalTrees.baire`](Sealing/Pointclass.lean) | Complementarity in outer extensions from local trees, ranks, and agreement on reals. |
| [`theorem1_2`](Sealing/System.lean) | Coherent elementary maps and ordinary restrictions on any diagram satisfying the comparison hypotheses, together with the pointclass and determinacy conclusions relative to the stated inputs. |

- Run `make` to build the PDF with pdfLaTeX, the AMS classes, Latin Modern, geometry, microtype, xcolor and hyperref. Run `make clean` to remove auxiliary files.
- Run `make lean` with Lean 4.24.0. This runs `lake build` and `lake env lean Audit.lean`. The project uses only Lean’s standard library.

[Sealing.lean](Sealing.lean) exports `Sealing.no_lift` and `Sealing.theoremD`. [Sealing/Gap.lean](Sealing/Gap.lean) gives the discontinuity proof. [Sealing/Exact.lean](Sealing/Exact.lean) and [Sealing/Terms.lean](Sealing/Terms.lean) compute the omitted interval and construct the term map. [Audit.lean](Audit.lean) reports axiom dependencies.
