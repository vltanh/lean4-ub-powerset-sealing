# Which Sealing embedding lifts to the uB-powerset?

[Paper (PDF)](paper/FullSealing.pdf) · [AMS LaTeX source](paper/FullSealing.tex)

This research preprint studies [Müller and Sargsyan, Definition 1.17 and Question 1.20](https://doi.org/10.1016/j.aim.2025.110357). The answer depends on how the ordinary embedding is specified.

**Which map?** Footnote 49 on p. 53 requires order preservation on indiscernibles. The strongest evidence for matching indices is the explicit bijection convention for the ordinary map in [Sargsyan and Trang, §5, p. 13](https://arxiv.org/pdf/2512.06323#page=13). Müller and Sargsyan do not explicitly require surjectivity there. Section 1.1 of the paper separates that evidence from the claims proved below.

**Matching each external index gives a negative answer.** Assuming ordinary Sealing, collapse the old first uncountable ordinal ν. Every elementary family lift must send the ordinary indiscernible of index ν to the one indexed by the new first uncountable ordinal. The order isomorphism sends it to the one still indexed by ν. This is the first ordinal disagreement. Even the weak clause fails with that prescription.

**Allowing a choice of increasing map gives a relative positive answer.** The argument assumes a proper class of supercompact cardinals and the stated results of the [Berkeley manuscript](https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf). It specifies an ordinary embedding before constructing its lift for every pair of successive set extensions. Two coherent liftable choices agree on all families and differ on ordinals. Equality with a separately chosen iteration map remains unproved.

## Proof guide

| Question | Where to look |
| --- | --- |
| How is the ordinary map prescribed before lifting? | Definition 1.1, Theorem A, §3 |
| Why does the trace have the full required image, including new universally Baire sets? | Theorem B, Lemma 6.1, Proposition 6.2 |
| Why does the lift agree on the whole ordinary model? | Theorem C, §7 |
| How does the family model recover the ordinary sharp? | Lemmas 8.1–8.2 |
| Where does index matching first fail, and what agreement is forced? | Theorem D, Proposition 8.3 through Proposition 8.6 |
| Can a single set-sized comparison determine the whole map? | Theorem 8.7 |
| Can one test a separately supplied map? | Theorem 8.8, §9.3 |
| Why do composition, agreement on families and restriction tests leave a choice? | Theorem E, Theorem 9.1 through Proposition 9.4 |

The positive argument addresses the alternative-model part of Question 1.20. It does not establish the result from the assumptions of Theorem 1.19 alone. The negative argument uses only ZFC and ordinary Sealing. The paper was developed with AI assistance and awaits independent expert review. There is no Lean formalization.

## Build

Run `make` with pdfLaTeX, the AMS classes, Latin Modern, geometry, microtype, xcolor and hyperref installed. The build writes `paper/FullSealing.pdf`. Use `make clean` to remove auxiliary files.
