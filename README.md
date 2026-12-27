# Family images and ordinal comparisons for uB-powerset Sealing

[Read the paper](paper/FullSealing.pdf) · [LaTeX source](paper/FullSealing.tex)

This research preprint addresses [Müller and Sargsyan, Question 1.20](https://doi.org/10.1016/j.aim.2025.110357). It proposes an answer for all pairs of successive set-generic extensions under a proper class of supercompact cardinals, using the tower results in the [Berkeley Inner Model Theory Group manuscript](https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf) of December 27, 2026.

## What the argument proves under its stated assumptions

| Result | Where to check it |
| --- | --- |
| The ordinary embedding is prescribed before introducing the family map. | Definition 1.1, Theorem A and Section 3 |
| The forced trace has the full required tower image, including membership decisions on new universally Baire sets. | Theorem B, Lemma 6.1 and Proposition 6.2 |
| The lift agrees with that ordinary embedding on the whole ordinary model. | Theorem C and Section 7 |
| The ordinary indiscernible indices of any lift must move according to the lift itself. | Proposition 8.3 and Corollary 8.4 |
| A different specified ordinary map can be tested on set levels without assuming the local witnesses agree. | Theorem 8.5 |
| A second choice composes across all forcing pairs by matching the indices for the family models. | Theorem 9.1 |

## Scope

The positive result uses a strictly increasing map on ordinary indiscernibles. Matching all external indices of the ordinary models would force a lift to fix every ordinal, which is impossible when the old first uncountable ordinal is collapsed. The paper gives an explicit ordinary map that lifts. It makes no claim that every order-preserving choice lifts, or that the hypotheses of the earlier weak theorem alone suffice.

The manuscript was developed and checked with AI assistance. It awaits independent expert review. This repository contains a paper proof and no Lean formalization.

## Build

Run `make` with pdfLaTeX, the AMS classes, Latin Modern, geometry, microtype, xcolor and hyperref installed. The build writes `paper/FullSealing.pdf`. Use `make clean` to remove auxiliary files.
