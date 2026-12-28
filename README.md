# Which Sealing embedding lifts to the uB-powerset?

[FullSealing.pdf](paper/FullSealing.pdf) · [FullSealing.tex](paper/FullSealing.tex)

This 54-page research preprint studies [Müller and Sargsyan, Definition 1.17 and Question 1.20](https://doi.org/10.1016/j.aim.2025.110357). Full Sealing requires a lift on every pair of successive generic extensions. Clause (3) specifies the entire ordinary embedding to be extended.

**Status.** Theorem I gives a proposed affirmative answer when the ordinary witnesses can be chosen. The full auxiliary maps can disagree and their graphs can fail to descend. Whether the restrictions to the family hierarchies from different iterations always admit a common coherent extension remains open. The paper was developed with substantial AI assistance and has not undergone independent expert review or Lean verification.

## What changes with the choice of embedding?

| Prescription | Result in the paper |
| --- | --- |
| Choose ordinary witnesses acting by canonical interpretation and increasing on generating indiscernibles | Theorem I proposes coherent lifts from one supercompact and a proper class of Woodin cardinals. These hypotheses cover the ground of Theorem 1.19 and its preliminary collapse. |
| Match the external indices of every ordinary indiscernible | Theorem D rules out lifting even on weak pairs. |
| Prescribe coherent ordinary and family actions on all pairs | Theorem C proves that compatible weak lifts give unique coherent full lifts. |
| Keep the corrected iteration on one commuting diagram | Theorem 17.4 gives completions preserving all specified ordinal values in the comparison universe under the endpoint and copy hypotheses. |
| Keep the entire map between auxiliary forcing extensions | Theorem 18.4 gives disagreement and failure of descent even with a fixed iteration. Theorem 18.7 treats different sealing extenders before lifting. |
| Keep only the restriction to the family hierarchy | Theorem 18.2 removes dependence on the generics for a fixed transition. Theorem 18.10 gives a common initial segment for different transitions under the copy hypotheses. |

## The two arguments

**Existence.** Sections 8–14 give the earlier proof under the stronger hypotheses of Theorems E–H, including results attributed to the [Berkeley manuscript](https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf). Sections 15–16 and Appendix A give the one-supercompact argument. It uses [Poveda's Theorem 3.4](https://arxiv.org/abs/2612.36019), [Larson's collapse comparison](https://paulblarson.github.io/toronto_tower.pdf) and the ordinal argument given in the appendix. Lemma 15.2 checks the pointclass equality directly for the countable tower. Proposition 16.1 verifies the independence argument using trees on common measure labels, including sequences of labels new in the target. Coherent ordinal actions need not be unique.

**Footnote 58.** Section 6 identifies an obstruction to enumerating the literal old sets under the capture hypotheses. Using their canonical interpretations removes that obstruction. Proposition 17.1 verifies the image of each old universally Baire set from shared capture data. Proposition 17.2 gives agreement on families for sets continuously reducible to those images.

Theorem 17.5 proves descent when the auxiliary forcing adds no countable ordinal sequences. For the collapse on p. 59 it gives a lift approximated on each finite set by possible iteration values. A single generic realizing all those values is not supplied. Theorem 17.6 separates the prescribed iteration from both coherent choices in Theorem I and from the analogous choices at every fixed countable stage of the diagram construction, subject to the stated copy hypotheses. This does not refute the published weak theorem.

## What can fail to descend?

Write W for the target universe before the last auxiliary collapse. In Section 18 the graphs have different domains.

- **Before lifting**, the transition is between two set models. Under the one-step hypotheses, choosing sealing extenders using a Laver function separates two images of one subset of the critical cardinal. Branching at each subsequent task can produce an image outside W.
- **After lifting**, the full auxiliary map sends the first generic to the full generic. Changing the tail at a cofinal sequence of coordinates preserves all bounded extensions. Both resulting full graphs cannot belong to W, since together they recover a countable cofinal sequence in its first uncountable ordinal.
- **On the family hierarchy**, these witnesses do not give a counterexample. Proposition 18.8 explains why the splitting set lies outside the family model when both lifts have the ordinary interpretation action. Different transitions agree on the ordinary level in Theorem 18.10. Any first ordinal disagreement must lie above that bound and satisfy the cofinality condition of Proposition 18.11.

## Proof guide

| Topic | Location |
| --- | --- |
| Interpretation of footnote 49 and statements of Theorems A–I | §1 |
| Ordinary diagram, first disagreement and nonuniqueness from bounded data | §2, Theorem D |
| Classification of lifts and a nonliftable map passing bounded tests | §§3–4, Theorem A |
| Single-level test, compatible weak lifting, descent by product forcing | §5, Theorems B and C |
| Auxiliary iteration maps and the literal enumeration | §6 |
| Compatibility using ordered definitions | §7 |
| Ordinary map specified before the family lift | §§8–9, Theorem E |
| Uniform collapse values, the family range identity and composition | §§10–13, Theorems F and G |
| Two coherent systems with identical family actions | §14, Theorem H |
| Local comparison, independence and the ordinal calculation | §§15–16 and Appendix A, Theorem I |
| Corrected enumeration, copies, completion, descent and separation | §17 |
| Independence from the generics, disagreement of auxiliary maps and the common ordinal segment | §18 |
| Scope of the conclusions | §19 |

## Build

Run `make` with pdfLaTeX, the AMS classes, Latin Modern, geometry, microtype, xcolor and hyperref installed. The build writes `paper/FullSealing.pdf`. Run `make clean` to remove auxiliary files.
