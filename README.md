# Which Sealing embedding lifts to the uB-powerset?

[FullSealing.pdf](paper/FullSealing.pdf) · [FullSealing.tex](paper/FullSealing.tex) · [Müller and Sargsyan, Question 1.20](https://doi.org/10.1016/j.aim.2025.110357)

**Status.** Theorem I proposes coherent lifts when the ordinary Sealing witnesses may be chosen. Theorem D rules out matching ordinary indiscernibles index by index even on weak pairs. For independently prescribed corrected iterations, agreement on all families remains open. In particular, the stationary test with countably many ordinal parameters has neither a general proof nor a counterexample here.

The main text occupies pages 1–12. The appendices contain the background, earlier constructions, auxiliary comparisons, and examples. The preprint was developed with substantial AI assistance. It has not undergone independent expert review or Lean verification.

## What was rechecked

| Earlier numbering | Current location | Scope |
| --- | --- | --- |
| Theorem 19.2 | Theorem 2.2 | Under the stated capture, lift, and realization hypotheses, the iteration gives the coherent family value on every supported source family. This checks membership on every target universally Baire set. |
| Theorem 19.6 | Theorem 3.1 | Coverage of all families in the collapse is equivalent to a stationary test in the ground for every function on a stationary domain. The proof uses the common countable sequences of the tower target and its companion, and the collapse chain condition. |

For Theorem 2.2 the proof separates capture of one code for each set, comparison of different old codes in the same companion, and transfer to new codes by well-foundedness. The conclusion gives agreement on overlaps, descent when the first block is in the target universe, and coherent extension of these family values. Prescribing additional ordinal images is a separate requirement.

## The stationary test

For a stationary collection of countable samples of a support $X$, a function $f$ assigns a family to each sample. The test asks whether, on stationarily many samples $y$ of some larger support, the family $f(y\cap X)$ can be defined by the rules of §2 using ordinal parameters from $y$. The pointclass parameters are unrestricted.

- **Theorems 4.1–4.2.** Arbitrarily large supports give the same test. The universal assertion is equivalent to a single enlargement per $X$ that permits any countable sequence of requested families simultaneously above club many traces for each club.
- **Theorem 4.3.** With finite range for the ordinal sequence, a function passes precisely when its values on a stationary subset lie among the sections of one family. All functions pass this version exactly when countably many such section ranges cover the family set in the ground. If this cover fails, a single rule gives a function passing the original test on a club without enlargement and failing the finite version on every enlargement.
- **Theorem 4.4 and Proposition 4.5.** The cover imposes a cofinality bound. All sufficiently short lists are covered. A first missing index must be a fixed point of the ordinary indiscernible enumeration.
- **Theorem 4.6.** A failure can be witnessed by simultaneous omission on every list reaching the chosen index, even with all smaller ordinals available as parameters. Any countably many membership tests across those lists have simultaneous matches cofinally often below that index.

Theorem 4.6 restricts possible counterexamples. An actual omission would show a limitation of the comparison method. Opposite decisions by extendible iterations would require an additional argument, as in Proposition S.3.

## Appendix guide

| Appendices | Contents |
| --- | --- |
| A–E | Source conventions, ordinary indiscernibles, classification of lifts, and compatible weak lifts |
| F–G | The published iteration, canonical interpretations, and ordered lists |
| H–N | The earlier construction with stronger hypotheses, including the [Berkeley manuscript](https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf), and the family range proof |
| O–P, T | The one-supercompact argument, with a proper class of Woodin cardinals, using [Poveda](https://arxiv.org/abs/2612.36019), [Larson](https://paulblarson.github.io/toronto_tower.pdf), and the local ordinal calculation |
| Q–S | Commuting diagrams, dependence of auxiliary graphs on the construction, bounds, descent, and a rank example |

## Build

Run `make` with pdfLaTeX, the AMS classes, Latin Modern, geometry, microtype, xcolor and hyperref installed. The output is `paper/FullSealing.pdf`. Run `make clean` to remove auxiliary files.
