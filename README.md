# Which Sealing embedding lifts to the uB-powerset?

[FullSealing.pdf](paper/FullSealing.pdf) · [FullSealing.tex](paper/FullSealing.tex) · [Müller and Sargsyan, Question 1.20](https://doi.org/10.1016/j.aim.2025.110357)

## Does Theorem D refute the published theorem?

**Only under an additional convention.** On a collapse pair write $\nu=\omega_1^E<\mu=\omega_1^W$. Theorem D gives the first disagreement between an elementary lift $\pi$ and the ordinary map $\iota$ matching the full generating Silver classes in order.

$$
\iota(i^E_\nu)=i^W_\nu < i^W_\mu=\pi(i^E_\nu).
$$

The two maps agree below this marker. The image of the source generating class misses every target index in $[\nu,\mu)$. A second proof of non-surjectivity uses just the source sequence through $\nu$ and continuity of the target enumeration.

- If the ordinary map is required to take the entire generating class **onto** its counterpart, even the weak assertion of Theorem 1.19 fails. This gives a negative answer to Question 1.20 with that prescription.
- Definition 1.17(3) requires agreement with the named ordinary map on the entire ordinary model. Footnote 49 describes order preservation. The finite sharp tests in §7 and Lemma 9.3 allow indices to be skipped. We find no explicit surjectivity requirement there. Appendix A also distinguishes the two constructions in §§3 and 5 of *Partial Tower Sealing*.
- If ordinary witnesses can be chosen together with their lifts, Theorem I proposes a positive answer. Theorem D alone leaves that question undecided. Agreement of independently prescribed iterations on all families is a further question. The stationary test with countably many ordinal parameters remains open.

The main text occupies pages 1–13. Appendices A and B give the source comparison and the set-theoretic proof of Theorem D. This research preprint was developed with substantial AI assistance and has not undergone independent expert review.

## Lean verification

Run `make lean` with Lean 4.24.0. This runs `lake build` followed by `lake env lean Audit.lean`. The project uses only Lean's standard library.

- [Sealing/Model.lean](Sealing/Model.lean) derives fixation below the old cut and movement of the cut from real codes and elementarity in a two-sorted language.
- [Sealing/Gap.lean](Sealing/Gap.lean) proves the discontinuity, including the jump for a map into a closed class, and rules out an order-preserving bijection.
- [Sealing/Club.lean](Sealing/Club.lean) and [Sealing/Exact.lean](Sealing/Exact.lean) compare realized diagrams and compute the omitted interval. [Sealing/Terms.lean](Sealing/Terms.lean) constructs the ordinary comparison by term substitution.
- [Sealing.lean](Sealing.lean) exports `Sealing.no_lift` and `Sealing.theoremD`. [Audit.lean](Audit.lean) lists axiom dependencies.

**Scope.** Lean checks the comparison arguments conditional on the stated model, diagram and term hypotheses. The construction of the models, forcing, determinacy, internal sharp coding and the verification of these hypotheses in the intended models are on paper. Appendix U describes this boundary. Theorem I has no Lean verification.

## Earlier iteration results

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
| U | Scope of the Lean verification of Theorem D |

## Building the paper

Run `make` with pdfLaTeX, the AMS classes, Latin Modern, geometry, microtype, xcolor and hyperref installed. The output is `paper/FullSealing.pdf`. Run `make clean` to remove auxiliary files.
