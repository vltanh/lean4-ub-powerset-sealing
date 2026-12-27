# Which Sealing embedding lifts to the uB-powerset?

[FullSealing.pdf](paper/FullSealing.pdf) · [FullSealing.tex](paper/FullSealing.tex)

This 35-page research preprint combines the tower construction and the lift classification in one paper. Theorem C is the compatible weak lifts theorem of the former supplement. The earlier tower results are now Theorems E–H.

The problem is [Müller and Sargsyan, Definition 1.17 and Question 1.20](https://doi.org/10.1016/j.aim.2025.110357). It asks for lifts on every pair of consecutive generic extensions. The answer depends on the ordinary embedding to be extended.

| Prescription | What the paper proves |
| --- | --- |
| A choice of ordinary map acting by canonical interpretations and increasing on indiscernibles | A relative positive result for the alternative model, assuming a proper class of supercompact cardinals and the specified [Berkeley tower results](https://math.berkeley.edu/~goldberg/Papers/CanonicalModel.pdf). |
| Matching the external indices of all ordinary indiscernibles | A negative result even for weak pairs. Collapsing the old first uncountable ordinal forces a disagreement. |
| Coherent ordinary maps with prescribed coherent family actions on every pair | Weak lifts with those actions imply unique coherent full lifts. |
| A particular completion of the iterations in §10.3 of Müller–Sargsyan | Open. The displayed lifts compose along a single chain and have set-sized domains. They do not by themselves specify a coherent system on all ordinals and families. |

## Where to check the proofs

| Topic | Location |
| --- | --- |
| Interpretation of footnote 49 and statements of Theorems A–H | §1 |
| Ordinary sharp, first disagreement, and nonuniqueness on bounded data | §2, Theorem D |
| Preservation of indiscernibles, classification, and a nonliftable map passing bounded tests | §§3–4, Theorem A, Proposition 4.2 |
| Single-level test and proof of compatible weak lifting | §5, Theorems B and C |
| Exact range and descent test, product forcing, and weak family values alone | Proposition 5.1, Corollary 5.2, Theorem 5.3 |
| Auxiliary iteration maps and the literal enumeration in footnote 58 | §6, especially Lemmas 6.2–6.3 and Theorem 6.4 |
| How to test compatibility using ordered definitions | §7, Theorem 7.3 |
| An ordinary map specified before the family lift | §§8–9, Theorem E |
| Uniform collapse values, the full family range identity, and composition | §§10–13, Theorems F and G |
| Two different coherent systems with identical family actions | §14, Theorem H |

Theorem 6.4 tests the literal old pointclass as the first block of the later enumeration. Under the stated capture and comparison hypotheses, the old set of all reals has a well-order rank that falls in a forbidden interval. Enumerating canonical interpretations avoids that contradiction. This argument does not disprove Theorem 1.19 or settle the corrected iteration reading of Question 1.20.

The paper was developed with AI assistance. It has not undergone independent expert review or Lean verification.

## Build

Run `make` with pdfLaTeX, the AMS classes, Latin Modern, geometry, microtype, xcolor and hyperref installed. The build writes `paper/FullSealing.pdf`. Run `make clean` to remove auxiliary files.
