# Closed subgroups of profinite groups that contain a power of every element

[Hexagon publication](https://hexagonmath.org/2701.00952) · [Paper](paper.pdf) · [Lean statements](RelativeBurnsideChallenge.lean) · [Lean proof](RelativeBurnside.lean)

> This is an experiment with AI, mostly for learning. AI wrote the statements and proofs.

**Question** ([MathOverflow 196154](https://mathoverflow.net/questions/196154), asked by Pablo in 2015): "Is there a finitely generated profinite group G with a closed subgroup of infinite index K≤G such that for every g∈G there exists some n∈N for which g^n∈K? Can G be pro-p, for some prime number p?"

**Answer:** No, to both. If every element of a finitely generated profinite group G has some positive power in the closed subgroup K, then K has finite index in G. The two answers are the theorems `RelativeBurnside.not_exists_profinite_power_mem_closed_infinite_index` and `RelativeBurnside.not_exists_pro_p_power_mem_closed_infinite_index`. The Lean proof assumes the published theorem of Zelmanov and Wilson that torsion profinite groups are locally finite. For pro-p groups, only Zelmanov's part is needed.

## Details

- **Terms:** K need not be normal, and the power may depend on the element. It has to be positive, since n = 0 would make the condition automatic. Finitely generated means that a finite subset generates a dense subgroup, as usual for profinite groups.
- **The theorem of Zelmanov and Wilson:** E. I. Zelmanov, *On periodic compact groups*, Israel J. Math. 77 (1992), 83–95, for pro-p groups. J. S. Wilson, *On the structure of compact torsion groups*, Monatsh. Math. 96 (1983), 57–66, reduced the general case to it, using the classification of finite simple groups. The case K = 1 of the answer is equivalent to this theorem.
- **Known before:** In an [answer](https://mathoverflow.net/a/212011) and comments on MathOverflow in 2015, Yassine Guerboussa explained the cases where K is normal and where one n works for all g, and gave a partial reduction of the general case. Our proof also uses the first step of that reduction. In December 2026, huynd2210 posted a Lean proof on [Left to Solve](https://lefttosolve.com/p/mo-196154) for groups with a dense finitely generated subgroup that is virtually solvable. We have not checked it.
- **New, as far as we know:** the answer for all closed subgroups K. We searched arXiv, Hexagon, Zenodo, GitHub, Semantic Scholar and the web, but not MathSciNet or Google Scholar.
- **In Lean:** the conclusions of the two answers are the negations of the two existence statements in Google DeepMind's [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/Mathoverflow/196154.lean).
- **Written by:** Claude Opus 5.6 found the proof, and wrote the Lean code and the paper. GPT-6.3 Astra audited the statements and the match between paper and Lean proof. Not peer reviewed.

## Checking the Lean proof

[`RelativeBurnsideChallenge.lean`](RelativeBurnsideChallenge.lean) holds only the two answers and the definitions they use, so that is the file to read. To build the proof:

    lake exe cache get
    lake build

Some facts about profinite groups come from [Tau Ceti](https://github.com/TauCetiProject/TauCeti). The first build compiles the part of it that is used, which takes a few minutes.

To check that the proof matches the challenge file and uses only the standard axioms (needs `bubblewrap`):

    lake comparator --config comparator.json

If you're working on this problem, know of earlier work, or spot an error, please open an issue. Released under the [Apache 2.0 licence](LICENSE).
