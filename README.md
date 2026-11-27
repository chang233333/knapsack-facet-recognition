# Fixed-parameter recognition of knapsack facets by parity midpoints

The manuscript gives a fixed-parameter algorithm for deciding whether an inequality defines a facet of a binary knapsack polytope. The parameter $K$ is the number of distinct positive coefficients in the candidate inequality.

[Read the paper (PDF)](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Cite this work](CITATION.bib)

SMC · 2026 · Preprint

## Main results

- Improves the earlier $n^{K+O(1)}$ recognition bound to $f(K)\operatorname{poly}(n,L)$, where $L$ is the binary input length.
- Computes the tight-face dimension and an affine basis when the tight face is nonempty, using integer programs with at most $2(K+1)$ variables.
- Uses same-parity midpoints and one-coordinate slices to recover the span of tight points.

**Original problem:** [Chen and Zhu, *The complexity of recognizing facets for the knapsack polytope*, Section 5](https://doi.org/10.1287/moor.2024.0481).

Preprint; not yet peer reviewed. The supplied Python program checks the representative span by exact enumeration on small instances.

## Lean supplement

[MidpointRank.lean](lean/Proofs/MidpointRank.lean) proves the prefix identity, the single exceptional-pair bound and the induction that spans every feasible profile under the midpoint and representative hypotheses. The paper constructs those profiles and gives the integer programming complexity.

The project uses Lean 4.29.0 and pins mathlib to commit `8a178386ffc0f5fef0b77738bb5449d50efeea95`. With [Elan](https://github.com/leanprover/elan) installed, run from the repository root:

```sh
cd lean
lake exe cache get
lake build
```

## Reproduce the example

The exact Python check compares the representative span with every tight binary point on small instances. It includes a 14-item example with an exceptional pair in a nonrepresentative profile and 80 seeded instances.

From the repository root, using Python 3.10 or later:

```sh
python examples/verify_midpoint.py
```

## Build the paper

The vector figure is included. Its Matplotlib source is [draw_prefix.py](figures/draw_prefix.py). Running `python figures/draw_prefix.py` from the repository root regenerates it.

Build the PDF with [Tectonic](https://tectonic-typesetting.github.io/) from the repository root:

```sh
cd paper
tectonic main.tex
```

## Citation and contact

SMC. (2026). *Fixed-parameter recognition of knapsack facets by parity midpoints*. Preprint.

Citation metadata: [BibTeX](CITATION.bib) · [CFF](CITATION.cff).
If you build on this work, please cite the preprint. Questions, corrections and related results are welcome via GitHub Issues. If you find it useful, please star the repository.

This research was developed with AI assistance. The manuscript and supporting materials are provided for independent review.
