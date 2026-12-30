# From Fractional Clique Decompositions to Hypergraph Clique Factors

**James Kurz** · Independent Researcher · [james.kurz@gmail.com](mailto:james.kurz@gmail.com) · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)

A weighted cover of a dense hypergraph's edges already carries enough structural information to partition every vertex into disjoint cliques of fixed size, provided two algebraic reductions handle irregular vertex degrees and integer divisibility. For ordinary pairwise networks, the classical Hajnal–Szemerédi theorem settled this density threshold in 1970, whereas for multi-way networks ($r$-uniform hypergraphs, $r \ge 3$) the logarithmic order of the codegree threshold resisted proof until late 2026. This repository proves and machine-verifies both structural reductions in Lean 4.37.0 for every uniformity $r \ge 3$, turning any fractional clique decomposition directly into spanning clique factors and balanced conflict-free colorings for all sufficiently large vertex counts.

As an application, feeding an existing logarithmic edge-cover bound into these two machine-checked reductions alongside Richard Lang's barrier decomposition framework yields a short, completely independent proof of the sharp logarithmic threshold order for hypergraph clique factors and equitable proper hypergraph colorings. Nikita Lebedev (`arXiv:2612.37665v1`, December 22, 2026, Corollary 18.5) established this sharp asymptotic order shortly prior via independent sets in hypergraphs with forbidden intersections; our proof routes instead through fractional edge decompositions and two self-contained structural reductions, independent of both Lebedev's forbidden-intersection method and the discharging-LP approach of Delcourt, Henderson, Lesgourgues, and Postle (`arXiv:2611.26513v1`).

[Read the paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Lean 4.37.0 formalization](lean/) · [EPYC verification log](EPYC_VERIFY_LOG.txt) · [Exact rational verifier](scripts/verify_neumann_factor.py)

## Main results

For integers $q > r \ge 3$, let $\delta_{q,r}$ denote the asymptotic minimum $(r-1)$-degree (codegree) threshold guaranteeing that every sufficiently large $n$-vertex simple $r$-graph $G$ with $q \mid n$ contains a spanning $K_q^{(r)}$-factor (a partition of $V(G)$ into vertex-disjoint copies of the complete $r$-graph $K_q^{(r)}$). Let $\delta_{r-1}^*(K_q^{(r)})$ denote the corresponding threshold for admitting a fractional $K_q^{(r)}$-decomposition of the edges of $G$, and let $\delta_{q,r}^{\mathrm{Spa}}$, $\delta_{q,r}^{\mathrm{Div}}$, and $\delta_{q,r}^{\mathrm{Cov}}$ denote Lang's space (fractional factor), divisibility (signed integral factor), and covering thresholds.

1. **Neumann-series reduction from fractional decompositions to fractional factors (Theorem 1.1).** Whenever $n \ge 10q$, $0 \le \gamma \le 1/(10q)$, and $\delta_{r-1}(G) \ge (1 - \gamma)(n - r + 1)$, any fractional $K_q^{(r)}$-decomposition $w$ of $G$ transfers to an exact fractional $K_q^{(r)}$-factor by linear vertex reweighting $\omega(Q) = w(Q)\sum_{v \in Q} \beta_v$. The proof handles non-regular vertex and pair degrees via Sherman-Morrison inversion and a Neumann series with explicit $\ell_\infty$ contraction ratio at most $2/9$, realizing any perturbed vertex demand vector $\|t - \mathbf{1}\|_\infty \le 1/(10q)$ with strictly positive weights $\alpha \beta_u \ge 3/(7q)$ ($\alpha \beta_u \ge 5/(7q)$ for uniform $t = \mathbf{1}$). Consequently,
   $$\delta_{q,r}^{\mathrm{Spa}} \;\le\; \max\Bigl\{\delta_{r-1}^*(K_q^{(r)}),\; 1 - \frac{1}{10q}\Bigr\}.$$

2. **Merged-vertex common-link divisibility transfer (Theorem 1.2).** Merging any two distinct vertices $u, v \in V(G)$ into a single vertex whose link is the common link $L_G(u) \cap L_G(v)$ yields an $(n - 1)$-vertex simple $r$-graph $G_{u,v}^*$ whose missing codegree fraction at most doubles. Covering that merged vertex produces a $(q - 1)$-clique extending with both $u$ and $v$ ($q$-extendability), placing every transferral $\mathbf{1}_u - \mathbf{1}_v$ directly in the clique lattice and constructing a signed integral $K_q^{(r)}$-factor whenever $q \mid n$. This establishes
   $$\delta_{q,r}^{\mathrm{Div}} \;\le\; \frac{1 + \delta_{q,r}^{\mathrm{Cov}}}{2} \;\le\; \frac{1 + \delta_{q,r}^{\mathrm{Spa}}}{2},$$
   bypassing the $\gcd(F) = 1$ condition in Lang's Corollary 5.5 (which fails for $K_q^{(r)}$ because $\gcd(K_q^{(r)}) = \infty$; Remark 1.3 gives an explicit unbalanced complete $q$-partite counterexample showing $q$-connectivity alone does not imply an integral $K_q^{(r)}$-factor).

3. **Threshold convention translations (Lemma 2.2).** We prove and formalize the exact translations matching Lang's $\operatorname{Hom}(K_q^{(r)})$-tiling conventions to simple $r$-graph clique factors: homomorphism injectivity, $n$ vs. $n - r + 1$ codegree normalization, $+\mu$ density slack equivalence, and the exact equalities $\delta_{q,r}^{\mathrm{Spa,div}} = \delta_{q,r}^{\mathrm{Spa}}$ and $\delta_{q,r}^{\mathrm{Cov,div}} = \delta_{q,r}^{\mathrm{Cov}}$ linking $q \mid n$ to all sufficiently large orders.

4. **Independent derivation of the sharp logarithmic clique-factor and equitable-coloring thresholds (Theorem 1.4, Corollaries 1.5 and 1.6).** Combining Theorems 1.1 and 1.2 with Lang's barrier decomposition (`arXiv:2308.12281v3`, Theorem 1.1), the logarithmic fractional clique decomposition bound (`hexagon:2612.11926`), Lu and Székely (2007) for finitely many small $q$, and the codegree Turán lower bound (Kostochka, Mubayi, and Verstraëte 2014; Lo and Zhao 2018) yields constants $0 < c_r \le C_r$ such that for every fixed $r \ge 3$ and all integers $q > r$,
   $$1 - C_r \frac{\log q}{q^{r-1}} \;\le\; \delta_{q,r} \;\le\; 1 - c_r \frac{\log q}{q^{r-1}}.$$
   Taking complements gives the matching sharp maximum-codegree threshold $\Delta_{r-1}(H) \le c'_r (\log q / q^{r-1}) n$ for equitable proper hypergraph colorings, both for $q \mid n$ (all color classes of size $q$) and, via greedy extraction of at most $q - 1$ independent $(q - 1)$-sets, for all sufficiently large $n$ with $\lceil n/q \rceil$ colors (class sizes $q - 1$ and $q$). Combined with prior results, four codegree thresholds (one copy of $K_q^{(r)}$, a spanning $K_q^{(r)}$-factor, a fractional $K_q^{(r)}$-decomposition, and a near-complete edge packing) all share the same deficit order $\Theta_r(\log q / q^{r-1})$.

## Dependency scope

| Component | Mathematical content | Verification status |
| :--- | :--- | :--- |
| Neumann-series reduction (Theorem 1.1) | Double-counting bounds, Sherman-Morrison inverse, $\|B_0 E\|_\infty \le 2/9$, explicit positive $\beta$ ($\alpha \beta_u \ge 3/(7q)$), uniform and perturbed fractional $K_q^{(r)}$-factors | Proved unconditionally here; Lean 4.37.0 ([`NeumannReduction.lean`](lean/HypergraphHajnalSzemeredi/NeumannReduction.lean)) and exact $\mathbb{Q}$ Python verifier |
| Merged-vertex divisibility transfer (Theorem 1.2) | Common-link gadget $G_{u,v}^*$, case-specific and real codegree bounds, $q$-extendability, transferral-lattice integral factor, complement coloring duality | Proved unconditionally here; Lean 4.37.0 ([`DivisibilityTransfer.lean`](lean/HypergraphHajnalSzemeredi/DivisibilityTransfer.lean)) and exact $\mathbb{Q}$ Python verifier |
| Convention translations, order assembly, and coloring (Sections 2 and 5) | Lang $+\mu$-slack and $q \mid n$ vs. all-$n$ equalities, asymptotic threshold transfers, all-$q$ logarithmic order assembly, complement equitable coloring | Proved here; Lean 4.37.0 ([`ThresholdTransfer.lean`](lean/HypergraphHajnalSzemeredi/ThresholdTransfer.lean), taking external theorems as explicit hypotheses) |
| External literature inputs (a)-(d) | Lang (`arXiv:2308.12281v3`, Theorem 1.1); fractional decomposition (`hexagon:2612.11926`, Theorem 1.1); Lu-Székely (2007); Kostochka-Mubayi-Verstraëte (2014) / Lo-Zhao (2018) | Cited literature (not formalized in this repository; note `hexagon:2612.11926` is a preprint with astronomically weak small-$q$ constants, e.g. $c_3^{\mathrm{M2}} = 10^{-34}$) |

## Lean 4.37.0 formalization and exact verification

The standalone Lean 4.37.0 library [`lean/`](lean/) (`HypergraphHajnalSzemeredi`, pinned to Mathlib `v4.37.0`) consists of **5 `module`-headed `.lean` files totaling 3,276 lines** and **32 checked declarations** in [`lean/Audit.lean`](lean/Audit.lean):

- [`lean/HypergraphHajnalSzemeredi.lean`](lean/HypergraphHajnalSzemeredi.lean) (30 lines): root library import file.
- [`lean/HypergraphHajnalSzemeredi/NeumannReduction.lean`](lean/HypergraphHajnalSzemeredi/NeumannReduction.lean) (1,227 lines, 13 checked declarations): simple $r$-graphs, double-counting degree bounds, fractional decomposition vertex/pair sums, Sherman-Morrison inversion, $\ell_\infty$ contraction $\|B_0 E\|_\infty \le 2/9$, and Banach fixed-point existence of strictly positive weights (`weightedFracFactor_of_fracDecomp_explicit`, `fracFactor_of_fracDecomp`, `fracFactor_of_fracDecomp_norm_n`).
- [`lean/HypergraphHajnalSzemeredi/DivisibilityTransfer.lean`](lean/HypergraphHajnalSzemeredi/DivisibilityTransfer.lean) (805 lines, 8 checked declarations): merged hypergraph $G_{u,v}^*$, case-specific and unified real codegree lower bounds, $q$-extendability extraction, transferral-lattice signed integral factor (`integralFactor_of_qExtendable`), and complement equitable coloring duality (`equitableColoring_of_cliqueFactor`).
- [`lean/HypergraphHajnalSzemeredi/ThresholdTransfer.lean`](lean/HypergraphHajnalSzemeredi/ThresholdTransfer.lean) (1,130 lines, 11 checked declarations): formal `sInf` threshold definitions, Lang $+\mu$-slack and $q \mid n$ vs. all-$n$ translations (`covThreshold_div_eq_all`, `spaThreshold_div_eq_all`), asymptotic transfers (`spaThreshold_le_max_fracDecomp`, `divThreshold_le_half_one_add_cov`), conditional order assembly (`sharp_hypergraph_hajnal_szemeredi_order`, `sharp_hypergraph_hajnal_szemeredi_order_from_lang_div`), and equitable coloring transfer (`equitable_coloring_threshold_transfer`).
- [`lean/Audit.lean`](lean/Audit.lean) (84 lines): `#check` and `#print axioms` verification for all 32 declarations.

A full clean build recorded in [`EPYC_VERIFY_LOG.txt`](EPYC_VERIFY_LOG.txt) (Lean 4.37.0, Mathlib `v4.37.0`) completed with zero errors, zero warnings, zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, and every checked declaration depending strictly on `[propext, Classical.choice, Quot.sound]`, along with a byte-exact SHA-256 manifest of all 5 `.lean` source files.

The zero-dependency Python 3 verifier [`scripts/verify_neumann_factor.py`](scripts/verify_neumann_factor.py) uses exact `fractions.Fraction` arithmetic to check asymmetric non-regular $3$-graphs ($q = 4$, $n \in \{8, 9\}$) and $4$-graphs ($q = 5$, $n = 10$), exact uniform and perturbed vertex coverage, merged-vertex codegree bounds, exact transferral-lattice integral factors when $q \mid n$, and the exact contractive bounds at $n = 10q$ for $(r, q) \in \{(3, 4), (4, 5)\}$.

## Reproducing the checks

Run the exact rational Python verifier, YAML metadata validation, Lean 4 static hygiene check, SHA-256 manifest verification against `EPYC_VERIFY_LOG.txt`, and temporary-directory LaTeX build (skipping the Lean compiler):

```sh
./verify_all.sh --python-only
```

To build and kernel-check the full Lean 4.37.0 formalization (`HypergraphHajnalSzemeredi` and `Audit.lean`, requires [elan](https://github.com/leanprover/elan)):

```sh
./verify_all.sh --lean
```

Or run the exact rational verifier directly:

```sh
python3 -B -W error scripts/verify_neumann_factor.py
```

## Repository layout

- [`paper/`](paper/): Manuscript ([`paper.tex`](paper/paper.tex) and [`paper.pdf`](paper/paper.pdf)) and CC BY 4.0 notice ([`paper/LICENSE.md`](paper/LICENSE.md)).
- [`lean/`](lean/): Standalone Lean 4.37.0 + Mathlib `v4.37.0` library (`5` `module`-headed `.lean` files, `3,276` lines, `32` checked declarations), [`lean/README.md`](lean/README.md), and [`lean/formalization.yaml`](lean/formalization.yaml).
- [`scripts/`](scripts/): Zero-dependency exact rational verifier [`verify_neumann_factor.py`](scripts/verify_neumann_factor.py) and wrapper [`verify_all.sh`](scripts/verify_all.sh).
- [`EPYC_VERIFY_LOG.txt`](EPYC_VERIFY_LOG.txt): Complete Lean 4.37.0 build output, axiom audit, line counts, and SHA-256 source manifest.
- [`verify_all.sh`](verify_all.sh): One-command local runner matching [`.github/workflows/verify.yml`](.github/workflows/verify.yml).

## Program Context

Two Lean 4.37.0 reductions connect fractional edge covers to vertex partitions in **Program IV (Absorbers, Fractional Decompositions & Hypergraph Factors)** ([`program-design-thresholds`](https://github.com/jameskurz-personal?tab=repositories&q=topic:program-design-thresholds)), turning fractional clique decompositions directly into spanning $K_q^{(r)}$-factors and equitable hypergraph colorings.

The main application takes the logarithmic fractional threshold from [`fractional-clique-threshold-hypergraphs`](https://github.com/jameskurz-personal/fractional-clique-threshold-hypergraphs) (which sharpened [`hypergraph-fractional-clique-decompositions`](https://github.com/jameskurz-personal/hypergraph-fractional-clique-decompositions)). Other repositories in Program IV cover clique absorbers ([`clique-absorber-density`](https://github.com/jameskurz-personal/clique-absorber-density), [`absorber-density-barriers`](https://github.com/jameskurz-personal/absorber-density-barriers)), graph and partite decompositions ([`fractional-clique-decompositions-graphs`](https://github.com/jameskurz-personal/fractional-clique-decompositions-graphs), [`pair-marginal-extension-partite-cliques`](https://github.com/jameskurz-personal/pair-marginal-extension-partite-cliques)), and random packings ([`random-hypergraph-decompositions`](https://github.com/jameskurz-personal/random-hypergraph-decompositions)). All seven research programs are listed at [`jameskurz-personal`](https://github.com/jameskurz-personal/jameskurz-personal).

## About

**Authorship and AI disclosure.** I set the mathematical goals and directed the research. AI systems contributed substantially to proof exploration, exposition, Lean 4 formalization, and verification scripts. Every one of the 32 checked declarations in `lean/` is verified by the Lean 4.37.0 kernel using only the standard axioms `[propext, Classical.choice, Quot.sound]`; I have not checked every line of every written proof in the manuscript by hand, and the manuscript has not yet undergone external human peer review. The two structural reductions (Theorems 1.1 and 1.2) and convention translations (Lemma 2.2) are unconditional and machine-checked, whereas the asymptotic order derivation (Theorem 1.4 and Corollaries 1.5 and 1.6) relies on the four cited external inputs listed in the scope table above. Corrections and feedback are welcome at [james.kurz@gmail.com](mailto:james.kurz@gmail.com).

**License and citation.** Code, verification scripts, CI files, and the Lean 4.37.0 formalization are released under the [MIT License](LICENSE). The manuscript (`paper/paper.pdf`, `paper/paper.tex`), figures, and documentation are released under [CC BY 4.0](paper/LICENSE.md). Citation metadata is provided in [CITATION.cff](CITATION.cff).
