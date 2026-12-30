# `HypergraphHajnalSzemeredi`: Standalone Lean 4.37.0 Formalization

**Author:** James Kurz (`james.kurz@gmail.com`, [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)), Independent Researcher.

This directory holds the standalone **Lean 4.37.0** + Mathlib `v4.37.0` library (`HypergraphHajnalSzemeredi`) accompanying *From Fractional Clique Decompositions to Hypergraph Clique Factors: Two Formally Verified Structural Reductions* ([`../paper/paper.pdf`](../paper/paper.pdf)).

## Verification Summary

- **Toolchain:** `leanprover/lean4:v4.37.0` (pinned in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json)).
- **Inventory:** `5` `module`-headed `.lean` files (`3,276` lines total), with `32` audited declarations checked by `#check` and `#print axioms` in [`Audit.lean`](Audit.lean).
- **Hygiene and axioms:** `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`. Every audited declaration depends strictly on `[propext, Classical.choice, Quot.sound]`.
- **Cryptographic build log:** Full Lean 4.37.0 verification output and byte-exact SHA-256 hashes of all 5 `.lean` files are recorded in [`../EPYC_VERIFY_LOG.txt`](../EPYC_VERIFY_LOG.txt).

## Reproducing the Lean Build

From this directory (requires [elan](https://github.com/leanprover/elan) and Git):

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

Or from the repository root:

```sh
./verify_all.sh --lean
```

## Module Map

- [`HypergraphHajnalSzemeredi.lean`](HypergraphHajnalSzemeredi.lean) (`30` lines): root library entry point importing all three modules.
- [`HypergraphHajnalSzemeredi/NeumannReduction.lean`](HypergraphHajnalSzemeredi/NeumannReduction.lean) (`1,227` lines, `13` audited declarations): finite simple $r$-graphs, double-counting vertex and pair degree bounds, fractional clique-decomposition vertex and pair sum identities, Sherman-Morrison rank-one inversion, $\ell_\infty$ contraction $\|B_0 E\|_\infty \le 2/9$, and Banach fixed-point existence of explicit strictly positive vertex weights $\beta_u > 0$ ($\alpha \beta_u \ge 3/(7q)$) yielding exact uniform and perturbed fractional $K_q^{(r)}$-factors.
- [`HypergraphHajnalSzemeredi/DivisibilityTransfer.lean`](HypergraphHajnalSzemeredi/DivisibilityTransfer.lean) (`805` lines, `8` audited declarations): the $(n - 1)$-vertex merged-vertex common-link hypergraph $G_{u,v}^*$, case-specific and unified real codegree lower bounds, $q$-extendability extraction from covering of $G_{u,v}^*$, transferral-lattice construction of signed integral $K_q^{(r)}$-factors (`integralFactor_of_qExtendable`), and complement duality for equitable proper hypergraph colorings (`equitableColoring_of_cliqueFactor`).
- [`HypergraphHajnalSzemeredi/ThresholdTransfer.lean`](HypergraphHajnalSzemeredi/ThresholdTransfer.lean) (`1,130` lines, `11` audited declarations): formal `sInf` threshold definitions, Lang $+\mu$-slack and $q \mid n$ vs. all-$n$ convention bridges (`sInf_slack_eq_sInf`, `sInf_div_slack_eq_sInf`, `covThreshold_div_eq_all`, `spaThreshold_div_eq_all`), asymptotic threshold transfers (`covThreshold_le_spaThreshold`, `spaThreshold_le_max_fracDecomp`, `divThreshold_le_half_one_add_cov`, `divThreshold_le_half_one_add_spa`), conditional all-$q$ logarithmic order assembly (`sharp_hypergraph_hajnal_szemeredi_order`, `sharp_hypergraph_hajnal_szemeredi_order_from_lang_div`), and equitable coloring transfer (`equitable_coloring_threshold_transfer`).
- [`Audit.lean`](Audit.lean) (`84` lines): `#check` and `#print axioms` verification for all `32` audited declarations.
- [`formalization.yaml`](formalization.yaml): structured metadata and explicit scope declaration.

## Explicit Scope Boundary

The two structural reductions (Theorems 1.1 and 1.2) and the threshold convention bridges (Lemma 2.2) are completely proved and machine-checked unconditionally in this library. The asymptotic order assembly theorems in `ThresholdTransfer.lean` take the four external literature results (Lang `arXiv:2308.12281v3` Theorem 1.1, the fractional clique decomposition bound `hexagon:2612.11926` Theorem 1.1, Lu-Székely 2007, and the codegree Turán lower bound of Kostochka-Mubayi-Verstraëte / Lo-Zhao) as explicit Lean hypotheses; those external results are not formalized here.
