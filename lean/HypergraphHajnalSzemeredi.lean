module

public import HypergraphHajnalSzemeredi.NeumannReduction
public import HypergraphHajnalSzemeredi.DivisibilityTransfer
public import HypergraphHajnalSzemeredi.ThresholdTransfer

/-!
# Root Library: Lean 4.37.0 Core Formalization for *From Fractional Clique Decompositions to Hypergraph Clique Factors: Two Formally Verified Structural Reductions*

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Imports the three zero-`sorry`, zero-`native_decide` Lean 4.37.0 modules:
1. `HypergraphHajnalSzemeredi.NeumannReduction`: exact double-counting vertex/pair degree
   bounds, fractional clique-decomposition to vertex/pair sum identities, Sherman-Morrison
   rank-one inversion, `ℓ_∞` contraction `‖B₀ E‖_∞ ≤ 2 / 9 < 1`, and Banach fixed-point
   existence of explicit strictly positive vertex weights `β > 0` (`3 / (7 q) ≤ α * β u`)
   giving exact uniform and vertex-weighted fractional `K_q^(r)`-factors.
2. `HypergraphHajnalSzemeredi.DivisibilityTransfer`: the `(n - 1)`-vertex merged-vertex
   common-link gadget `G_{u,v}^*`, case-specific and real minimum-codegree transfers,
   `q`-extendability from covering of `G_{u,v}^*`, transferral-lattice construction of
   integral `K_q^(r)`-factors, and complement duality for equitable proper colorings.
3. `HypergraphHajnalSzemeredi.ThresholdTransfer`: threshold convention bridges (`+ μ`-slack
   equivalence and `q ∣ n` vs. all-`n` equality `spaThreshold_div_eq_all`,
   `covThreshold_div_eq_all`), asymptotic threshold transfers
   `δ_{q,r}^{Cov} ≤ δ_{q,r}^{Spa} ≤ max(δ_{r-1}^*(K_q^(r)), 1 - 1 / (10 q))` and
   `δ_{q,r}^{Div} ≤ (1 + δ_{q,r}^{Cov}) / 2`, and the independent assembly of the sharp
   `Θ_r(log q / q^(r - 1))` Hypergraph Hajnal-Szemeredi order and equitable coloring
   threshold from Lang (2023, v3), fractional clique decompositions (`hexagon:2612.11926`),
   Lu-Szekely (2007), and the codegree Turan lower bound.
-/
