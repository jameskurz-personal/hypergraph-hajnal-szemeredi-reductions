module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic

/-!
# From Fractional Clique Decompositions to Hypergraph Clique Factors: Palomar Challenge

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Standalone Mathlib-only challenge specification for the 14 flagship theorems of
`HypergraphHajnalSzemeredi` on finite simple `r`-uniform hypergraphs (`SimpleHypergraph V r`):

1. **Neumann-series reduction (Theorem 1.1(i)--(iii)):** `weightedFracFactor_of_fracDecomp_explicit`,
   `fracFactor_of_fracDecomp`, `fracFactor_of_fracDecomp_norm_n`, and `spaThreshold_le_max_fracDecomp`.
2. **Merged-vertex divisibility transfer (Lemma 4.2(ii)--(iii), Proposition 4.3, Theorem 1.2):**
   `mergedHypergraph_codegree_real_ge`, `merged_clique_gives_extension`,
   `integralFactor_of_qExtendable`, `divThreshold_le_half_one_add_cov`, and
   `divThreshold_le_half_one_add_spa`.
3. **Threshold convention bridges (Lemma 2.2(iv)):** `covThreshold_div_eq_all` and
   `spaThreshold_div_eq_all`.
4. **Sharp logarithmic order assembly and equitable coloring duality (Theorem 1.4, Corollary 1.5(i)):**
   `equitableColoring_of_cliqueFactor`, `sharp_hypergraph_hajnal_szemeredi_order_from_lang_div`,
   and `equitable_coloring_threshold_transfer`.
-/

@[expose] public section

namespace PalomarHypHS

open Finset BigOperators

/-- A finite simple `r`-uniform hypergraph on vertex type `V`. -/
structure SimpleHypergraph (V : Type*) [Fintype V] [DecidableEq V] (r : ℕ) where
  edges : Finset (Finset V)
  uniform : ∀ e ∈ edges, e.card = r

namespace SimpleHypergraph

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

/-- The family of `q`-cliques of `G`: `q`-element subsets of `V` all of whose `r`-subsets are
edges of `G`. -/
def cliques (G : SimpleHypergraph V r) (q : ℕ) : Finset (Finset V) :=
  ((Finset.univ : Finset V).powersetCard q).filter
    (fun Q => ∀ e ∈ Q.powersetCard r, e ∈ G.edges)

/-- The `(r - 1)`-codegree of a subset `S ⊆ V`: number of edges of `G` containing `S`. -/
def codegree (G : SimpleHypergraph V r) (S : Finset V) : ℕ :=
  (G.edges.filter (fun e => S ⊆ e)).card

/-- `G` has minimum `(r - 1)`-degree at least `d`. -/
def HasMinCodegree (G : SimpleHypergraph V r) (d : ℕ) : Prop :=
  ∀ S ∈ (Finset.univ : Finset V).powersetCard (r - 1), d ≤ G.codegree S

/-- A fractional `K_q^(r)`-decomposition of `G`. -/
def IsFracDecomp (G : SimpleHypergraph V r) (q : ℕ) (w : Finset V → ℝ) : Prop :=
  (∀ Q ∈ G.cliques q, 0 ≤ w Q) ∧
  (∀ e ∈ G.edges, ∑ Q ∈ (G.cliques q).filter (fun Q => e ⊆ Q), w Q = 1)

/-- A fractional `K_q^(r)`-factor of `G` (every vertex covered to total weight `1`). -/
def IsFracFactor (G : SimpleHypergraph V r) (q : ℕ) (ω : Finset V → ℝ) : Prop :=
  (∀ Q ∈ G.cliques q, 0 ≤ ω Q ∧ ω Q ≤ 1) ∧
  (∀ u : V, ∑ Q ∈ (G.cliques q).filter (fun Q => u ∈ Q), ω Q = 1)

/-- A vertex-weighted fractional `K_q^(r)`-factor of `G` with target demand `t : V → ℝ`. -/
def IsWeightedFracFactor (G : SimpleHypergraph V r) (q : ℕ) (t : V → ℝ)
    (ω : Finset V → ℝ) : Prop :=
  (∀ Q ∈ G.cliques q, 0 ≤ ω Q) ∧
  (∀ u : V, ∑ Q ∈ (G.cliques q).filter (fun Q => u ∈ Q), ω Q = t u)

/-- Every vertex of `G` is covered by at least one `q`-clique of `G`. -/
def IsCliqueCovered (G : SimpleHypergraph V r) (q : ℕ) : Prop :=
  ∀ u : V, ∃ Q ∈ G.cliques q, u ∈ Q

/-- An integral `K_q^(r)`-factor of `G`: integer clique weights summing to `1` at every vertex. -/
def IsIntegralFactor (G : SimpleHypergraph V r) (q : ℕ) (ω : Finset V → ℤ) : Prop :=
  ∀ u : V, ∑ Q ∈ (G.cliques q).filter (fun Q => u ∈ Q), ω Q = 1

/-- `G` is `q`-extendable: for every `u ≠ v`, there is a `(q - 1)`-set `K` disjoint from `{u, v}`
such that both `K ∪ {u}` and `K ∪ {v}` are `q`-cliques of `G`. -/
def IsQExtendable (G : SimpleHypergraph V r) (q : ℕ) : Prop :=
  ∀ u v : V, u ≠ v →
    ∃ K : Finset V, K.card = q - 1 ∧ u ∉ K ∧ v ∉ K ∧
      insert u K ∈ G.cliques q ∧ insert v K ∈ G.cliques q

/-- A `K_q^(r)`-factor (perfect tiling) of `G`: a collection of pairwise disjoint `q`-cliques
covering every vertex of `G`. -/
def HasCliqueFactor (G : SimpleHypergraph V r) (q : ℕ) : Prop :=
  ∃ F : Finset (Finset V),
    (∀ Q ∈ F, Q ∈ G.cliques q) ∧
    (∀ Q₁ ∈ F, ∀ Q₂ ∈ F, Q₁ ≠ Q₂ → Disjoint Q₁ Q₂) ∧
    (∀ u : V, ∃ Q ∈ F, u ∈ Q)

/-- Maximum `(r - 1)`-codegree at most `D`. -/
def HasMaxCodegree (H : SimpleHypergraph V r) (D : ℕ) : Prop :=
  ∀ S ∈ (Finset.univ : Finset V).powersetCard (r - 1), H.codegree S ≤ D

/-- Complement `r`-uniform hypergraph `Hᶜ`. -/
def complement (H : SimpleHypergraph V r) : SimpleHypergraph V r where
  edges := ((Finset.univ : Finset V).powersetCard r).filter (fun e => e ∉ H.edges)
  uniform _e he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-- An `(n / q)`-equitable proper coloring of `H` (partition of `V` into independent `q`-sets,
i.e., sets containing no edge of `H`). -/
def HasEquitableColoring (H : SimpleHypergraph V r) (q : ℕ) : Prop :=
  ∃ C : Finset (Finset V),
    (∀ I ∈ C, I.card = q ∧ ∀ e ∈ H.edges, ¬ e ⊆ I) ∧
    (∀ I₁ ∈ C, ∀ I₂ ∈ C, I₁ ≠ I₂ → Disjoint I₁ I₂) ∧
    (∀ u : V, ∃ I ∈ C, u ∈ I)

/-- Push a finset in `{x : V // x ≠ v}` into `V`. -/
def liftFinset {v : V} (s : Finset {x : V // x ≠ v}) : Finset V :=
  s.map ⟨Subtype.val, Subtype.val_injective⟩

/-- The `(n - 1)`-vertex merged hypergraph `G_{u,v}^*` on `{x : V // x ≠ v}` where `⟨u, huv⟩`
represents the merged vertex with link `L_G(u) ∩ L_G(v)`. -/
def mergedHypergraph (G : SimpleHypergraph V r) (u v : V) (huv : u ≠ v) :
    SimpleHypergraph {x : V // x ≠ v} r where
  edges :=
    let uStar : {x : V // x ≠ v} := ⟨u, huv⟩
    ((Finset.univ : Finset {x : V // x ≠ v}).powersetCard r).filter fun e =>
      if uStar ∈ e then
        liftFinset e ∈ G.edges ∧ insert v ((liftFinset e).erase u) ∈ G.edges
      else
        liftFinset e ∈ G.edges
  uniform _e he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-! ### Finite-Graph Structural Reductions (Theorem 1.1(i)--(ii), Lemma 4.2, Proposition 4.3, Duality) -/

/-- **Theorem 1.1(i) (explicit positive vertex reweighting).** -/
theorem weightedFracFactor_of_fracDecomp_explicit (G : SimpleHypergraph V r) {q d : ℕ} {γ : ℝ}
    {w : Finset V → ℝ} {t : V → ℝ}
    (hr : 3 ≤ r) (hq : r < q) (hn : 10 * q ≤ Fintype.card V)
    (_hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / (10 * (q : ℝ)))
    (hmin : G.HasMinCodegree d)
    (hd : (1 - γ) * ((Fintype.card V - r + 1 : ℕ) : ℝ) ≤ (d : ℝ))
    (hw : G.IsFracDecomp q w)
    (ht : ∀ u : V, |t u - 1| ≤ 1 / (10 * (q : ℝ))) :
    ∃ β : V → ℝ,
      (∀ u : V, 0 < β u) ∧
      (∀ u : V, 3 / (7 * (q : ℝ)) ≤
        ((Nat.choose (Fintype.card V - 1) (r - 1) : ℝ) /
          (Nat.choose (q - 1) (r - 1) : ℝ)) * β u) ∧
      G.IsWeightedFracFactor q t (fun Q => w Q * ∑ v ∈ Q, β v) := by sorry

/-- **Theorem 1.1(ii) (exact uniform fractional `K_q^(r)`-factor from fractional decomposition).** -/
theorem fracFactor_of_fracDecomp (G : SimpleHypergraph V r) {q d : ℕ} {γ : ℝ}
    {w : Finset V → ℝ}
    (hr : 3 ≤ r) (hq : r < q) (hn : 10 * q ≤ Fintype.card V)
    (_hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / (10 * (q : ℝ)))
    (hmin : G.HasMinCodegree d)
    (hd : (1 - γ) * ((Fintype.card V - r + 1 : ℕ) : ℝ) ≤ (d : ℝ))
    (hw : G.IsFracDecomp q w) :
    ∃ ω : Finset V → ℝ, G.IsFracFactor q ω := by sorry

/-- **Theorem 1.1(ii) (`n`-normalized minimum codegree form).** -/
theorem fracFactor_of_fracDecomp_norm_n (G : SimpleHypergraph V r) {q d : ℕ} {γ : ℝ}
    {w : Finset V → ℝ}
    (hr : 3 ≤ r) (hq : r < q) (hn : 10 * q ≤ Fintype.card V)
    (_hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / (10 * (q : ℝ)))
    (hmin : G.HasMinCodegree d)
    (hd : (1 - γ) * (Fintype.card V : ℝ) ≤ (d : ℝ))
    (hw : G.IsFracDecomp q w) :
    ∃ ω : Finset V → ℝ, G.IsFracFactor q ω := by sorry

/-- **Lemma 4.2(ii) (minimum codegree transfer of the merged-vertex common-link gadget).** -/
theorem mergedHypergraph_codegree_real_ge (G : SimpleHypergraph V r) {d : ℕ} {γ : ℝ}
    (hr : 3 ≤ r) (hn : r ≤ Fintype.card V)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2)
    (hmin : G.HasMinCodegree d)
    (hd : (1 - γ) * (Fintype.card V : ℝ) ≤ (d : ℝ))
    {u v : V} (huv : u ≠ v)
    (T : Finset {x : V // x ≠ v})
    (hT : T ∈ (Finset.univ : Finset {x : V // x ≠ v}).powersetCard (r - 1)) :
    (1 - 2 * γ) * ((Fintype.card {x : V // x ≠ v} : ℕ) : ℝ) - 2 ≤
      ((mergedHypergraph G u v huv).codegree T : ℝ) := by sorry

/-- **Lemma 4.2(iii) (`q`-clique covering the merged vertex yields a common `(q - 1)`-extension).** -/
theorem merged_clique_gives_extension (G : SimpleHypergraph V r) {q : ℕ} {u v : V} (huv : u ≠ v)
    (Q : Finset {x : V // x ≠ v})
    (hQ : Q ∈ (mergedHypergraph G u v huv).cliques q)
    (huQ : (⟨u, huv⟩ : {x : V // x ≠ v}) ∈ Q) :
    ∃ K : Finset V, K.card = q - 1 ∧ u ∉ K ∧ v ∉ K ∧
      insert u K ∈ G.cliques q ∧ insert v K ∈ G.cliques q := by sorry

/-- **Proposition 4.3 (transferral-lattice signed integral `K_q^(r)`-factor from `q`-extendability).** -/
theorem integralFactor_of_qExtendable (G : SimpleHypergraph V r) {q : ℕ}
    (_hq : 0 < q) (hdvd : q ∣ Fintype.card V) (hn2 : 2 ≤ Fintype.card V)
    (hExt : G.IsQExtendable q) :
    ∃ ω : Finset V → ℤ, G.IsIntegralFactor q ω := by sorry

/-- **Corollary 1.5(i) complement duality (clique factor in `Hᶜ` gives equitable coloring of `H`).** -/
theorem equitableColoring_of_cliqueFactor (H : SimpleHypergraph V r) {q : ℕ}
    (hF : H.complement.HasCliqueFactor q) : H.HasEquitableColoring q := by sorry

end SimpleHypergraph

open SimpleHypergraph

/-! ### Asymptotic Threshold Definitions -/

/-- Property that every sufficiently large `n`-vertex `r`-graph with `δ_{r-1}(G) ≥ δ n` satisfies `P`. -/
def EventuallyAtThreshold (r : ℕ) (P : ∀ n : ℕ, SimpleHypergraph (Fin n) r → Prop)
    (δ : ℝ) : Prop :=
  0 ≤ δ ∧ δ ≤ 1 ∧
  ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (G : SimpleHypergraph (Fin n) r) (d : ℕ),
    G.HasMinCodegree d → δ * (n : ℝ) ≤ (d : ℝ) → P n G

/-- Same as `EventuallyAtThreshold`, restricted to `q ∣ n`. -/
def EventuallyAtDivThreshold (r q : ℕ) (P : ∀ n : ℕ, SimpleHypergraph (Fin n) r → Prop)
    (δ : ℝ) : Prop :=
  0 ≤ δ ∧ δ ≤ 1 ∧
  ∃ N₀ : ℕ, ∀ n ≥ N₀, q ∣ n → ∀ (G : SimpleHypergraph (Fin n) r) (d : ℕ),
    G.HasMinCodegree d → δ * (n : ℝ) ≤ (d : ℝ) → P n G

/-- Asymptotic minimum `(r - 1)`-degree threshold for fractional `K_q^(r)`-decompositions. -/
noncomputable def fracDecompThreshold (r q : ℕ) : ℝ :=
  sInf {δ : ℝ | EventuallyAtThreshold r (fun _ G => ∃ w, G.IsFracDecomp q w) δ}

/-- Asymptotic minimum `(r - 1)`-degree threshold `δ_{q,r}^{Spa}` for fractional `K_q^(r)`-factors. -/
noncomputable def spaThreshold (r q : ℕ) : ℝ :=
  sInf {δ : ℝ | EventuallyAtThreshold r (fun _ G => ∃ ω, G.IsFracFactor q ω) δ}

/-- Same as `spaThreshold`, restricted to `q ∣ n`. -/
noncomputable def spaThresholdDiv (r q : ℕ) : ℝ :=
  sInf {δ : ℝ | EventuallyAtDivThreshold r q (fun _ G => ∃ ω, G.IsFracFactor q ω) δ}

/-- Asymptotic minimum `(r - 1)`-degree threshold `δ_{q,r}^{Cov}` for `K_q^(r)`-coverings. -/
noncomputable def covThreshold (r q : ℕ) : ℝ :=
  sInf {δ : ℝ | EventuallyAtThreshold r (fun _ G => G.IsCliqueCovered q) δ}

/-- Same as `covThreshold`, restricted to `q ∣ n`. -/
noncomputable def covThresholdDiv (r q : ℕ) : ℝ :=
  sInf {δ : ℝ | EventuallyAtDivThreshold r q (fun _ G => G.IsCliqueCovered q) δ}

/-- Asymptotic minimum `(r - 1)`-degree threshold `δ_{q,r}^{Div}` for integral `K_q^(r)`-factors. -/
noncomputable def divThreshold (r q : ℕ) : ℝ :=
  sInf {δ : ℝ | EventuallyAtDivThreshold r q (fun _ G => ∃ ω, G.IsIntegralFactor q ω) δ}

/-- Asymptotic minimum `(r - 1)`-degree threshold `δ_{q,r}` for `K_q^(r)`-factors. -/
noncomputable def factorThreshold (r q : ℕ) : ℝ :=
  sInf {δ : ℝ | EventuallyAtDivThreshold r q (fun _ G => G.HasCliqueFactor q) δ}

/-! ### Asymptotic Threshold Bridges, Transfers, and Order Assembly (Lemma 2.2(iv), Theorems 1.1(iii), 1.2, 1.4, Corollary 1.5(i)) -/

/-- **Lemma 2.2(iv) (covering threshold: `q ∣ n` equals all `n`).** -/
theorem covThreshold_div_eq_all {r q : ℕ} (hr : 2 ≤ r) (hq : r < q) :
    covThresholdDiv r q = covThreshold r q := by sorry

/-- **Lemma 2.2(iv) (space threshold: `q ∣ n` equals all `n`).** -/
theorem spaThreshold_div_eq_all {r q : ℕ} (hr : 2 ≤ r) (hq : r < q) :
    spaThresholdDiv r q = spaThreshold r q := by sorry

/-- **Theorem 1.1(iii) (space threshold transfer from fractional clique decompositions).** -/
theorem spaThreshold_le_max_fracDecomp {r q : ℕ} (hr : 3 ≤ r) (hq : r < q) :
    spaThreshold r q ≤ max (fracDecompThreshold r q) (1 - 1 / (10 * (q : ℝ))) := by sorry

/-- **Theorem 1.2 (universal divisibility-to-covering threshold transfer).** -/
theorem divThreshold_le_half_one_add_cov {r q : ℕ} (hr : 3 ≤ r) (hq : r < q) :
    divThreshold r q ≤ (1 + covThreshold r q) / 2 := by sorry

/-- **Theorem 1.2 corollary (`δ_{q,r}^{Div} ≤ (1 + δ_{q,r}^{Spa}) / 2`).** -/
theorem divThreshold_le_half_one_add_spa {r q : ℕ} (hr : 3 ≤ r) (hq : r < q) :
    divThreshold r q ≤ (1 + spaThreshold r q) / 2 := by sorry

/-- **Theorem 1.4 (conditional sharp `1 - Θ_r(log q / q^(r - 1))` hypergraph Hajnal--Szemerédi order).** -/
theorem sharp_hypergraph_hajnal_szemeredi_order_from_lang_div {r q₀ : ℕ} (hr : 3 ≤ r) (hq0 : r < q₀)
    {cM2 cLS C0 : ℝ} (hcM2 : 0 < cM2) (hcLS : 0 < cLS) (hC0 : 0 < C0)
    (hLangDiv : ∀ q, r < q →
      factorThreshold r q = max (spaThresholdDiv r q) (max (divThreshold r q) (covThresholdDiv r q)))
    (hM2 : ∀ q, q₀ ≤ q →
      fracDecompThreshold r q ≤ 1 - cM2 * Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1)))
    (hLS : ∀ q, r < q →
      factorThreshold r q ≤ 1 - cLS / ((q : ℝ) ^ (r - 1)))
    (hLower : ∀ q, q₀ ≤ q →
      1 - C0 * Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1)) ≤ factorThreshold r q) :
    ∃ c_r C_r : ℝ, 0 < c_r ∧ c_r ≤ C_r ∧
      ∀ q : ℕ, r < q →
        1 - C_r * Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1)) ≤ factorThreshold r q ∧
        factorThreshold r q ≤ 1 - c_r * Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1)) := by sorry

/-- **Corollary 1.5(i) (sharp maximum-codegree threshold transfer for equitable proper hypergraph colorings).** -/
theorem equitable_coloring_threshold_transfer {r q : ℕ} {c : ℝ}
    (hr : 3 ≤ r) (hq : r < q) (hc : 0 < c)
    (hfac : factorThreshold r q ≤ 1 - c * Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1))) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, q ∣ n → ∀ (H : SimpleHypergraph (Fin n) r) (D : ℕ),
      H.HasMaxCodegree D →
      (D : ℝ) ≤ (c / 2) * Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1)) * (n : ℝ) →
      H.HasEquitableColoring q := by sorry

end PalomarHypHS
