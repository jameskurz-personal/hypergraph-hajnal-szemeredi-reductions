module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
import HypergraphHajnalSzemeredi

/-!
# From Fractional Clique Decompositions to Hypergraph Clique Factors: Palomar Solution

Author: James Kurz (`james.kurz@gmail.com`, ORCID: `0009-0005-1784-7675`), Independent Researcher.

Discharges all 14 flagship theorems of `PalomarChallenge` directly from `HypergraphHajnalSzemeredi`
with zero `sorry`, zero warnings, and strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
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

private def toLib (G : SimpleHypergraph V r) : HypergraphHajnalSzemeredi.SimpleHypergraph V r :=
  ⟨G.edges, G.uniform⟩

private def ofLib (G : HypergraphHajnalSzemeredi.SimpleHypergraph V r) : SimpleHypergraph V r :=
  ⟨G.edges, G.uniform⟩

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
      G.IsWeightedFracFactor q t (fun Q => w Q * ∑ v ∈ Q, β v) :=
  G.toLib.weightedFracFactor_of_fracDecomp_explicit hr hq hn _hγ0 hγ hmin hd hw ht

theorem fracFactor_of_fracDecomp (G : SimpleHypergraph V r) {q d : ℕ} {γ : ℝ}
    {w : Finset V → ℝ}
    (hr : 3 ≤ r) (hq : r < q) (hn : 10 * q ≤ Fintype.card V)
    (_hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / (10 * (q : ℝ)))
    (hmin : G.HasMinCodegree d)
    (hd : (1 - γ) * ((Fintype.card V - r + 1 : ℕ) : ℝ) ≤ (d : ℝ))
    (hw : G.IsFracDecomp q w) :
    ∃ ω : Finset V → ℝ, G.IsFracFactor q ω :=
  G.toLib.fracFactor_of_fracDecomp hr hq hn _hγ0 hγ hmin hd hw

theorem fracFactor_of_fracDecomp_norm_n (G : SimpleHypergraph V r) {q d : ℕ} {γ : ℝ}
    {w : Finset V → ℝ}
    (hr : 3 ≤ r) (hq : r < q) (hn : 10 * q ≤ Fintype.card V)
    (_hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / (10 * (q : ℝ)))
    (hmin : G.HasMinCodegree d)
    (hd : (1 - γ) * (Fintype.card V : ℝ) ≤ (d : ℝ))
    (hw : G.IsFracDecomp q w) :
    ∃ ω : Finset V → ℝ, G.IsFracFactor q ω :=
  G.toLib.fracFactor_of_fracDecomp_norm_n hr hq hn _hγ0 hγ hmin hd hw

theorem mergedHypergraph_codegree_real_ge (G : SimpleHypergraph V r) {d : ℕ} {γ : ℝ}
    (hr : 3 ≤ r) (hn : r ≤ Fintype.card V)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2)
    (hmin : G.HasMinCodegree d)
    (hd : (1 - γ) * (Fintype.card V : ℝ) ≤ (d : ℝ))
    {u v : V} (huv : u ≠ v)
    (T : Finset {x : V // x ≠ v})
    (hT : T ∈ (Finset.univ : Finset {x : V // x ≠ v}).powersetCard (r - 1)) :
    (1 - 2 * γ) * ((Fintype.card {x : V // x ≠ v} : ℕ) : ℝ) - 2 ≤
      ((mergedHypergraph G u v huv).codegree T : ℝ) :=
  G.toLib.mergedHypergraph_codegree_real_ge hr hn hγ0 hγ hmin hd huv T hT

theorem merged_clique_gives_extension (G : SimpleHypergraph V r) {q : ℕ} {u v : V} (huv : u ≠ v)
    (Q : Finset {x : V // x ≠ v})
    (hQ : Q ∈ (mergedHypergraph G u v huv).cliques q)
    (huQ : (⟨u, huv⟩ : {x : V // x ≠ v}) ∈ Q) :
    ∃ K : Finset V, K.card = q - 1 ∧ u ∉ K ∧ v ∉ K ∧
      insert u K ∈ G.cliques q ∧ insert v K ∈ G.cliques q :=
  G.toLib.merged_clique_gives_extension huv Q hQ huQ

theorem integralFactor_of_qExtendable (G : SimpleHypergraph V r) {q : ℕ}
    (_hq : 0 < q) (hdvd : q ∣ Fintype.card V) (hn2 : 2 ≤ Fintype.card V)
    (hExt : G.IsQExtendable q) :
    ∃ ω : Finset V → ℤ, G.IsIntegralFactor q ω :=
  G.toLib.integralFactor_of_qExtendable _hq hdvd hn2 hExt

theorem equitableColoring_of_cliqueFactor (H : SimpleHypergraph V r) {q : ℕ}
    (hF : H.complement.HasCliqueFactor q) : H.HasEquitableColoring q :=
  H.toLib.equitableColoring_of_cliqueFactor hF

end SimpleHypergraph

open SimpleHypergraph

def EventuallyAtThreshold (r : ℕ) (P : ∀ n : ℕ, SimpleHypergraph (Fin n) r → Prop)
    (δ : ℝ) : Prop :=
  0 ≤ δ ∧ δ ≤ 1 ∧
  ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (G : SimpleHypergraph (Fin n) r) (d : ℕ),
    G.HasMinCodegree d → δ * (n : ℝ) ≤ (d : ℝ) → P n G

def EventuallyAtDivThreshold (r q : ℕ) (P : ∀ n : ℕ, SimpleHypergraph (Fin n) r → Prop)
    (δ : ℝ) : Prop :=
  0 ≤ δ ∧ δ ≤ 1 ∧
  ∃ N₀ : ℕ, ∀ n ≥ N₀, q ∣ n → ∀ (G : SimpleHypergraph (Fin n) r) (d : ℕ),
    G.HasMinCodegree d → δ * (n : ℝ) ≤ (d : ℝ) → P n G

noncomputable def fracDecompThreshold (r q : ℕ) : ℝ :=
  sInf {δ : ℝ | EventuallyAtThreshold r (fun _ G => ∃ w, G.IsFracDecomp q w) δ}

noncomputable def spaThreshold (r q : ℕ) : ℝ :=
  sInf {δ : ℝ | EventuallyAtThreshold r (fun _ G => ∃ ω, G.IsFracFactor q ω) δ}

noncomputable def spaThresholdDiv (r q : ℕ) : ℝ :=
  sInf {δ : ℝ | EventuallyAtDivThreshold r q (fun _ G => ∃ ω, G.IsFracFactor q ω) δ}

noncomputable def covThreshold (r q : ℕ) : ℝ :=
  sInf {δ : ℝ | EventuallyAtThreshold r (fun _ G => G.IsCliqueCovered q) δ}

noncomputable def covThresholdDiv (r q : ℕ) : ℝ :=
  sInf {δ : ℝ | EventuallyAtDivThreshold r q (fun _ G => G.IsCliqueCovered q) δ}

noncomputable def divThreshold (r q : ℕ) : ℝ :=
  sInf {δ : ℝ | EventuallyAtDivThreshold r q (fun _ G => ∃ ω, G.IsIntegralFactor q ω) δ}

noncomputable def factorThreshold (r q : ℕ) : ℝ :=
  sInf {δ : ℝ | EventuallyAtDivThreshold r q (fun _ G => G.HasCliqueFactor q) δ}

private theorem eventuallyAtThreshold_iff_lib {r : ℕ}
    {P : ∀ n : ℕ, SimpleHypergraph (Fin n) r → Prop}
    {Q : ∀ n : ℕ, HypergraphHajnalSzemeredi.SimpleHypergraph (Fin n) r → Prop}
    (hPQ : ∀ n G, P n G ↔ Q n G.toLib) (δ : ℝ) :
    EventuallyAtThreshold r P δ ↔ HypergraphHajnalSzemeredi.EventuallyAtThreshold r Q δ := by
  constructor
  · rintro ⟨h0, h1, N₀, hN⟩
    exact ⟨h0, h1, N₀, fun n hn G d hmin hd => (hPQ n (SimpleHypergraph.ofLib G)).mp (hN n hn (SimpleHypergraph.ofLib G) d hmin hd)⟩
  · rintro ⟨h0, h1, N₀, hN⟩
    exact ⟨h0, h1, N₀, fun n hn G d hmin hd => (hPQ n G).mpr (hN n hn G.toLib d hmin hd)⟩

private theorem eventuallyAtDivThreshold_iff_lib {r q : ℕ}
    {P : ∀ n : ℕ, SimpleHypergraph (Fin n) r → Prop}
    {Q : ∀ n : ℕ, HypergraphHajnalSzemeredi.SimpleHypergraph (Fin n) r → Prop}
    (hPQ : ∀ n G, P n G ↔ Q n G.toLib) (δ : ℝ) :
    EventuallyAtDivThreshold r q P δ ↔ HypergraphHajnalSzemeredi.EventuallyAtDivThreshold r q Q δ := by
  constructor
  · rintro ⟨h0, h1, N₀, hN⟩
    exact ⟨h0, h1, N₀, fun n hn hdvd G d hmin hd => (hPQ n (SimpleHypergraph.ofLib G)).mp (hN n hn hdvd (SimpleHypergraph.ofLib G) d hmin hd)⟩
  · rintro ⟨h0, h1, N₀, hN⟩
    exact ⟨h0, h1, N₀, fun n hn hdvd G d hmin hd => (hPQ n G).mpr (hN n hn hdvd G.toLib d hmin hd)⟩

private theorem fracDecompThreshold_eq_lib (r q : ℕ) :
    fracDecompThreshold r q = HypergraphHajnalSzemeredi.fracDecompThreshold r q := by
  unfold fracDecompThreshold HypergraphHajnalSzemeredi.fracDecompThreshold
  congr 1; ext δ
  exact eventuallyAtThreshold_iff_lib (P := fun _ G => ∃ w, G.IsFracDecomp q w)
    (Q := fun _ G => ∃ w, G.IsFracDecomp q w) (fun _ _ => Iff.rfl) δ

private theorem spaThreshold_eq_lib (r q : ℕ) :
    spaThreshold r q = HypergraphHajnalSzemeredi.spaThreshold r q := by
  unfold spaThreshold HypergraphHajnalSzemeredi.spaThreshold
  congr 1; ext δ
  exact eventuallyAtThreshold_iff_lib (P := fun _ G => ∃ ω, G.IsFracFactor q ω)
    (Q := fun _ G => ∃ ω, G.IsFracFactor q ω) (fun _ _ => Iff.rfl) δ

private theorem spaThresholdDiv_eq_lib (r q : ℕ) :
    spaThresholdDiv r q = HypergraphHajnalSzemeredi.spaThresholdDiv r q := by
  unfold spaThresholdDiv HypergraphHajnalSzemeredi.spaThresholdDiv
  congr 1; ext δ
  exact eventuallyAtDivThreshold_iff_lib (P := fun _ G => ∃ ω, G.IsFracFactor q ω)
    (Q := fun _ G => ∃ ω, G.IsFracFactor q ω) (fun _ _ => Iff.rfl) δ

private theorem covThreshold_eq_lib (r q : ℕ) :
    covThreshold r q = HypergraphHajnalSzemeredi.covThreshold r q := by
  unfold covThreshold HypergraphHajnalSzemeredi.covThreshold
  congr 1; ext δ
  exact eventuallyAtThreshold_iff_lib (P := fun _ G => G.IsCliqueCovered q)
    (Q := fun _ G => G.IsCliqueCovered q) (fun _ _ => Iff.rfl) δ

private theorem covThresholdDiv_eq_lib (r q : ℕ) :
    covThresholdDiv r q = HypergraphHajnalSzemeredi.covThresholdDiv r q := by
  unfold covThresholdDiv HypergraphHajnalSzemeredi.covThresholdDiv
  congr 1; ext δ
  exact eventuallyAtDivThreshold_iff_lib (P := fun _ G => G.IsCliqueCovered q)
    (Q := fun _ G => G.IsCliqueCovered q) (fun _ _ => Iff.rfl) δ

private theorem divThreshold_eq_lib (r q : ℕ) :
    divThreshold r q = HypergraphHajnalSzemeredi.divThreshold r q := by
  unfold divThreshold HypergraphHajnalSzemeredi.divThreshold
  congr 1; ext δ
  exact eventuallyAtDivThreshold_iff_lib (P := fun _ G => ∃ ω, G.IsIntegralFactor q ω)
    (Q := fun _ G => ∃ ω, G.IsIntegralFactor q ω) (fun _ _ => Iff.rfl) δ

private theorem factorThreshold_eq_lib (r q : ℕ) :
    factorThreshold r q = HypergraphHajnalSzemeredi.factorThreshold r q := by
  unfold factorThreshold HypergraphHajnalSzemeredi.factorThreshold
  congr 1; ext δ
  exact eventuallyAtDivThreshold_iff_lib (P := fun _ G => G.HasCliqueFactor q)
    (Q := fun _ G => G.HasCliqueFactor q) (fun _ _ => Iff.rfl) δ

theorem covThreshold_div_eq_all {r q : ℕ} (hr : 2 ≤ r) (hq : r < q) :
    covThresholdDiv r q = covThreshold r q := by
  rw [covThresholdDiv_eq_lib, covThreshold_eq_lib]
  exact HypergraphHajnalSzemeredi.covThreshold_div_eq_all hr hq

theorem spaThreshold_div_eq_all {r q : ℕ} (hr : 2 ≤ r) (hq : r < q) :
    spaThresholdDiv r q = spaThreshold r q := by
  rw [spaThresholdDiv_eq_lib, spaThreshold_eq_lib]
  exact HypergraphHajnalSzemeredi.spaThreshold_div_eq_all hr hq

theorem spaThreshold_le_max_fracDecomp {r q : ℕ} (hr : 3 ≤ r) (hq : r < q) :
    spaThreshold r q ≤ max (fracDecompThreshold r q) (1 - 1 / (10 * (q : ℝ))) := by
  rw [spaThreshold_eq_lib, fracDecompThreshold_eq_lib]
  exact HypergraphHajnalSzemeredi.spaThreshold_le_max_fracDecomp hr hq

theorem divThreshold_le_half_one_add_cov {r q : ℕ} (hr : 3 ≤ r) (hq : r < q) :
    divThreshold r q ≤ (1 + covThreshold r q) / 2 := by
  rw [divThreshold_eq_lib, covThreshold_eq_lib]
  exact HypergraphHajnalSzemeredi.divThreshold_le_half_one_add_cov hr hq

theorem divThreshold_le_half_one_add_spa {r q : ℕ} (hr : 3 ≤ r) (hq : r < q) :
    divThreshold r q ≤ (1 + spaThreshold r q) / 2 := by
  rw [divThreshold_eq_lib, spaThreshold_eq_lib]
  exact HypergraphHajnalSzemeredi.divThreshold_le_half_one_add_spa hr hq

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
        factorThreshold r q ≤ 1 - c_r * Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1)) := by
  simp_rw [factorThreshold_eq_lib, spaThresholdDiv_eq_lib, divThreshold_eq_lib,
    covThresholdDiv_eq_lib, fracDecompThreshold_eq_lib] at hLangDiv hM2 hLS hLower ⊢
  exact HypergraphHajnalSzemeredi.sharp_hypergraph_hajnal_szemeredi_order_from_lang_div
    hr hq0 hcM2 hcLS hC0 hLangDiv hM2 hLS hLower

theorem equitable_coloring_threshold_transfer {r q : ℕ} {c : ℝ}
    (hr : 3 ≤ r) (hq : r < q) (hc : 0 < c)
    (hfac : factorThreshold r q ≤ 1 - c * Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1))) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, q ∣ n → ∀ (H : SimpleHypergraph (Fin n) r) (D : ℕ),
      H.HasMaxCodegree D →
      (D : ℝ) ≤ (c / 2) * Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1)) * (n : ℝ) →
      H.HasEquitableColoring q := by
  rw [factorThreshold_eq_lib] at hfac
  rcases HypergraphHajnalSzemeredi.equitable_coloring_threshold_transfer hr hq hc hfac with
    ⟨N₀, hN₀⟩
  exact ⟨N₀, fun n hn hdvd H D hmax hD => hN₀ n hn hdvd H.toLib D hmax hD⟩

end PalomarHypHS
