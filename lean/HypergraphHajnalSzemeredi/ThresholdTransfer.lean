module

public import HypergraphHajnalSzemeredi.NeumannReduction
public import HypergraphHajnalSzemeredi.DivisibilityTransfer
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Asymptotic Threshold Transfers and Sharp Logarithmic Order for Hypergraph Clique Factors

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Defines the asymptotic minimum `(r - 1)`-degree thresholds on `Fin n`:
- `fracDecompThreshold r q` (`δ_{r-1}^*(K_q^(r))`)
- `spaThreshold r q` (`δ_{q,r}^{Spa}`)
- `covThreshold r q` (`δ_{q,r}^{Cov}`)
- `divThreshold r q` (`δ_{q,r}^{Div}`)
- `factorThreshold r q` (`δ_{q,r}`)

and proves, with zero axioms beyond standard Lean logic:
1. `covThreshold_le_spaThreshold`: `δ_{q,r}^{Cov} ≤ δ_{q,r}^{Spa}`.
2. `spaThreshold_le_max_fracDecomp`: for all `q > r ≥ 3`,
   `δ_{q,r}^{Spa} ≤ max (δ_{r-1}^*(K_q^(r))) (1 - 1 / (10 q))`.
3. `divThreshold_le_half_one_add_cov`: for all `q > r ≥ 3`,
   `δ_{q,r}^{Div} ≤ (1 + δ_{q,r}^{Cov}) / 2 ≤ (1 + δ_{q,r}^{Spa}) / 2`.
4. `sharp_hypergraph_hajnal_szemeredi_order`: combining Lang's barrier decomposition
   (arXiv:2308.12281, Theorem 1.1), the logarithmic fractional decomposition upper bound
   (`hexagon:2612.11926`, Theorem 1.1), Lu-Szekely (2007) for finitely many small `q < q₀(r)`,
   and the codegree Turan lower bound (KMV 2014 / Lo-Zhao 2018) yields constants
   `0 < c_r ≤ C_r` such that for every integer `q > r`,
   `1 - C_r * log q / q^(r - 1) ≤ δ_{q,r} ≤ 1 - c_r * log q / q^(r - 1)`.
5. `equitable_coloring_threshold_transfer`: derives the sharp `Θ_r(log q / q^(r - 1))`
   codegree threshold for `(n / q)`-equitable hypergraph colorings.
-/

@[expose] public section

namespace HypergraphHajnalSzemeredi

open SimpleHypergraph

/-- Property that every sufficiently large `n`-vertex `r`-graph with `δ_{r-1}(G) ≥ δ n` satisfies
a hypergraph property `P`. -/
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

/-- Asymptotic minimum `(r - 1)`-degree threshold `δ_{q,r}^{Spa}` for fractional `K_q^(r)`-factors
(over all sufficiently large vertex counts `n`). -/
noncomputable def spaThreshold (r q : ℕ) : ℝ :=
  sInf {δ : ℝ | EventuallyAtThreshold r (fun _ G => ∃ ω, G.IsFracFactor q ω) δ}

/-- Same as `spaThreshold`, restricted to vertex counts `n` with `q ∣ n` (Lang's convention). -/
noncomputable def spaThresholdDiv (r q : ℕ) : ℝ :=
  sInf {δ : ℝ | EventuallyAtDivThreshold r q (fun _ G => ∃ ω, G.IsFracFactor q ω) δ}

/-- Asymptotic minimum `(r - 1)`-degree threshold `δ_{q,r}^{Cov}` for `K_q^(r)`-coverings
(over all sufficiently large vertex counts `n`). -/
noncomputable def covThreshold (r q : ℕ) : ℝ :=
  sInf {δ : ℝ | EventuallyAtThreshold r (fun _ G => G.IsCliqueCovered q) δ}

/-- Same as `covThreshold`, restricted to vertex counts `n` with `q ∣ n` (Lang's convention). -/
noncomputable def covThresholdDiv (r q : ℕ) : ℝ :=
  sInf {δ : ℝ | EventuallyAtDivThreshold r q (fun _ G => G.IsCliqueCovered q) δ}

/-- Asymptotic minimum `(r - 1)`-degree threshold `δ_{q,r}^{Div}` for integral `K_q^(r)`-factors. -/
noncomputable def divThreshold (r q : ℕ) : ℝ :=
  sInf {δ : ℝ | EventuallyAtDivThreshold r q (fun _ G => ∃ ω, G.IsIntegralFactor q ω) δ}

/-- Asymptotic minimum `(r - 1)`-degree threshold `δ_{q,r}` for `K_q^(r)`-factors. -/
noncomputable def factorThreshold (r q : ℕ) : ℝ :=
  sInf {δ : ℝ | EventuallyAtDivThreshold r q (fun _ G => G.HasCliqueFactor q) δ}

/-! ### Helper lemmas for `EventuallyAtThreshold` and `sInf` -/

/-- No simple `r`-graph on `n ≥ r ≥ 2` vertices can have `δ_{r-1}(G) ≥ n`. -/
lemma not_minCodegree_ge_n {n r d : ℕ} (hr : 2 ≤ r) (hn : r ≤ n)
    (G : SimpleHypergraph (Fin n) r) (hmin : G.HasMinCodegree d) :
    d ≤ n - r + 1 := by
  have hS_ne : ((Finset.univ : Finset (Fin n)).powersetCard (r - 1)).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos (by omega)
  rcases hS_ne with ⟨S, hS⟩
  have hd : d ≤ G.codegree S := hmin S hS
  have hScard : S.card = r - 1 := (Finset.mem_powersetCard.mp hS).2
  have hle : G.codegree S ≤ n - r + 1 := by
    let allExt := ((Finset.univ : Finset (Fin n)).powersetCard r).filter (fun e => S ⊆ e)
    have hsub : G.edges.filter (fun e => S ⊆ e) ⊆ allExt := by
      intro e he
      rw [Finset.mem_filter] at he
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ _, G.uniform e he.1⟩, he.2⟩
    have hall : allExt.card ≤ n - r + 1 := by
      let f : Fin n → Finset (Fin n) := fun x => insert x S
      have hmaps : allExt ⊆ (Finset.univ \ S).image f := by
        intro e he
        rw [Finset.mem_filter, Finset.mem_powersetCard] at he
        have hdiff : (e \ S).card = 1 := by
          rw [Finset.card_sdiff_of_subset he.2, he.1.2, hScard]; omega
        rcases Finset.card_eq_one.mp hdiff with ⟨x, hx⟩
        have hxe : x ∈ e := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
        have hxS : x ∉ S := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).2
        rw [Finset.mem_image]
        refine ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxS⟩, ?_⟩
        ext y; simp only [f, Finset.mem_insert]
        constructor
        · rintro (rfl | hyS)
          · exact hxe
          · exact he.2 hyS
        · intro hye
          by_cases hyS : y ∈ S
          · exact Or.inr hyS
          · left
            have hyin : y ∈ e \ S := Finset.mem_sdiff.mpr ⟨hye, hyS⟩
            rw [hx, Finset.mem_singleton] at hyin
            exact hyin
      calc allExt.card
          ≤ ((Finset.univ \ S).image f).card := Finset.card_le_card hmaps
        _ ≤ (Finset.univ \ S).card := Finset.card_image_le
        _ = n - r + 1 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
              hScard]
            omega
    exact le_trans (Finset.card_le_card hsub) hall
  omega

lemma eventuallyAtThreshold_one {r : ℕ} (hr : 2 ≤ r)
    (P : ∀ n : ℕ, SimpleHypergraph (Fin n) r → Prop) :
    EventuallyAtThreshold r P 1 := by
  refine ⟨by norm_num, le_rfl, r, fun n hn G d hmin hd => ?_⟩
  have hle := not_minCodegree_ge_n hr hn G hmin
  have hleR : (d : ℝ) ≤ (n - r + 1 : ℕ) := by exact_mod_cast hle
  have hlt : ((n - r + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (show n - r + 1 < n by omega)
  linarith

lemma eventuallyAtDivThreshold_one {r q : ℕ} (hr : 2 ≤ r)
    (P : ∀ n : ℕ, SimpleHypergraph (Fin n) r → Prop) :
    EventuallyAtDivThreshold r q P 1 := by
  refine ⟨by norm_num, le_rfl, r, fun n hn _ G d hmin hd => ?_⟩
  have hle := not_minCodegree_ge_n hr hn G hmin
  have hleR : (d : ℝ) ≤ (n - r + 1 : ℕ) := by exact_mod_cast hle
  have hlt : ((n - r + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (show n - r + 1 < n by omega)
  linarith

lemma eventuallyAtThreshold_mono {r : ℕ} {P : ∀ n : ℕ, SimpleHypergraph (Fin n) r → Prop}
    {δ₁ δ₂ : ℝ} (h1 : EventuallyAtThreshold r P δ₁) (h12 : δ₁ ≤ δ₂) (h2 : δ₂ ≤ 1) :
    EventuallyAtThreshold r P δ₂ := by
  rcases h1 with ⟨h0, _, N₀, hN⟩
  refine ⟨le_trans h0 h12, h2, N₀, fun n hn G d hmin hd => ?_⟩
  apply hN n hn G d hmin
  exact le_trans (mul_le_mul_of_nonneg_right h12 (Nat.cast_nonneg n)) hd

lemma eventuallyAtDivThreshold_mono {r q : ℕ} {P : ∀ n : ℕ, SimpleHypergraph (Fin n) r → Prop}
    {δ₁ δ₂ : ℝ} (h1 : EventuallyAtDivThreshold r q P δ₁) (h12 : δ₁ ≤ δ₂) (h2 : δ₂ ≤ 1) :
    EventuallyAtDivThreshold r q P δ₂ := by
  rcases h1 with ⟨h0, _, N₀, hN⟩
  refine ⟨le_trans h0 h12, h2, N₀, fun n hn hdvd G d hmin hd => ?_⟩
  apply hN n hn hdvd G d hmin
  exact le_trans (mul_le_mul_of_nonneg_right h12 (Nat.cast_nonneg n)) hd

lemma eventuallyAtThreshold_of_gt_sInf {r : ℕ} (hr : 2 ≤ r)
    {P : ∀ n : ℕ, SimpleHypergraph (Fin n) r → Prop} {δ : ℝ}
    (hgt : sInf {x : ℝ | EventuallyAtThreshold r P x} < δ) (hδ1 : δ ≤ 1) :
    EventuallyAtThreshold r P δ := by
  have hne : {x : ℝ | EventuallyAtThreshold r P x}.Nonempty := ⟨1, eventuallyAtThreshold_one hr P⟩
  rcases exists_lt_of_csInf_lt hne hgt with ⟨δ₁, hδ₁, hlt⟩
  exact eventuallyAtThreshold_mono hδ₁ hlt.le hδ1

lemma eventuallyAtDivThreshold_of_gt_sInf {r q : ℕ} (hr : 2 ≤ r)
    {P : ∀ n : ℕ, SimpleHypergraph (Fin n) r → Prop} {δ : ℝ}
    (hgt : sInf {x : ℝ | EventuallyAtDivThreshold r q P x} < δ) (hδ1 : δ ≤ 1) :
    EventuallyAtDivThreshold r q P δ := by
  have hne : {x : ℝ | EventuallyAtDivThreshold r q P x}.Nonempty :=
    ⟨1, eventuallyAtDivThreshold_one hr P⟩
  rcases exists_lt_of_csInf_lt hne hgt with ⟨δ₁, hδ₁, hlt⟩
  exact eventuallyAtDivThreshold_mono hδ₁ hlt.le hδ1

lemma threshold_nonneg {r : ℕ} {P : ∀ n : ℕ, SimpleHypergraph (Fin n) r → Prop} :
    0 ≤ sInf {x : ℝ | EventuallyAtThreshold r P x} := by
  apply Real.sInf_nonneg
  intro x hx
  exact hx.1

lemma threshold_le_one {r : ℕ} (hr : 2 ≤ r) {P : ∀ n : ℕ, SimpleHypergraph (Fin n) r → Prop} :
    sInf {x : ℝ | EventuallyAtThreshold r P x} ≤ 1 := by
  have hbdd : BddBelow {x : ℝ | EventuallyAtThreshold r P x} := ⟨0, fun _ hx => hx.1⟩
  exact csInf_le hbdd (eventuallyAtThreshold_one hr P)

lemma divThreshold_nonneg {r q : ℕ} {P : ∀ n : ℕ, SimpleHypergraph (Fin n) r → Prop} :
    0 ≤ sInf {x : ℝ | EventuallyAtDivThreshold r q P x} := by
  apply Real.sInf_nonneg
  intro x hx
  exact hx.1

lemma divThreshold_le_one {r q : ℕ} (hr : 2 ≤ r) {P : ∀ n : ℕ, SimpleHypergraph (Fin n) r → Prop} :
    sInf {x : ℝ | EventuallyAtDivThreshold r q P x} ≤ 1 := by
  have hbdd : BddBelow {x : ℝ | EventuallyAtDivThreshold r q P x} := ⟨0, fun _ hx => hx.1⟩
  exact csInf_le hbdd (eventuallyAtDivThreshold_one hr P)

/-! ### Threshold convention bridges (Lang's `+ μ`-slack and `q ∣ n` vs. all-`n` orders) -/

/-- Upper closure of `EventuallyAtThreshold` implies that Lang's `+ μ`-slack threshold infimum
equals the direct eventual-property infimum. -/
theorem sInf_slack_eq_sInf {r : ℕ} (hr : 2 ≤ r)
    (P : ∀ n : ℕ, SimpleHypergraph (Fin n) r → Prop) :
    sInf {δ : ℝ | 0 ≤ δ ∧ δ ≤ 1 ∧ ∀ μ > 0, δ + μ ≤ 1 → EventuallyAtThreshold r P (δ + μ)} =
    sInf {δ : ℝ | EventuallyAtThreshold r P δ} := by
  set S := {δ : ℝ | EventuallyAtThreshold r P δ}
  set Sslack := {δ : ℝ | 0 ≤ δ ∧ δ ≤ 1 ∧ ∀ μ > 0, δ + μ ≤ 1 → EventuallyAtThreshold r P (δ + μ)}
  have hsub : S ⊆ Sslack := fun δ hδ =>
    ⟨hδ.1, hδ.2.1, fun μ hμ hle => eventuallyAtThreshold_mono hδ (by linarith) hle⟩
  have hS_ne : S.Nonempty := ⟨1, eventuallyAtThreshold_one hr P⟩
  have hSslack_ne : Sslack.Nonempty := ⟨1, hsub (eventuallyAtThreshold_one hr P)⟩
  have hSslack_bdd : BddBelow Sslack := ⟨0, fun _ h => h.1⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h => h.1⟩
  apply le_antisymm
  · exact csInf_le_csInf hSslack_bdd hS_ne hsub
  · apply le_csInf hSslack_ne
    intro δ hδ
    by_contra hlt
    push Not at hlt
    have hS_le_1 : sInf S ≤ 1 := threshold_le_one hr
    set μ : ℝ := (sInf S - δ) / 2 with hμ_def
    have hμ_pos : 0 < μ := by rw [hμ_def]; linarith
    have hδμ_le_1 : δ + μ ≤ 1 := by rw [hμ_def]; linarith
    have hmem : δ + μ ∈ S := hδ.2.2 μ hμ_pos hδμ_le_1
    have hle : sInf S ≤ δ + μ := csInf_le hS_bdd hmem
    rw [hμ_def] at hle
    linarith

/-- Same `+ μ`-slack equivalence for `q ∣ n`-restricted thresholds. -/
theorem sInf_div_slack_eq_sInf {r q : ℕ} (hr : 2 ≤ r)
    (P : ∀ n : ℕ, SimpleHypergraph (Fin n) r → Prop) :
    sInf {δ : ℝ | 0 ≤ δ ∧ δ ≤ 1 ∧ ∀ μ > 0, δ + μ ≤ 1 → EventuallyAtDivThreshold r q P (δ + μ)} =
    sInf {δ : ℝ | EventuallyAtDivThreshold r q P δ} := by
  set S := {δ : ℝ | EventuallyAtDivThreshold r q P δ}
  set Sslack :=
    {δ : ℝ | 0 ≤ δ ∧ δ ≤ 1 ∧ ∀ μ > 0, δ + μ ≤ 1 → EventuallyAtDivThreshold r q P (δ + μ)}
  have hsub : S ⊆ Sslack := fun δ hδ =>
    ⟨hδ.1, hδ.2.1, fun μ hμ hle => eventuallyAtDivThreshold_mono hδ (by linarith) hle⟩
  have hS_ne : S.Nonempty := ⟨1, eventuallyAtDivThreshold_one hr P⟩
  have hSslack_ne : Sslack.Nonempty := ⟨1, hsub (eventuallyAtDivThreshold_one hr P)⟩
  have hSslack_bdd : BddBelow Sslack := ⟨0, fun _ h => h.1⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h => h.1⟩
  apply le_antisymm
  · exact csInf_le_csInf hSslack_bdd hS_ne hsub
  · apply le_csInf hSslack_ne
    intro δ hδ
    by_contra hlt
    push Not at hlt
    have hS_le_1 : sInf S ≤ 1 := divThreshold_le_one hr
    set μ : ℝ := (sInf S - δ) / 2 with hμ_def
    have hμ_pos : 0 < μ := by rw [hμ_def]; linarith
    have hδμ_le_1 : δ + μ ≤ 1 := by rw [hμ_def]; linarith
    have hmem : δ + μ ∈ S := hδ.2.2 μ hμ_pos hδμ_le_1
    have hle : sInf S ≤ δ + μ := csInf_le hS_bdd hmem
    rw [hμ_def] at hle
    linarith

/-- Induced `r`-graph on `Fin m` obtained by deleting a set `A ⊆ Fin n` via a fixed equivalence
`eA : {x : Fin n // x ∉ A} ≃ Fin m`. -/
private def inducedFinHypergraph {n m r : ℕ} (G : SimpleHypergraph (Fin n) r)
    (A : Finset (Fin n)) (eA : {x : Fin n // x ∉ A} ≃ Fin m) : SimpleHypergraph (Fin m) r where
  edges :=
    let emb : Fin m ↪ Fin n := eA.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
    ((Finset.univ : Finset (Fin m)).powersetCard r).filter (fun e => e.map emb ∈ G.edges)
  uniform _e he := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

private lemma inducedFinHypergraph_hasMinCodegree {n m r d : ℕ} (hr : 2 ≤ r)
    (G : SimpleHypergraph (Fin n) r) (A : Finset (Fin n))
    (eA : {x : Fin n // x ∉ A} ≃ Fin m) (hmin : G.HasMinCodegree d) :
    (inducedFinHypergraph G A eA).HasMinCodegree (d - A.card) := by
  let emb : Fin m ↪ Fin n := eA.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hemb_notMem : ∀ i : Fin m, emb i ∉ A := fun i => (eA.symm i).2
  intro S hS
  have hScard : S.card = r - 1 := (Finset.mem_powersetCard.mp hS).2
  let S' : Finset (Fin n) := S.map emb
  have hS'card : S'.card = r - 1 := by rw [Finset.card_map, hScard]
  have hS'disj : Disjoint S' A := by
    rw [Finset.disjoint_left]
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨i, _, rfl⟩
    exact hemb_notMem i
  let Eall := G.edges.filter (fun e => S' ⊆ e)
  have hEall : d ≤ Eall.card :=
    hmin S' (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS'card⟩)
  let Egood := Eall.filter (fun e => Disjoint e A)
  let Ebad := Eall.filter (fun e => ¬ Disjoint e A)
  have hsplit := Finset.card_filter_add_card_filter_not (s := Eall) (p := fun e => Disjoint e A)
  have hbad_sub : Ebad ⊆ A.image (fun x => insert x S') := by
    intro e he
    rw [Finset.mem_filter, Finset.mem_filter] at he
    have hdiff : (e \ S').card = 1 := by
      rw [Finset.card_sdiff_of_subset he.1.2, G.uniform e he.1.1, hS'card]; omega
    rcases Finset.card_eq_one.mp hdiff with ⟨x, hx⟩
    have hxe : x ∈ e := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
    have he_eq : insert x S' = e := by
      ext y; simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | hy)
        · exact hxe
        · exact he.1.2 hy
      · intro hye
        by_cases hyS : y ∈ S'
        · exact Or.inr hyS
        · left
          have hyin : y ∈ e \ S' := Finset.mem_sdiff.mpr ⟨hye, hyS⟩
          rw [hx, Finset.mem_singleton] at hyin
          exact hyin
    have hxA : x ∈ A := by
      rw [Finset.not_disjoint_iff] at he
      rcases he.2 with ⟨y, hye, hyA⟩
      rw [← he_eq, Finset.mem_insert] at hye
      rcases hye with rfl | hyS'
      · exact hyA
      · exact absurd hyA (Finset.disjoint_left.mp hS'disj hyS')
    exact Finset.mem_image.mpr ⟨x, hxA, he_eq⟩
  have hbad_card : Ebad.card ≤ A.card :=
    le_trans (Finset.card_le_card hbad_sub) Finset.card_image_le
  have hsplit' : Egood.card + Ebad.card = Eall.card := hsplit
  have hEgood_ge : d - A.card ≤ Egood.card := by omega
  let down : Finset (Fin n) → Finset (Fin m) := fun e =>
    Finset.univ.filter (fun i : Fin m => emb i ∈ e)
  have hmap_down : ∀ e ∈ Egood, (down e).map emb = e := by
    intro e he
    have hdisj : Disjoint e A := (Finset.mem_filter.mp he).2
    ext y
    simp only [Finset.mem_map, down, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hie, rfl⟩; exact hie
    · intro hye
      have hyA : y ∉ A := Finset.disjoint_left.mp hdisj hye
      refine ⟨eA ⟨y, hyA⟩, ?_, ?_⟩
      · have hval : emb (eA ⟨y, hyA⟩) = y := by
          simp [emb]
        rw [hval]; exact hye
      · simp [emb]
  have hinj : Set.InjOn down (Egood : Set (Finset (Fin n))) := by
    intro e₁ he₁ e₂ he₂ heq
    have h1 := hmap_down e₁ he₁
    have h2 := hmap_down e₂ he₂
    rw [← h1, ← h2, heq]
  have hmaps : Egood.image down ⊆ (inducedFinHypergraph G A eA).edges.filter (fun e => S ⊆ e) := by
    intro e' he'
    rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
    have he_f := Finset.mem_filter.mp he
    have he_g := Finset.mem_filter.mp he_f.1
    have hmd := hmap_down e he
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · simp only [inducedFinHypergraph, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      refine ⟨?_, ?_⟩
      · have := Finset.card_map emb (s := down e)
        rw [hmd, G.uniform e he_g.1] at this
        exact this.symm
      · change (down e).map emb ∈ G.edges
        rw [hmd]
        exact he_g.1
    · intro i hi
      simp only [down, Finset.mem_filter, Finset.mem_univ, true_and]
      exact he_g.2 (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
  have hEgood_le : Egood.card ≤ (inducedFinHypergraph G A eA).codegree S := by
    calc Egood.card = (Egood.image down).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((inducedFinHypergraph G A eA).edges.filter (fun e => S ⊆ e)).card :=
          Finset.card_le_card hmaps
  exact le_trans hEgood_ge hEgood_le

private lemma inducedFinHypergraph_map_clique {n m r q : ℕ}
    (G : SimpleHypergraph (Fin n) r) (A : Finset (Fin n))
    (eA : {x : Fin n // x ∉ A} ≃ Fin m) {Q' : Finset (Fin m)}
    (hQ' : Q' ∈ (inducedFinHypergraph G A eA).cliques q) :
    Q'.map (eA.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩) ∈ G.cliques q := by
  let emb : Fin m ↪ Fin n := eA.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  rw [mem_cliques] at hQ' ⊢
  refine ⟨by rw [Finset.card_map, hQ'.1], ?_⟩
  intro e he
  rw [Finset.mem_powersetCard] at he
  let e' : Finset (Fin m) := Q'.filter (fun i => emb i ∈ e)
  have hmap : e'.map emb = e := by
    ext y
    simp only [Finset.mem_map, e', Finset.mem_filter]
    constructor
    · rintro ⟨i, ⟨_, hie⟩, rfl⟩; exact hie
    · intro hye
      rcases Finset.mem_map.mp (he.1 hye) with ⟨i, hiQ, rfl⟩
      exact ⟨i, ⟨hiQ, hye⟩, rfl⟩
  have he'card : e'.card = r := by
    have := Finset.card_map emb (s := e')
    rw [hmap, he.2] at this
    exact this.symm
  have he'in : e' ∈ (inducedFinHypergraph G A eA).edges :=
    hQ'.2 e' (Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, he'card⟩)
  simp only [inducedFinHypergraph, Finset.mem_filter] at he'in
  exact hmap ▸ he'in.2

/-- **Divisibility-of-Order Bridge for Covering Threshold (`q ∣ n` iff all `n`).**
Restricting the covering threshold to orders divisible by `q` gives the exact same value as
quantifying over all sufficiently large `n`. -/
theorem covThreshold_div_eq_all {r q : ℕ} (hr : 2 ≤ r) (hq : r < q) :
    covThresholdDiv r q = covThreshold r q := by
  apply le_antisymm
  · unfold covThresholdDiv covThreshold
    apply csInf_le_csInf
    · exact ⟨0, fun _ h => h.1⟩
    · exact ⟨1, eventuallyAtThreshold_one hr _⟩
    · intro δ ⟨h0, h1, N₀, hN⟩
      exact ⟨h0, h1, N₀, fun n hn _ G d hmin hd => hN n hn G d hmin hd⟩
  · have hbdd : BddBelow {δ : ℝ | EventuallyAtThreshold r (fun _ G => G.IsCliqueCovered q) δ} :=
      ⟨0, fun _ h => h.1⟩
    by_contra hlt
    push Not at hlt
    have hcov_le_1 : covThreshold r q ≤ 1 := threshold_le_one hr
    set δ₀ : ℝ := (2 * covThresholdDiv r q + covThreshold r q) / 3 with hδ0_def
    set δ : ℝ := (covThresholdDiv r q + 2 * covThreshold r q) / 3 with hδ_def
    have hdiv_lt_δ0 : covThresholdDiv r q < δ₀ := by rw [hδ0_def]; linarith
    have hδ0_lt_δ : δ₀ < δ := by rw [hδ0_def, hδ_def]; linarith
    have hδ_lt_cov : δ < covThreshold r q := by rw [hδ_def]; linarith
    have hδ0_le_1 : δ₀ ≤ 1 := by linarith
    have hδ_le_1 : δ ≤ 1 := by linarith
    have hδ0_nonneg : 0 ≤ δ₀ := le_trans divThreshold_nonneg hdiv_lt_δ0.le
    rcases eventuallyAtDivThreshold_of_gt_sInf hr hdiv_lt_δ0 hδ0_le_1 with ⟨_, _, N₀, hN₀⟩
    obtain ⟨K, hK⟩ := exists_nat_gt ((q : ℝ) / (δ - δ₀))
    let N₁ : ℕ := max (max (N₀ + q) (q + r)) K
    have hmem : EventuallyAtThreshold r (fun _ G => G.IsCliqueCovered q) δ := by
      refine ⟨by linarith, hδ_le_1, N₁, fun n hn G d hmin hd => ?_⟩
      have hn_N0 : N₀ + q ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
      have hn_qr : q + r ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
      have hn_K : K ≤ n := le_trans (le_max_right _ _) hn
      set a : ℕ := n % q
      set m : ℕ := n - a
      have ha_lt_q : a < q := Nat.mod_lt n (by omega)
      have hm_dvd : q ∣ m := by
        have h1 : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
        exact ⟨n / q, by omega⟩
      have hm_ge_N0 : N₀ ≤ m := by omega
      have hδn_sub : δ₀ * (m : ℝ) ≤ ((d - a : ℕ) : ℝ) := by
        have hq_le : (q : ℝ) ≤ (δ - δ₀) * (n : ℝ) := by
          have h1 : (q : ℝ) / (δ - δ₀) < (n : ℝ) :=
            lt_of_lt_of_le hK (by exact_mod_cast hn_K)
          have h2 := (div_lt_iff₀ (by linarith)).mp h1
          linarith
        have ha_le_q : (a : ℝ) ≤ (q : ℝ) := by exact_mod_cast ha_lt_q.le
        have hm_cast : (m : ℝ) = (n : ℝ) - (a : ℝ) := by
          rw [Nat.cast_sub (by omega)]
        have ha_nonneg : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
        have hreal_ge : δ₀ * (m : ℝ) ≤ (d : ℝ) - (a : ℝ) := by
          rw [hm_cast]
          nlinarith
        have ha_le_d : a ≤ d := by
          have hnonneg : (0 : ℝ) ≤ δ₀ * (m : ℝ) := mul_nonneg hδ0_nonneg (Nat.cast_nonneg m)
          have : (a : ℝ) ≤ (d : ℝ) := by linarith
          exact_mod_cast this
        rw [Nat.cast_sub ha_le_d]
        exact hreal_ge
      intro u
      have hne_pow : (((Finset.univ : Finset (Fin n)).erase u).powersetCard a).Nonempty := by
        rw [← Finset.card_pos, Finset.card_powersetCard,
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
        exact Nat.choose_pos (by omega)
      rcases hne_pow with ⟨A, hA⟩
      rw [Finset.mem_powersetCard] at hA
      have huA : u ∉ A := fun hu => (Finset.mem_erase.mp (hA.1 hu)).1 rfl
      have hcard_sub : Fintype.card {x : Fin n // x ∉ A} = m := by
        rw [Fintype.card_subtype]
        have hfilt : (Finset.univ : Finset (Fin n)).filter (fun x => x ∉ A) = Finset.univ \ A := by
          ext x; simp
        rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
          Fintype.card_fin, hA.2]
      let eA : {x : Fin n // x ∉ A} ≃ Fin m :=
        Fintype.equivOfCardEq (by rw [hcard_sub, Fintype.card_fin])
      let GA := inducedFinHypergraph G A eA
      have hminA : GA.HasMinCodegree (d - a) := by
        simpa [hA.2] using inducedFinHypergraph_hasMinCodegree hr G A eA hmin
      have hcovA : GA.IsCliqueCovered q := hN₀ m hm_ge_N0 hm_dvd GA (d - a) hminA hδn_sub
      rcases hcovA (eA ⟨u, huA⟩) with ⟨Q', hQ', huQ'⟩
      let emb : Fin m ↪ Fin n := eA.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
      refine ⟨Q'.map emb, inducedFinHypergraph_map_clique G A eA hQ', ?_⟩
      exact Finset.mem_map.mpr ⟨eA ⟨u, huA⟩, huQ', by simp [emb]⟩
    have hle : covThreshold r q ≤ δ := csInf_le hbdd hmem
    linarith

/-- **Divisibility-of-Order Bridge for Space Threshold (`q ∣ n` iff all `n`).**
Averages fractional `K_q^(r)`-factors over all `C(n, n mod q)` induced `(n - (n mod q))`-vertex
subgraphs to prove `spaThresholdDiv r q = spaThreshold r q`. -/
theorem spaThreshold_div_eq_all {r q : ℕ} (hr : 2 ≤ r) (hq : r < q) :
    spaThresholdDiv r q = spaThreshold r q := by
  classical
  apply le_antisymm
  · unfold spaThresholdDiv spaThreshold
    apply csInf_le_csInf
    · exact ⟨0, fun _ h => h.1⟩
    · exact ⟨1, eventuallyAtThreshold_one hr _⟩
    · intro δ ⟨h0, h1, N₀, hN⟩
      exact ⟨h0, h1, N₀, fun n hn _ G d hmin hd => hN n hn G d hmin hd⟩
  · have hbdd : BddBelow {δ : ℝ | EventuallyAtThreshold r (fun _ G => ∃ ω, G.IsFracFactor q ω) δ} :=
      ⟨0, fun _ h => h.1⟩
    by_contra hlt
    push Not at hlt
    have hspa_le_1 : spaThreshold r q ≤ 1 := threshold_le_one hr
    set δ₀ : ℝ := (2 * spaThresholdDiv r q + spaThreshold r q) / 3 with hδ0_def
    set δ : ℝ := (spaThresholdDiv r q + 2 * spaThreshold r q) / 3 with hδ_def
    have hdiv_lt_δ0 : spaThresholdDiv r q < δ₀ := by rw [hδ0_def]; linarith
    have hδ0_lt_δ : δ₀ < δ := by rw [hδ0_def, hδ_def]; linarith
    have hδ_lt_spa : δ < spaThreshold r q := by rw [hδ_def]; linarith
    have hδ0_le_1 : δ₀ ≤ 1 := by linarith
    have hδ_le_1 : δ ≤ 1 := by linarith
    have hδ0_nonneg : 0 ≤ δ₀ := le_trans divThreshold_nonneg hdiv_lt_δ0.le
    rcases eventuallyAtDivThreshold_of_gt_sInf hr hdiv_lt_δ0 hδ0_le_1 with ⟨_, _, N₀, hN₀⟩
    obtain ⟨K, hK⟩ := exists_nat_gt ((q : ℝ) / (δ - δ₀))
    let N₁ : ℕ := max (max (N₀ + q) (q + r)) K
    have hmem : EventuallyAtThreshold r (fun _ G => ∃ ω, G.IsFracFactor q ω) δ := by
      refine ⟨by linarith, hδ_le_1, N₁, fun n hn G d hmin hd => ?_⟩
      have hn_N0 : N₀ + q ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
      have hn_qr : q + r ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
      have hn_K : K ≤ n := le_trans (le_max_right _ _) hn
      set a : ℕ := n % q
      set m : ℕ := n - a
      have ha_lt_q : a < q := Nat.mod_lt n (by omega)
      have hm_dvd : q ∣ m := by
        have h1 : n = q * (n / q) + n % q := (Nat.div_add_mod n q).symm
        exact ⟨n / q, by omega⟩
      have hm_ge_N0 : N₀ ≤ m := by omega
      have hδn_sub : δ₀ * (m : ℝ) ≤ ((d - a : ℕ) : ℝ) := by
        have hq_le : (q : ℝ) ≤ (δ - δ₀) * (n : ℝ) := by
          have h1 : (q : ℝ) / (δ - δ₀) < (n : ℝ) :=
            lt_of_lt_of_le hK (by exact_mod_cast hn_K)
          have h2 := (div_lt_iff₀ (by linarith)).mp h1
          linarith
        have ha_le_q : (a : ℝ) ≤ (q : ℝ) := by exact_mod_cast ha_lt_q.le
        have hm_cast : (m : ℝ) = (n : ℝ) - (a : ℝ) := by
          rw [Nat.cast_sub (by omega)]
        have ha_nonneg : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
        have hreal_ge : δ₀ * (m : ℝ) ≤ (d : ℝ) - (a : ℝ) := by
          rw [hm_cast]
          nlinarith
        have ha_le_d : a ≤ d := by
          have hnonneg : (0 : ℝ) ≤ δ₀ * (m : ℝ) := mul_nonneg hδ0_nonneg (Nat.cast_nonneg m)
          have : (a : ℝ) ≤ (d : ℝ) := by linarith
          exact_mod_cast this
        rw [Nat.cast_sub ha_le_d]
        exact hreal_ge
      -- For every `a`-subset `A ⊆ Fin n`, produce an extended fractional factor `ωExt A` on `G`
      -- covering every `u ∉ A` to weight `1` and every `u ∈ A` to weight `0`.
      let PowA := (Finset.univ : Finset (Fin n)).powersetCard a
      have hexist_ext : ∀ A ∈ PowA, ∃ ωA : Finset (Fin n) → ℝ,
          (∀ Q ∈ G.cliques q, 0 ≤ ωA Q) ∧
          (∀ u : Fin n, ∑ Q ∈ (G.cliques q).filter (fun Q => u ∈ Q), ωA Q =
            if u ∉ A then (1 : ℝ) else 0) := by
        intro A hA
        have hAcard : A.card = a := (Finset.mem_powersetCard.mp hA).2
        have hcard_sub : Fintype.card {x : Fin n // x ∉ A} = m := by
          rw [Fintype.card_subtype]
          have hfilt : (Finset.univ : Finset (Fin n)).filter (fun x => x ∉ A) = Finset.univ \ A := by
            ext x; simp
          rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ,
            Fintype.card_fin, hAcard]
        let eA : {x : Fin n // x ∉ A} ≃ Fin m :=
          Fintype.equivOfCardEq (by rw [hcard_sub, Fintype.card_fin])
        let emb : Fin m ↪ Fin n := eA.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
        let GA := inducedFinHypergraph G A eA
        have hminA : GA.HasMinCodegree (d - a) := by
          simpa [hAcard] using inducedFinHypergraph_hasMinCodegree hr G A eA hmin
        rcases hN₀ m hm_ge_N0 hm_dvd GA (d - a) hminA hδn_sub with ⟨ω', hω'⟩
        let ωA : Finset (Fin n) → ℝ := fun Q =>
          ∑ Q' ∈ GA.cliques q, if Q'.map emb = Q then ω' Q' else 0
        refine ⟨ωA, ?_, ?_⟩
        · intro Q _
          apply Finset.sum_nonneg
          intro Q' hQ'
          split_ifs
          · exact (hω'.1 Q' hQ').1
          · exact le_rfl
        · intro u
          calc ∑ Q ∈ (G.cliques q).filter (fun Q => u ∈ Q), ωA Q
              = ∑ Q' ∈ GA.cliques q, ∑ Q ∈ (G.cliques q).filter (fun Q => u ∈ Q),
                  if Q'.map emb = Q then ω' Q' else 0 := Finset.sum_comm
            _ = ∑ Q' ∈ GA.cliques q,
                  if Q'.map emb ∈ (G.cliques q).filter (fun Q => u ∈ Q) then ω' Q' else 0 := by
                  apply Finset.sum_congr rfl
                  intro Q' _
                  exact Finset.sum_ite_eq _ _ _
            _ = ∑ Q' ∈ GA.cliques q, if u ∈ Q'.map emb then ω' Q' else 0 := by
                  apply Finset.sum_congr rfl
                  intro Q' hQ'
                  have hcl : Q'.map emb ∈ G.cliques q := inducedFinHypergraph_map_clique G A eA hQ'
                  simp [hcl]
            _ = if u ∉ A then (1 : ℝ) else 0 := by
                  by_cases huA : u ∉ A
                  · simp only [huA]
                    have hiff : ∀ Q' ∈ GA.cliques q,
                        u ∈ Q'.map emb ↔ eA ⟨u, huA⟩ ∈ Q' := by
                      intro Q' _
                      simp only [Finset.mem_map]
                      constructor
                      · rintro ⟨i, hi, hiu⟩
                        have hsub : eA.symm i = ⟨u, huA⟩ := Subtype.ext hiu
                        have : i = eA ⟨u, huA⟩ := by
                          rw [← hsub, Equiv.apply_symm_apply]
                        exact this ▸ hi
                      · intro hi
                        exact ⟨eA ⟨u, huA⟩, hi, by simp [emb]⟩
                    calc ∑ Q' ∈ GA.cliques q, (if u ∈ Q'.map emb then ω' Q' else 0)
                        = ∑ Q' ∈ GA.cliques q, (if eA ⟨u, huA⟩ ∈ Q' then ω' Q' else 0) := by
                            apply Finset.sum_congr rfl
                            intro Q' hQ'
                            simp [hiff Q' hQ']
                      _ = ∑ Q' ∈ (GA.cliques q).filter (fun Q' => eA ⟨u, huA⟩ ∈ Q'), ω' Q' := by
                            rw [Finset.sum_filter]
                      _ = 1 := hω'.2 (eA ⟨u, huA⟩)
                  · simp only [huA, ↓reduceIte]
                    apply Finset.sum_eq_zero
                    intro Q' _
                    have hnot : u ∉ Q'.map emb := by
                      intro hmem
                      rcases Finset.mem_map.mp hmem with ⟨i, _, rfl⟩
                      exact huA (eA.symm i).2
                    simp [hnot]
      -- Choose `ωA` for each `A ∈ PowA` and average with factor `C(n - 1, a)⁻¹`.
      let pick : (A : Finset (Fin n)) → Finset (Fin n) → ℝ := fun A =>
        if hA : A ∈ PowA then Classical.choose (hexist_ext A hA) else fun _ => 0
      have hpick_nonneg : ∀ A ∈ PowA, ∀ Q ∈ G.cliques q, 0 ≤ pick A Q := by
        intro A hA Q hQ
        simp only [pick, hA, dite_true]
        exact (Classical.choose_spec (hexist_ext A hA)).1 Q hQ
      have hpick_sum : ∀ A ∈ PowA, ∀ u : Fin n,
          ∑ Q ∈ (G.cliques q).filter (fun Q => u ∈ Q), pick A Q =
            if u ∉ A then (1 : ℝ) else 0 := by
        intro A hA u
        simp only [pick, hA, dite_true]
        exact (Classical.choose_spec (hexist_ext A hA)).2 u
      have hchoose_pos : (0 : ℝ) < (Nat.choose (n - 1) a : ℝ) := by
        exact_mod_cast Nat.choose_pos (show a ≤ n - 1 by omega)
      let ω : Finset (Fin n) → ℝ := fun Q =>
        (Nat.choose (n - 1) a : ℝ)⁻¹ * ∑ A ∈ PowA, pick A Q
      have hω_nonneg : ∀ Q ∈ G.cliques q, 0 ≤ ω Q := by
        intro Q hQ
        apply mul_nonneg (inv_nonneg.mpr hchoose_pos.le)
        exact Finset.sum_nonneg fun A hA => hpick_nonneg A hA Q hQ
      have hω_sum : ∀ u : Fin n, ∑ Q ∈ (G.cliques q).filter (fun Q => u ∈ Q), ω Q = 1 := by
        intro u
        have hcount : (PowA.filter (fun A => u ∉ A)).card = Nat.choose (n - 1) a := by
          have heq : PowA.filter (fun A => u ∉ A) =
              ((Finset.univ : Finset (Fin n)).erase u).powersetCard a := by
            ext A
            simp only [PowA, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
              true_and]
            constructor
            · rintro ⟨hcard, huA⟩
              refine ⟨fun x hx => Finset.mem_erase.mpr ⟨fun h => huA (h ▸ hx), Finset.mem_univ _⟩,
                hcard⟩
            · rintro ⟨hsub, hcard⟩
              exact ⟨hcard, fun hu => (Finset.mem_erase.mp (hsub hu)).1 rfl⟩
          rw [heq, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ u),
            Finset.card_univ, Fintype.card_fin]
        calc ∑ Q ∈ (G.cliques q).filter (fun Q => u ∈ Q), ω Q
            = (Nat.choose (n - 1) a : ℝ)⁻¹ *
                ∑ Q ∈ (G.cliques q).filter (fun Q => u ∈ Q), ∑ A ∈ PowA, pick A Q := by
                  simp only [ω, ← Finset.mul_sum]
          _ = (Nat.choose (n - 1) a : ℝ)⁻¹ *
                ∑ A ∈ PowA, ∑ Q ∈ (G.cliques q).filter (fun Q => u ∈ Q), pick A Q := by
                  rw [Finset.sum_comm]
          _ = (Nat.choose (n - 1) a : ℝ)⁻¹ *
                ∑ A ∈ PowA, if u ∉ A then (1 : ℝ) else 0 := by
                  congr 1
                  apply Finset.sum_congr rfl
                  intro A hA
                  exact hpick_sum A hA u
          _ = (Nat.choose (n - 1) a : ℝ)⁻¹ * (Nat.choose (n - 1) a : ℝ) := by
                  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, hcount]
          _ = 1 := inv_mul_cancel₀ hchoose_pos.ne'
      refine ⟨ω, ?_, hω_sum⟩
      intro Q hQ
      refine ⟨hω_nonneg Q hQ, ?_⟩
      have hQcard : Q.card = q := (mem_cliques.mp hQ).1
      rcases Finset.card_pos.mp (show 0 < Q.card by omega) with ⟨u, hu⟩
      have hle : ω Q ≤ ∑ Q' ∈ (G.cliques q).filter (fun Q' => u ∈ Q'), ω Q' :=
        Finset.single_le_sum (fun Q' hQ' => hω_nonneg Q' (Finset.mem_filter.mp hQ').1)
          (Finset.mem_filter.mpr ⟨hQ, hu⟩)
      linarith [hω_sum u]
    have hle : spaThreshold r q ≤ δ := csInf_le hbdd hmem
    linarith

/-! ### Theorem 1: Covering threshold is bounded by the Space threshold -/

theorem covThreshold_le_spaThreshold {r q : ℕ} (hr : 2 ≤ r) :
    covThreshold r q ≤ spaThreshold r q := by
  unfold covThreshold spaThreshold
  apply csInf_le_csInf
  · exact ⟨0, fun _ hx => hx.1⟩
  · exact ⟨1, eventuallyAtThreshold_one hr _⟩
  · intro δ hδ
    rcases hδ with ⟨h0, h1, N₀, hN⟩
    refine ⟨h0, h1, N₀, fun n hn G d hmin hd => ?_⟩
    rcases hN n hn G d hmin hd with ⟨ω, hω⟩
    exact isCliqueCovered_of_isFracFactor hω

/-! ### Theorem 2: Space threshold is bounded by the Fractional Decomposition threshold -/

/-- **Threshold Transfer from Fractional Decompositions to Fractional Factors.**
For every `r ≥ 3` and `q > r`,
`δ_{q,r}^{Spa} ≤ max (δ_{r-1}^*(K_q^(r))) (1 - 1 / (10 q))`. -/
theorem spaThreshold_le_max_fracDecomp {r q : ℕ} (hr : 3 ≤ r) (hq : r < q) :
    spaThreshold r q ≤ max (fracDecompThreshold r q) (1 - 1 / (10 * (q : ℝ))) := by
  set M := max (fracDecompThreshold r q) (1 - 1 / (10 * (q : ℝ)))
  have hM1 : M ≤ 1 := by
    apply max_le
    · exact threshold_le_one (by omega)
    · have : (0 : ℝ) ≤ 1 / (10 * (q : ℝ)) := by positivity
      linarith
  have hbdd : BddBelow {δ : ℝ | EventuallyAtThreshold r (fun _ G => ∃ ω, G.IsFracFactor q ω) δ} :=
    ⟨0, fun _ hx => hx.1⟩
  by_contra hlt
  push Not at hlt
  have hspa_le_1 : spaThreshold r q ≤ 1 := threshold_le_one (by omega)
  -- Pick `δ` strictly between `M` and `spaThreshold r q` (hence `δ < 1`).
  set δ : ℝ := (M + spaThreshold r q) / 2 with hδ_def
  have hM_lt_δ : M < δ := by rw [hδ_def]; linarith
  have hδ_lt_spa : δ < spaThreshold r q := by rw [hδ_def]; linarith
  have hδ_le_1 : δ ≤ 1 := by linarith
  have hfd_lt_δ : fracDecompThreshold r q < δ := lt_of_le_of_lt (le_max_left _ _) hM_lt_δ
  have h1q_lt_δ : 1 - 1 / (10 * (q : ℝ)) < δ := lt_of_le_of_lt (le_max_right _ _) hM_lt_δ
  rcases eventuallyAtThreshold_of_gt_sInf (by omega) hfd_lt_δ hδ_le_1 with ⟨hδ0, _, N₀, hN⟩
  have hspa_mem : EventuallyAtThreshold r (fun _ G => ∃ ω, G.IsFracFactor q ω) δ := by
    refine ⟨hδ0, hδ_le_1, max N₀ (10 * q), fun n hn G d hmin hd => ?_⟩
    have hnN : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn10 : 10 * q ≤ n := le_trans (le_max_right _ _) hn
    rcases hN n hnN G d hmin hd with ⟨w, hw⟩
    have hγ0 : 0 ≤ 1 - δ := by linarith
    have hγ : 1 - δ ≤ 1 / (10 * (q : ℝ)) := by linarith
    have hd' : (1 - (1 - δ)) * (Fintype.card (Fin n) : ℝ) ≤ (d : ℝ) := by
      simpa [Fintype.card_fin] using hd
    exact G.fracFactor_of_fracDecomp_norm_n hr hq (by simpa using hn10) hγ0 hγ hmin hd' hw
  have hle : spaThreshold r q ≤ δ := csInf_le hbdd hspa_mem
  linarith

/-! ### Theorem 3: Divisibility threshold is bounded via the Merged-Vertex Gadget -/

/-- **Universal Divisibility-to-Covering Transfer.**
For every `r ≥ 3` and `q > r`,
`δ_{q,r}^{Div} ≤ (1 + δ_{q,r}^{Cov}) / 2`. -/
theorem divThreshold_le_half_one_add_cov {r q : ℕ} (hr : 3 ≤ r) (hq : r < q) :
    divThreshold r q ≤ (1 + covThreshold r q) / 2 := by
  set M := (1 + covThreshold r q) / 2 with hM_def
  have hcov_nonneg : 0 ≤ covThreshold r q := threshold_nonneg
  have hcov_le_1 : covThreshold r q ≤ 1 := threshold_le_one (by omega)
  have hM_ge_half : (1 / 2 : ℝ) ≤ M := by rw [hM_def]; linarith
  have hM_le_1 : M ≤ 1 := by rw [hM_def]; linarith
  have hbdd : BddBelow {δ : ℝ | EventuallyAtDivThreshold r q
      (fun _ G => ∃ ω, G.IsIntegralFactor q ω) δ} := ⟨0, fun _ hx => hx.1⟩
  by_contra hlt
  push Not at hlt
  have hdiv_le_1 : divThreshold r q ≤ 1 := divThreshold_le_one (by omega)
  set δ : ℝ := (M + divThreshold r q) / 2 with hδ_def
  have hM_lt_δ : M < δ := by rw [hδ_def]; linarith
  have hδ_lt_div : δ < divThreshold r q := by rw [hδ_def]; linarith
  have hδ_le_1 : δ ≤ 1 := by linarith
  have hδ_gt_half : (1 / 2 : ℝ) < δ := by linarith
  set γ : ℝ := 1 - δ with hγ_def
  have hγ0 : 0 ≤ γ := by rw [hγ_def]; linarith
  have hγ_half : γ ≤ 1 / 2 := by rw [hγ_def]; linarith
  have hcov_lt : covThreshold r q < 1 - 2 * γ := by
    rw [hγ_def]; rw [hM_def] at hM_lt_δ; linarith
  set δ' : ℝ := (covThreshold r q + (1 - 2 * γ)) / 2 with hδ'_def
  have hcov_lt_δ' : covThreshold r q < δ' := by rw [hδ'_def]; linarith
  have hδ'_lt : δ' < 1 - 2 * γ := by rw [hδ'_def]; linarith
  have hδ'_le_1 : δ' ≤ 1 := by linarith
  set η : ℝ := (1 - 2 * γ) - δ' with hη_def
  have hη_pos : 0 < η := by rw [hη_def]; linarith
  rcases eventuallyAtThreshold_of_gt_sInf (by omega) hcov_lt_δ' hδ'_le_1 with ⟨_, _, N₀, hN⟩
  -- Choose `N₁` large enough so `n - 1 ≥ N₀`, `n ≥ r + 2`, and `2 / (n - 1) ≤ η`.
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / η)
  let N₁ : ℕ := max (max (N₀ + 1) (r + 2)) (K + 1)
  have hdiv_mem : EventuallyAtDivThreshold r q (fun _ G => ∃ ω, G.IsIntegralFactor q ω) δ := by
    refine ⟨by linarith, hδ_le_1, N₁, fun n hn hdvd G d hmin hd => ?_⟩
    have hn_N0 : N₀ + 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn_r2 : r + 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_K1 : K + 1 ≤ n := le_trans (le_max_right _ _) hn
    -- Prove `G` is `q`-extendable using `mergedHypergraph G u v huv` and `hN`.
    have hExt : G.IsQExtendable q := by
      intro u v huv
      let Gstar := G.mergedHypergraph u v huv
      have hcard_star : Fintype.card {x : Fin n // x ≠ v} = n - 1 := by
        simp [Fintype.card_fin]
      let eStar : {x : Fin n // x ≠ v} ≃ Fin (n - 1) :=
        Fintype.equivOfCardEq (by rw [hcard_star, Fintype.card_fin])
      -- Transport `Gstar` to `Fin (n - 1)` via `eStar`.
      let Gfin : SimpleHypergraph (Fin (n - 1)) r :=
        { edges := Gstar.edges.image (fun e => e.map eStar.toEmbedding)
          uniform := by
            intro e he
            rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
            rw [Finset.card_map]
            exact Gstar.uniform e₀ he₀ }
      -- Compute the exact natural lower bound `dStar = ⌈δ' * (n - 1)⌉`? Even simpler:
      -- let `dStar := Nat.ceil (δ' * ((n - 1 : ℕ) : ℝ))`.
      set dStar : ℕ := Nat.ceil (δ' * ((n - 1 : ℕ) : ℝ))
      have hdStar_ge : δ' * ((n - 1 : ℕ) : ℝ) ≤ (dStar : ℝ) := Nat.le_ceil _
      have hmin_fin : Gfin.HasMinCodegree dStar := by
        intro Sfin hSfin
        -- Pull `Sfin` back to `T` in `{x // x ≠ v}` via `eStar.symm`.
        let T : Finset {x : Fin n // x ≠ v} := Sfin.map eStar.symm.toEmbedding
        have hT : T ∈ (Finset.univ : Finset {x : Fin n // x ≠ v}).powersetCard (r - 1) := by
          rw [Finset.mem_powersetCard]
          exact ⟨Finset.subset_univ _, by rw [Finset.card_map, (Finset.mem_powersetCard.mp hSfin).2]⟩
        have hdeg_eq : Gfin.codegree Sfin = Gstar.codegree T := by
          unfold codegree Gfin
          let mapEdge : Finset {x : Fin n // x ≠ v} → Finset (Fin (n - 1)) :=
            fun e => e.map eStar.toEmbedding
          have hinj : Set.InjOn mapEdge (Gstar.edges.filter (fun e => T ⊆ e) : Set _) := by
            intro e₁ _ e₂ _ heq
            ext x
            have h1 : eStar x ∈ mapEdge e₁ ↔ x ∈ e₁ := by simp [mapEdge]
            have h2 : eStar x ∈ mapEdge e₂ ↔ x ∈ e₂ := by simp [mapEdge]
            rw [← h1, ← h2, heq]
          have himg : (Gstar.edges.filter (fun e => T ⊆ e)).image mapEdge =
              (Gstar.edges.image mapEdge).filter (fun e => Sfin ⊆ e) := by
            ext e
            simp only [Finset.mem_image, Finset.mem_filter]
            constructor
            · rintro ⟨e₀, ⟨he₀, hTe₀⟩, rfl⟩
              refine ⟨⟨e₀, he₀, rfl⟩, ?_⟩
              intro y hy
              have hyT : eStar.symm y ∈ T := Finset.mem_map.mpr ⟨y, hy, rfl⟩
              have hmem : eStar (eStar.symm y) ∈ mapEdge e₀ :=
                Finset.mem_map.mpr ⟨eStar.symm y, hTe₀ hyT, rfl⟩
              simpa using hmem
            · rintro ⟨⟨e₀, he₀, rfl⟩, hSsub⟩
              refine ⟨e₀, ⟨he₀, ?_⟩, rfl⟩
              intro x hx
              rcases Finset.mem_map.mp hx with ⟨y, hyS, rfl⟩
              have hyM : y ∈ mapEdge e₀ := hSsub hyS
              rcases Finset.mem_map.mp hyM with ⟨z, hze₀, hzy⟩
              have : z = eStar.symm y := by rw [← hzy]; exact (Equiv.symm_apply_apply eStar z).symm
              exact this ▸ hze₀
          rw [← himg, Finset.card_image_of_injOn hinj]
        rw [hdeg_eq]
        -- Use `mergedHypergraph_codegree_real_ge` and `2 ≤ η * (n - 1)`.
        have hreal := G.mergedHypergraph_codegree_real_ge hr (by simpa using (show r ≤ n by omega))
          hγ0 hγ_half hmin (by simpa [Fintype.card_fin, γ] using hd) huv T hT
        rw [hcard_star] at hreal
        have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
        have h2_le : (2 : ℝ) ≤ η * ((n - 1 : ℕ) : ℝ) := by
          have hK_le : (K : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show K ≤ n - 1 by omega)
          have h2div : 2 / η < ((n - 1 : ℕ) : ℝ) := lt_of_lt_of_le hK hK_le
          have := (div_lt_iff₀ hη_pos).mp h2div
          linarith
        have hceil_le : (dStar : ℝ) ≤ (Gstar.codegree T : ℝ) := by
          exact_mod_cast (Nat.ceil_le.mpr (by linarith : δ' * ((n - 1 : ℕ) : ℝ) ≤ (Gstar.codegree T : ℝ)))
        exact_mod_cast hceil_le
      have hcov_fin : Gfin.IsCliqueCovered q := hN (n - 1) (by omega) Gfin dStar hmin_fin hdStar_ge
      rcases hcov_fin (eStar ⟨u, huv⟩) with ⟨Qfin, hQfin, huQfin⟩
      -- Pull `Qfin` back to a `q`-clique `Qstar` of `Gstar` containing `⟨u, huv⟩`.
      let Qstar : Finset {x : Fin n // x ≠ v} := Qfin.map eStar.symm.toEmbedding
      have huQstar : (⟨u, huv⟩ : {x : Fin n // x ≠ v}) ∈ Qstar := by
        rw [Finset.mem_map]
        exact ⟨eStar ⟨u, huv⟩, huQfin, Equiv.symm_apply_apply _ _⟩
      have hQstar : Qstar ∈ Gstar.cliques q := by
        rw [mem_cliques] at hQfin ⊢
        refine ⟨by rw [Finset.card_map, hQfin.1], ?_⟩
        intro e₀ he₀
        rw [Finset.mem_powersetCard] at he₀
        let eFin : Finset (Fin (n - 1)) := e₀.map eStar.toEmbedding
        have heFin_sub : eFin ⊆ Qfin := by
          intro y hy
          rcases Finset.mem_map.mp hy with ⟨x, hxe₀, rfl⟩
          rcases Finset.mem_map.mp (he₀.1 hxe₀) with ⟨z, hzQ, hzx⟩
          have : eStar x = z := by rw [← hzx]; exact Equiv.apply_symm_apply eStar z
          exact this ▸ hzQ
        have heFin_in : eFin ∈ Gfin.edges :=
          hQfin.2 eFin (Finset.mem_powersetCard.mpr ⟨heFin_sub, by rw [Finset.card_map, he₀.2]⟩)
        rcases Finset.mem_image.mp heFin_in with ⟨e₁, he₁, heq⟩
        have he1_eq : e₁ = e₀ := by
          ext x
          have h1 : eStar x ∈ e₁.map eStar.toEmbedding ↔ x ∈ e₁ := by simp
          have h2 : eStar x ∈ eFin ↔ x ∈ e₀ := by simp [eFin]
          rw [← h1, heq, h2]
        exact he1_eq ▸ he₁
      exact G.merged_clique_gives_extension huv Qstar hQstar huQstar
    exact G.integralFactor_of_qExtendable (by omega) (by simpa using hdvd)
      (by simpa using (show 2 ≤ n by omega)) hExt
  have hle : divThreshold r q ≤ δ := csInf_le hbdd hdiv_mem
  linarith

/-- Corollary: `δ_{q,r}^{Div} ≤ (1 + δ_{q,r}^{Spa}) / 2`. -/
theorem divThreshold_le_half_one_add_spa {r q : ℕ} (hr : 3 ≤ r) (hq : r < q) :
    divThreshold r q ≤ (1 + spaThreshold r q) / 2 := by
  have h1 := covThreshold_le_spaThreshold (r := r) (q := q) (by omega)
  have h2 := divThreshold_le_half_one_add_cov hr hq
  linarith

/-! ### Theorem 4: Sharp `Θ_r(log q / q^(r - 1))` Hypergraph Hajnal-Szemeredi Order -/

/-- **Main Asymptotic Order Theorem (Hypergraph Hajnal-Szemeredi, all `q > r ≥ 3`).**
Combines:
- `hLang`: Lang's barrier decomposition `δ_{q,r} = max {δ_{q,r}^{Spa}, δ_{q,r}^{Div}, δ_{q,r}^{Cov}}`
  (Theorem 1.1 of arXiv:2308.12281);
- `hM2`: logarithmic fractional decomposition upper bound `δ_{r-1}^*(K_q^(r)) ≤ 1 - c_M2 log q / q^(r-1)`
  for all `q ≥ q₀` (`hexagon:2612.11926`, Theorem 1.1);
- `hLS`: polynomial upper bound `δ_{q,r} ≤ 1 - c_LS / q^(r-1)` for all `q > r` (Lu-Szekely 2007);
- `hLower`: logarithmic lower bound `δ_{q,r} ≥ 1 - C_0 log q / q^(r-1)` for all `q ≥ q₀`
  (Kostochka-Mubayi-Verstraete 2014 / Lo-Zhao 2018).

Deduces constants `0 < c_r ≤ C_r` such that for **every** integer `q > r`,
`1 - C_r * log q / q^(r - 1) ≤ δ_{q,r} ≤ 1 - c_r * log q / q^(r - 1)`. -/
theorem sharp_hypergraph_hajnal_szemeredi_order {r q₀ : ℕ} (hr : 3 ≤ r) (hq0 : r < q₀)
    {cM2 cLS C0 : ℝ} (hcM2 : 0 < cM2) (hcLS : 0 < cLS) (_hC0 : 0 < C0)
    (hLang : ∀ q, r < q →
      factorThreshold r q = max (spaThreshold r q) (max (divThreshold r q) (covThreshold r q)))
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
  have hlogq0_pos : 0 < Real.log (q₀ : ℝ) := by
    apply Real.log_pos
    have : (1 : ℝ) < (q₀ : ℝ) := by exact_mod_cast (show 1 < q₀ by omega)
    exact this
  set c_r : ℝ := min (min (cM2 / 2) (1 / 20)) (cLS / Real.log (q₀ : ℝ))
  set C_r : ℝ := max (max C0 c_r) (((q₀ : ℝ) ^ (r - 1)) / Real.log 4)
  have hlog4_pos : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have hc_pos : 0 < c_r := by
    apply lt_min
    · exact lt_min (by positivity) (by norm_num)
    · exact div_pos hcLS hlogq0_pos
  have hc_le_C : c_r ≤ C_r := le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨c_r, C_r, hc_pos, hc_le_C, ?_⟩
  intro q hq
  have hq4 : 4 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq_pow_pos : (0 : ℝ) < (q : ℝ) ^ (r - 1) := pow_pos hq_pos _
  have hlogq_ge_log4 : Real.log 4 ≤ Real.log (q : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hq4)
  have hlogq_pos : 0 < Real.log (q : ℝ) := lt_of_lt_of_le hlog4_pos hlogq_ge_log4
  constructor
  · -- Lower bound `1 - C_r * log q / q^(r - 1) ≤ factorThreshold r q`.
    by_cases hqq0 : q₀ ≤ q
    · have hC0_le : C0 ≤ C_r := le_trans (le_max_left _ _) (le_max_left _ _)
      have hratio_nonneg : 0 ≤ Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1)) :=
        div_nonneg hlogq_pos.le hq_pow_pos.le
      have h1 := hLower q hqq0
      have h2 : C0 * Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1)) ≤
          C_r * Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1)) := by
        rw [mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hC0_le hratio_nonneg
      linarith
    · -- For `r < q < q₀`, `C_r * log q / q^(r - 1) ≥ 1`, so `1 - ... ≤ 0 ≤ factorThreshold r q`.
      have hq_lt_q0 : (q : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast (show q ≤ q₀ by omega)
      have hpow_le : (q : ℝ) ^ (r - 1) ≤ (q₀ : ℝ) ^ (r - 1) :=
        pow_le_pow_left₀ hq_pos.le hq_lt_q0 _
      have hC_ge : ((q₀ : ℝ) ^ (r - 1)) / Real.log 4 ≤ C_r := le_max_right _ _
      have hge1 : 1 ≤ C_r * Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1)) := by
        rw [one_le_div hq_pow_pos]
        calc (q : ℝ) ^ (r - 1)
            ≤ (q₀ : ℝ) ^ (r - 1) := hpow_le
          _ = (((q₀ : ℝ) ^ (r - 1)) / Real.log 4) * Real.log 4 := by
              field_simp [hlog4_pos.ne']
          _ ≤ C_r * Real.log (q : ℝ) :=
              mul_le_mul hC_ge hlogq_ge_log4 hlog4_pos.le (by linarith)
      have hnonneg : 0 ≤ factorThreshold r q := divThreshold_nonneg
      linarith
  · -- Upper bound `factorThreshold r q ≤ 1 - c_r * log q / q^(r - 1)`.
    by_cases hqq0 : q₀ ≤ q
    · -- Large `q ≥ q₀`: combine Lang + Neumann-series reduction + merged-vertex divisibility + M2.
      have hspa_le : spaThreshold r q ≤ max (fracDecompThreshold r q) (1 - 1 / (10 * (q : ℝ))) :=
        spaThreshold_le_max_fracDecomp hr hq
      have hdiv_le : divThreshold r q ≤ (1 + spaThreshold r q) / 2 :=
        divThreshold_le_half_one_add_spa hr hq
      have hcov_le : covThreshold r q ≤ spaThreshold r q :=
        covThreshold_le_spaThreshold (by omega)
      have hspa_le_1 : spaThreshold r q ≤ 1 := threshold_le_one (by omega)
      have hfac_le : factorThreshold r q ≤ (1 + spaThreshold r q) / 2 := by
        rw [hLang q hq]
        exact max_le (by linarith) (max_le hdiv_le (by linarith))
      -- Show `log q / q^(r - 1) ≤ 1 / q` using `log q ≤ q` and `q^(r - 2) ≥ q`.
      have hlog_le_q : Real.log (q : ℝ) ≤ (q : ℝ) :=
        le_trans (Real.log_le_sub_one_of_pos hq_pos) (by linarith)
      have hq_pow_ge : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ (r - 1) := by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
        exact pow_le_pow_right₀ hq1 (by omega)
      have hlog_div_le : Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1)) ≤ 1 / (q : ℝ) := by
        rw [div_le_div_iff₀ hq_pow_pos hq_pos]
        calc Real.log (q : ℝ) * (q : ℝ)
            ≤ (q : ℝ) * (q : ℝ) := mul_le_mul_of_nonneg_right hlog_le_q hq_pos.le
          _ = (q : ℝ) ^ 2 := by ring
          _ ≤ (q : ℝ) ^ (r - 1) := hq_pow_ge
          _ = 1 * (q : ℝ) ^ (r - 1) := by ring
      have hc_M2 : 2 * c_r ≤ cM2 := by
        have h1 : c_r ≤ cM2 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        linarith
      have hc_10 : 2 * c_r ≤ 1 / 10 := by
        have h1 : c_r ≤ 1 / 20 := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith
      have hspa_bound : spaThreshold r q ≤ 1 - (2 * c_r) * Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1)) := by
        apply le_trans hspa_le
        apply max_le
        · have h1 := hM2 q hqq0
          have hratio_nonneg : 0 ≤ Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1)) :=
            div_nonneg hlogq_pos.le hq_pow_pos.le
          have h2 : (2 * c_r) * Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1)) ≤
              cM2 * Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1)) := by
            rw [mul_div_assoc, mul_div_assoc]
            exact mul_le_mul_of_nonneg_right hc_M2 hratio_nonneg
          linarith
        · have h3 : (2 * c_r) * Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1)) ≤ 1 / (10 * (q : ℝ)) := by
            calc (2 * c_r) * Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1))
                = (2 * c_r) * (Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1))) := by ring
              _ ≤ (1 / 10 : ℝ) * (1 / (q : ℝ)) :=
                  mul_le_mul hc_10 hlog_div_le (div_nonneg hlogq_pos.le hq_pow_pos.le) (by norm_num)
              _ = 1 / (10 * (q : ℝ)) := by ring
          linarith
      have h2mul : (2 * c_r) * Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1)) =
          2 * (c_r * Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1))) := by ring
      linarith
    · -- Small `r < q < q₀`: use Lu-Szekely `hLS` and `log q ≤ log q₀`.
      have hlog_le : Real.log (q : ℝ) ≤ Real.log (q₀ : ℝ) :=
        Real.log_le_log hq_pos (by exact_mod_cast (show q ≤ q₀ by omega))
      have hc_LS : c_r ≤ cLS / Real.log (q₀ : ℝ) := min_le_right _ _
      have hmul : c_r * Real.log (q : ℝ) ≤ cLS := by
        calc c_r * Real.log (q : ℝ)
            ≤ (cLS / Real.log (q₀ : ℝ)) * Real.log (q₀ : ℝ) :=
              mul_le_mul hc_LS hlog_le hlogq_pos.le (div_nonneg hcLS.le hlogq0_pos.le)
          _ = cLS := div_mul_cancel₀ _ hlogq0_pos.ne'
      have hdiv : c_r * Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1)) ≤ cLS / ((q : ℝ) ^ (r - 1)) :=
        div_le_div_of_nonneg_right hmul hq_pow_pos.le
      linarith [hLS q hq]

/-- **Main Asymptotic Order Theorem directly from Lang's `q ∣ n`-restricted barrier identity.**
Uses the formally verified bridges `spaThreshold_div_eq_all` and `covThreshold_div_eq_all` to
consume Lang's Theorem 1.1 literally in its `q ∣ n`-restricted threshold convention. -/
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
  apply sharp_hypergraph_hajnal_szemeredi_order hr hq0 hcM2 hcLS hC0 _ hM2 hLS hLower
  intro q hq
  rw [hLangDiv q hq, spaThreshold_div_eq_all (by omega) hq, covThreshold_div_eq_all (by omega) hq]

/-! ### Theorem 5: Sharp Equitable Hypergraph Coloring Corollary -/

/-- **Equitable Hypergraph Coloring Transfer.**
If `δ_{q,r} ≤ 1 - c * log q / q^(r - 1)` (with `c > 0`, `q > r ≥ 3`), then for every sufficiently
large `n` with `q ∣ n`, every `n`-vertex `r`-graph `H` with maximum `(r - 1)`-degree
`Δ_{r-1}(H) ≤ (c / 2) * (log q / q^(r - 1)) * n` admits an `(n / q)`-equitable proper coloring. -/
theorem equitable_coloring_threshold_transfer {r q : ℕ} {c : ℝ}
    (hr : 3 ≤ r) (hq : r < q) (hc : 0 < c)
    (hfac : factorThreshold r q ≤ 1 - c * Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1))) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, q ∣ n → ∀ (H : SimpleHypergraph (Fin n) r) (D : ℕ),
      H.HasMaxCodegree D →
      (D : ℝ) ≤ (c / 2) * Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1)) * (n : ℝ) →
      H.HasEquitableColoring q := by
  have hq4 : 4 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hq_pow_pos : (0 : ℝ) < (q : ℝ) ^ (r - 1) := pow_pos hq_pos _
  have hlogq_pos : 0 < Real.log (q : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  set γ : ℝ := c * Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1))
  have hγ_pos : 0 < γ := div_pos (mul_pos hc hlogq_pos) hq_pow_pos
  set δ : ℝ := 1 - (3 / 4 : ℝ) * γ with hδ_def
  have hfac_lt_δ : factorThreshold r q < δ := by rw [hδ_def]; linarith
  have hδ_le_1 : δ ≤ 1 := by rw [hδ_def]; linarith
  rcases eventuallyAtDivThreshold_of_gt_sInf (by omega) hfac_lt_δ hδ_le_1 with ⟨_, _, N₁, hN₁⟩
  -- Pick `K` large enough that `(r - 1) ≤ (γ / 4) * n` for all `n ≥ K`.
  obtain ⟨K, hK⟩ := exists_nat_gt ((4 * (r - 1 : ℕ) : ℝ) / γ)
  refine ⟨max (max N₁ r) K, fun n hn hdvd H D hmax hD => ?_⟩
  have hn_N1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_r : r ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn_K : K ≤ n := le_trans (le_max_right _ _) hn
  have hmin_comp : H.complement.HasMinCodegree ((n - r + 1) - D) := by
    simpa [Fintype.card_fin] using H.complement_hasMinCodegree (by omega) (by simpa using hn_r) hmax
  have hD_le : (D : ℝ) ≤ (γ / 2) * (n : ℝ) := by
    have : (c / 2) * Real.log (q : ℝ) / ((q : ℝ) ^ (r - 1)) * (n : ℝ) = (γ / 2) * (n : ℝ) := by
      simp only [γ]; ring
    linarith
  have hr_small : ((r - 1 : ℕ) : ℝ) ≤ (γ / 4) * (n : ℝ) := by
    have h1 : (4 * (r - 1 : ℕ) : ℝ) / γ < (n : ℝ) :=
      lt_of_lt_of_le hK (by exact_mod_cast hn_K)
    have h2 := (div_lt_iff₀ hγ_pos).mp h1
    linarith
  have hδn_le : δ * (n : ℝ) ≤ (((n - r + 1) - D : ℕ) : ℝ) := by
    have hnr_cast : ((n - r + 1 : ℕ) : ℝ) = (n : ℝ) - ((r - 1 : ℕ) : ℝ) := by
      have h1 : (n - r + 1) + (r - 1) = n := by omega
      have h1R : ((n - r + 1 : ℕ) : ℝ) + ((r - 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h1
      linarith
    by_cases hDn : D ≤ n - r + 1
    · rw [Nat.cast_sub hDn, hnr_cast, hδ_def]
      linarith
    · have h_sub_ge : (n : ℝ) - ((r - 1 : ℕ) : ℝ) - (D : ℝ) ≥ δ * (n : ℝ) := by
        rw [hδ_def]; linarith
      by_cases hδ_neg : δ ≤ 0
      · have : δ * (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hδ_neg (Nat.cast_nonneg _)
        exact le_trans this (Nat.cast_nonneg _)
      · push Not at hδ_neg
        have hpos : (0 : ℝ) ≤ δ * (n : ℝ) := mul_nonneg hδ_neg.le (Nat.cast_nonneg _)
        have hD_lt : (D : ℝ) ≤ ((n - r + 1 : ℕ) : ℝ) := by linarith
        have hD_le_nat : D ≤ n - r + 1 := by exact_mod_cast hD_lt
        exact absurd hD_le_nat hDn
  have hF : H.complement.HasCliqueFactor q :=
    hN₁ n hn_N1 hdvd H.complement ((n - r + 1) - D) hmin_comp hδn_le
  exact H.equitableColoring_of_cliqueFactor hF

end HypergraphHajnalSzemeredi
