module

public import HypergraphHajnalSzemeredi.NeumannReduction
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod

/-!
# Merged-Vertex Divisibility Transfer, Lattice Transferrals, and Equitable Coloring Duality

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Proves three self-contained combinatorial transfer theorems:
1. **Merged-vertex common-link gadget (`mergedHypergraph`):** Given an `n`-vertex simple
   `r`-graph `G` (`r ≥ 3`) with minimum `(r - 1)`-degree at least `d` and distinct vertices
   `u ≠ v`, the `(n - 1)`-vertex simple `r`-graph `G_{u,v}^*` obtained by identifying `u` and
   `v` into a single vertex whose link is `L_G(u) ∩ L_G(v)` satisfies, for every `(r - 1)`-set `T`,
   either `d_{G^*}(T) ≥ d - 2` (when `u^* ∉ T`) or `d_{G^*}(T) ≥ 2 d - (n - r + 2)` (when
   `u^* ∈ T`). In particular, if `d ≥ (1 - γ) n` with `0 ≤ γ ≤ 1 / 2`, then
   `d_{G^*}(T) ≥ (1 - 2 γ)(n - 1) - 2` for every `(r - 1)`-set `T`. Any `q`-clique containing
   the merged vertex yields a `(q - 1)`-clique `K` extending with both `u` and `v`.
2. **Transferral-lattice integral factor (`integralFactor_of_qExtendable`):** If `G` is
   `q`-extendable and `q ∣ |V(G)|` (`|V(G)| ≥ 2`), then `G` admits an integral
   `K_q^(r)`-factor `ω : K_q^(r)(G) → ℤ` with `∑_{Q ∋ w} ω(Q) = 1` for every vertex `w`.
3. **Complement duality for equitable hypergraph colorings (`equitableColoring_of_cliqueFactor`):**
   A `K_q^(r)`-factor in the complement `Hᶜ` is equivalent to an `(n / q)`-equitable proper
   coloring of `H`, with `δ_{r-1}(Hᶜ) ≥ (n - r + 1) - Δ_{r-1}(H)`.
-/

@[expose] public section

namespace HypergraphHajnalSzemeredi

open Finset BigOperators

namespace SimpleHypergraph

variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}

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

/-! ### Part 1: Merged-vertex common-link gadget `G_{u,v}^*` -/

/-- Push a finset in `{x : V // x ≠ v}` into `V`. -/
def liftFinset {v : V} (s : Finset {x : V // x ≠ v}) : Finset V :=
  s.map ⟨Subtype.val, Subtype.val_injective⟩

omit [Fintype V] [DecidableEq V] in
lemma card_liftFinset {v : V} (s : Finset {x : V // x ≠ v}) :
    (liftFinset s).card = s.card := Finset.card_map _

omit [Fintype V] [DecidableEq V] in
lemma mem_liftFinset {v : V} {s : Finset {x : V // x ≠ v}} {x : V} :
    x ∈ liftFinset s ↔ ∃ hx : x ≠ v, ⟨x, hx⟩ ∈ s := by
  simp only [liftFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨y, hy⟩, hys, rfl⟩
    exact ⟨hy, hys⟩
  · rintro ⟨hx, hxs⟩
    exact ⟨⟨x, hx⟩, hxs, rfl⟩

omit [Fintype V] [DecidableEq V] in
lemma not_mem_liftFinset_self {v : V} (s : Finset {x : V // x ≠ v}) :
    v ∉ liftFinset s := by
  rw [mem_liftFinset]
  rintro ⟨hv, _⟩
  exact hv rfl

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

/-- Cardinality of the merged vertex set `{x : V // x ≠ v}` is `|V| - 1`. -/
lemma card_merged_vertices (v : V) :
    Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by
  simp

/-- Exact codegree lower bound for `G_{u,v}^*` when `u^* ∉ T`: `d ≤ d_{G^*}(T) + 2`. -/
lemma mergedHypergraph_codegree_ge_notMem (G : SimpleHypergraph V r) {d : ℕ}
    (hr : 3 ≤ r)
    (hmin : G.HasMinCodegree d) {u v : V} (huv : u ≠ v)
    (T : Finset {x : V // x ≠ v})
    (hT : T ∈ (Finset.univ : Finset {x : V // x ≠ v}).powersetCard (r - 1))
    (huT : (⟨u, huv⟩ : {x : V // x ≠ v}) ∉ T) :
    d ≤ (mergedHypergraph G u v huv).codegree T + 2 := by
  have hTcard : T.card = r - 1 := (Finset.mem_powersetCard.mp hT).2
  have hTL_card : (liftFinset T).card = r - 1 := by rw [card_liftFinset, hTcard]
  have hv_not_TL : v ∉ liftFinset T := not_mem_liftFinset_self T
  have hu_not_TL : u ∉ liftFinset T := by
    rw [mem_liftFinset]; rintro ⟨_, hmem⟩; exact huT hmem
  let Egood := (G.edges.filter (fun e => liftFinset T ⊆ e)).filter (fun e => u ∉ e ∧ v ∉ e)
  have hEgood_ge : d ≤ Egood.card + 2 := by
    let Eall := G.edges.filter (fun e => liftFinset T ⊆ e)
    have hEall : d ≤ Eall.card :=
      hmin (liftFinset T) (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hTL_card⟩)
    have hbad : (Eall.filter (fun e => ¬ (u ∉ e ∧ v ∉ e))) ⊆
        {insert u (liftFinset T), insert v (liftFinset T)} := by
      intro e he
      rw [Finset.mem_filter, Finset.mem_filter] at he
      have hdiff : (e \ liftFinset T).card = 1 := by
        rw [Finset.card_sdiff_of_subset he.1.2, G.uniform e he.1.1, hTL_card]; omega
      rcases Finset.card_eq_one.mp hdiff with ⟨x, hx⟩
      have hxe : x ∈ e := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
      have he_eq : insert x (liftFinset T) = e := by
        ext y; simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hy)
          · exact hxe
          · exact he.1.2 hy
        · intro hye
          by_cases hyT : y ∈ liftFinset T
          · exact Or.inr hyT
          · left
            have hyin : y ∈ e \ liftFinset T := Finset.mem_sdiff.mpr ⟨hye, hyT⟩
            rw [hx, Finset.mem_singleton] at hyin
            exact hyin
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_cases hue : u ∈ e
      · left
        have huin : u ∈ e \ liftFinset T := Finset.mem_sdiff.mpr ⟨hue, hu_not_TL⟩
        rw [hx, Finset.mem_singleton] at huin
        rw [← he_eq, huin]
      · right
        have hve : v ∈ e := by tauto
        have hvin : v ∈ e \ liftFinset T := Finset.mem_sdiff.mpr ⟨hve, hv_not_TL⟩
        rw [hx, Finset.mem_singleton] at hvin
        rw [← he_eq, ← hvin]
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Eall) (p := fun e => u ∉ e ∧ v ∉ e)
    have hEgood_eq : Egood = Eall.filter (fun e => u ∉ e ∧ v ∉ e) := rfl
    rw [← hEgood_eq] at hsplit
    have hbad_card : (Eall.filter (fun e => ¬ (u ∉ e ∧ v ∉ e))).card ≤ 2 := by
      calc (Eall.filter (fun e => ¬ (u ∉ e ∧ v ∉ e))).card
          ≤ ({insert u (liftFinset T), insert v (liftFinset T)} : Finset (Finset V)).card :=
            Finset.card_le_card hbad
        _ ≤ 2 := Finset.card_le_two
    omega
  have hEgood_le : Egood.card ≤ (mergedHypergraph G u v huv).codegree T := by
    let down : Finset V → Finset {y : V // y ≠ v} := fun e =>
      (Finset.univ : Finset {y : V // y ≠ v}).filter (fun y => y.1 ∈ e)
    have hlift_down : ∀ e ∈ Egood, liftFinset (down e) = e := by
      intro e he
      have hv_not_e : v ∉ e := (Finset.mem_filter.mp he).2.2
      ext y
      simp only [mem_liftFinset, down, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, hye⟩ => hye, fun hye => ⟨fun h => hv_not_e (h ▸ hye), hye⟩⟩
    have hinj : Set.InjOn down (Egood : Set (Finset V)) := by
      intro e₁ he₁ e₂ he₂ heq
      have h1 := hlift_down e₁ he₁
      have h2 := hlift_down e₂ he₂
      rw [← h1, ← h2, heq]
    have hmaps : Egood.image down ⊆ (mergedHypergraph G u v huv).edges.filter (fun e => T ⊆ e) := by
      intro eStar heStar
      rcases Finset.mem_image.mp heStar with ⟨e, he, rfl⟩
      have he_f := Finset.mem_filter.mp he
      have he_g := Finset.mem_filter.mp he_f.1
      have hlift : liftFinset (down e) = e := hlift_down e he
      rw [Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · simp only [mergedHypergraph, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]
        have hcard : (down e).card = r := by
          rw [← card_liftFinset, hlift, G.uniform e he_g.1]
        have hu_not_down : (⟨u, huv⟩ : {y : V // y ≠ v}) ∉ down e := by
          intro hmem
          have : u ∈ liftFinset (down e) := mem_liftFinset.mpr ⟨huv, hmem⟩
          rw [hlift] at this
          exact he_f.2.1 this
        refine ⟨hcard, ?_⟩
        simp only [hu_not_down, ite_false, hlift]
        exact he_g.1
      · intro x hx
        have hxl : x.1 ∈ liftFinset T := mem_liftFinset.mpr ⟨x.2, hx⟩
        have hxe : x.1 ∈ liftFinset (down e) := hlift.symm ▸ he_g.2 hxl
        rcases mem_liftFinset.mp hxe with ⟨_, hmem⟩
        exact hmem
    calc Egood.card = (Egood.image down).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((mergedHypergraph G u v huv).edges.filter (fun e => T ⊆ e)).card :=
          Finset.card_le_card hmaps
  omega

/-- Exact codegree lower bound for `G_{u,v}^*` when `u^* ∈ T`:
`2 d ≤ d_{G^*}(T) + (n - r + 2)`. -/
lemma mergedHypergraph_codegree_ge_mem (G : SimpleHypergraph V r) {d : ℕ}
    (hr : 3 ≤ r) (hn : r ≤ Fintype.card V)
    (hmin : G.HasMinCodegree d) {u v : V} (huv : u ≠ v)
    (T : Finset {x : V // x ≠ v})
    (hT : T ∈ (Finset.univ : Finset {x : V // x ≠ v}).powersetCard (r - 1))
    (huT : (⟨u, huv⟩ : {x : V // x ≠ v}) ∈ T) :
    2 * d ≤ (mergedHypergraph G u v huv).codegree T + (Fintype.card V - r + 2) := by
  have hTcard : T.card = r - 1 := (Finset.mem_powersetCard.mp hT).2
  have hTL_card : (liftFinset T).card = r - 1 := by rw [card_liftFinset, hTcard]
  have hv_not_TL : v ∉ liftFinset T := not_mem_liftFinset_self T
  have hu_TL : u ∈ liftFinset T := mem_liftFinset.mpr ⟨huv, huT⟩
  set S : Finset V := (liftFinset T).erase u
  have hScard : S.card = r - 2 := by
    rw [Finset.card_erase_of_mem hu_TL, hTL_card]; omega
  have hu_not_S : u ∉ S := Finset.notMem_erase u _
  have hv_not_S : v ∉ S := fun hv => hv_not_TL (Finset.erase_subset u _ hv)
  set Su : Finset V := insert u S
  set Sv : Finset V := insert v S
  have hSu_eq : Su = liftFinset T := Finset.insert_erase hu_TL
  have hSu_card : Su.card = r - 1 := by rw [hSu_eq, hTL_card]
  have hSv_card : Sv.card = r - 1 := by
    rw [Finset.card_insert_of_notMem hv_not_S, hScard]; omega
  set U : Finset V := (((Finset.univ : Finset V).erase u).erase v) \ S
  have hS_sub : S ⊆ ((Finset.univ : Finset V).erase u).erase v := by
    intro x hx
    rw [Finset.mem_erase, Finset.mem_erase]
    exact ⟨fun h => hv_not_S (h ▸ hx), fun h => hu_not_S (h ▸ hx), Finset.mem_univ _⟩
  have hv_in_erase_u : v ∈ (Finset.univ : Finset V).erase u :=
    Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  have hUcard : U.card = Fintype.card V - r := by
    rw [Finset.card_sdiff_of_subset hS_sub, Finset.card_erase_of_mem hv_in_erase_u,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hScard]
    omega
  let Nu : Finset V := U.filter (fun x => insert x Su ∈ G.edges)
  let Nv : Finset V := U.filter (fun x => insert x Sv ∈ G.edges)
  have hNu_ge : d ≤ Nu.card + 1 := by
    let Eu := G.edges.filter (fun e => Su ⊆ e)
    have hEu_ge : d ≤ Eu.card :=
      hmin Su (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSu_card⟩)
    have hmaps : Eu ⊆ Finset.image (fun x => insert x Su) (insert v Nu) := by
      intro e he
      rw [Finset.mem_filter] at he
      have hdiff : (e \ Su).card = 1 := by
        rw [Finset.card_sdiff_of_subset he.2, G.uniform e he.1, hSu_card]; omega
      rcases Finset.card_eq_one.mp hdiff with ⟨x, hx⟩
      have hxe : x ∈ e := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
      have hxSu : x ∉ Su := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).2
      have he_eq : insert x Su = e := by
        ext y; simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hy)
          · exact hxe
          · exact he.2 hy
        · intro hye
          by_cases hySu : y ∈ Su
          · exact Or.inr hySu
          · left
            have hyin : y ∈ e \ Su := Finset.mem_sdiff.mpr ⟨hye, hySu⟩
            rw [hx, Finset.mem_singleton] at hyin
            exact hyin
      rw [Finset.mem_image]
      refine ⟨x, ?_, he_eq⟩
      by_cases hxv : x = v
      · subst hxv; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        rw [Finset.mem_filter]
        refine ⟨?_, he_eq ▸ he.1⟩
        rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_erase]
        exact ⟨⟨hxv, fun h => hxSu (h ▸ Finset.mem_insert_self u S), Finset.mem_univ _⟩,
          fun h => hxSu (Finset.mem_insert_of_mem h)⟩
    calc d ≤ Eu.card := hEu_ge
      _ ≤ (Finset.image (fun x => insert x Su) (insert v Nu)).card := Finset.card_le_card hmaps
      _ ≤ (insert v Nu).card := Finset.card_image_le
      _ ≤ Nu.card + 1 := Finset.card_insert_le _ _
  have hNv_ge : d ≤ Nv.card + 1 := by
    let Ev := G.edges.filter (fun e => Sv ⊆ e)
    have hEv_ge : d ≤ Ev.card :=
      hmin Sv (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSv_card⟩)
    have hmaps : Ev ⊆ Finset.image (fun x => insert x Sv) (insert u Nv) := by
      intro e he
      rw [Finset.mem_filter] at he
      have hdiff : (e \ Sv).card = 1 := by
        rw [Finset.card_sdiff_of_subset he.2, G.uniform e he.1, hSv_card]; omega
      rcases Finset.card_eq_one.mp hdiff with ⟨x, hx⟩
      have hxe : x ∈ e := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
      have hxSv : x ∉ Sv := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).2
      have he_eq : insert x Sv = e := by
        ext y; simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hy)
          · exact hxe
          · exact he.2 hy
        · intro hye
          by_cases hySv : y ∈ Sv
          · exact Or.inr hySv
          · left
            have hyin : y ∈ e \ Sv := Finset.mem_sdiff.mpr ⟨hye, hySv⟩
            rw [hx, Finset.mem_singleton] at hyin
            exact hyin
      rw [Finset.mem_image]
      refine ⟨x, ?_, he_eq⟩
      by_cases hxu : x = u
      · subst hxu; exact Finset.mem_insert_self _ _
      · apply Finset.mem_insert_of_mem
        rw [Finset.mem_filter]
        refine ⟨?_, he_eq ▸ he.1⟩
        rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_erase]
        exact ⟨⟨fun h => hxSv (h ▸ Finset.mem_insert_self v S), hxu, Finset.mem_univ _⟩,
          fun h => hxSv (Finset.mem_insert_of_mem h)⟩
    calc d ≤ Ev.card := hEv_ge
      _ ≤ (Finset.image (fun x => insert x Sv) (insert u Nv)).card := Finset.card_le_card hmaps
      _ ≤ (insert u Nv).card := Finset.card_image_le
      _ ≤ Nv.card + 1 := Finset.card_insert_le _ _
  have hInter_le : (Nu ∩ Nv).card ≤ (mergedHypergraph G u v huv).codegree T := by
    have hxv : ∀ x ∈ Nu ∩ Nv, x ≠ v := by
      intro x hx
      have hxU : x ∈ U := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).1
      exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxU).1).1
    let g : (x : V) → x ∈ Nu ∩ Nv → Finset {y : V // y ≠ v} :=
      fun x hx => insert ⟨x, hxv x hx⟩ T
    let img := (Nu ∩ Nv).attach.image (fun a => g a.1 a.2)
    have hinj : Set.InjOn (fun a : {x // x ∈ Nu ∩ Nv} => g a.1 a.2)
        ((Nu ∩ Nv).attach : Set {x // x ∈ Nu ∩ Nv}) := by
      intro a _ b _ hab
      have haU : a.1 ∈ U := (Finset.mem_filter.mp (Finset.mem_inter.mp a.2).1).1
      have ha_not_T : (⟨a.1, hxv a.1 a.2⟩ : {y : V // y ≠ v}) ∉ T := by
        intro hmem
        have h1 : a.1 ∈ liftFinset T := mem_liftFinset.mpr ⟨hxv a.1 a.2, hmem⟩
        rw [← hSu_eq] at h1
        rcases Finset.mem_insert.mp h1 with h_eq | h_in_S
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp haU).1).2).1 h_eq
        · exact (Finset.mem_sdiff.mp haU).2 h_in_S
      have hmem_a : (⟨a.1, hxv a.1 a.2⟩ : {y : V // y ≠ v}) ∈ insert ⟨b.1, hxv b.1 b.2⟩ T := by
        dsimp only [g] at hab
        rw [← hab]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hmem_a with heq | hT_a
      · exact Subtype.ext (congrArg (Subtype.val : {y : V // y ≠ v} → V) heq)
      · exact absurd hT_a ha_not_T
    have hsub : img ⊆ (mergedHypergraph G u v huv).edges.filter (fun e => T ⊆ e) := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨x, hx⟩, _, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨?_, Finset.subset_insert _ _⟩
      have hx1 := Finset.mem_filter.mp (Finset.mem_inter.mp hx).1
      have hx2 := Finset.mem_filter.mp (Finset.mem_inter.mp hx).2
      have hxU : x ∈ U := hx1.1
      have hxu : x ≠ u :=
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxU).1).2).1
      have hx_not_S : x ∉ S := (Finset.mem_sdiff.mp hxU).2
      have hx_not_T : (⟨x, hxv x hx⟩ : {y : V // y ≠ v}) ∉ T := by
        intro hmem
        have h1 : x ∈ liftFinset T := mem_liftFinset.mpr ⟨hxv x hx, hmem⟩
        rw [← hSu_eq] at h1
        rcases Finset.mem_insert.mp h1 with rfl | h_in_S
        · exact hxu rfl
        · exact hx_not_S h_in_S
      simp only [mergedHypergraph, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, g]
      have hcard_e : (insert (⟨x, hxv x hx⟩ : {y : V // y ≠ v}) T).card = r := by
        rw [Finset.card_insert_of_notMem hx_not_T, hTcard]; omega
      have huStar_in : (⟨u, huv⟩ : {y : V // y ≠ v}) ∈
          insert (⟨x, hxv x hx⟩ : {y : V // y ≠ v}) T :=
        Finset.mem_insert_of_mem huT
      refine ⟨hcard_e, ?_⟩
      simp only [huStar_in, ite_true]
      have hlift_eq : liftFinset (insert (⟨x, hxv x hx⟩ : {y : V // y ≠ v}) T) = insert x Su := by
        ext y
        simp only [mem_liftFinset, Finset.mem_insert, hSu_eq]
        constructor
        · rintro ⟨hyv, heq | hyT⟩
          · left; exact congrArg Subtype.val heq
          · right; exact ⟨hyv, hyT⟩
        · rintro (hyx | ⟨hyv, hyT⟩)
          · rw [hyx]; exact ⟨hxv x hx, Or.inl rfl⟩
          · exact ⟨hyv, Or.inr hyT⟩
      have hlift_erase : insert v ((liftFinset (insert (⟨x, hxv x hx⟩ : {y : V // y ≠ v}) T)).erase u) =
          insert x Sv := by
        rw [hlift_eq]
        ext y
        simp only [Finset.mem_insert, Finset.mem_erase, Su, Sv]
        constructor
        · rintro (rfl | ⟨hyu, rfl | rfl | hyS⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact absurd rfl hyu
          · exact Or.inr (Or.inr hyS)
        · rintro (rfl | rfl | hyS)
          · exact Or.inr ⟨hxu, Or.inl rfl⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨fun h => hu_not_S (h ▸ hyS), Or.inr (Or.inr hyS)⟩
      rw [hlift_erase, hlift_eq]
      exact ⟨hx1.2, hx2.2⟩
    calc (Nu ∩ Nv).card
        = (Nu ∩ Nv).attach.card := (Finset.card_attach).symm
      _ = img.card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((mergedHypergraph G u v huv).edges.filter (fun e => T ⊆ e)).card :=
          Finset.card_le_card hsub
  have hUnion : (Nu ∪ Nv).card ≤ U.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hIU := Finset.card_union_add_card_inter Nu Nv
  omega

/-- Exact codegree lower bound for `G_{u,v}^*`: for every `(r - 1)`-subset `T` of `{x : V // x ≠ v}`,
either `d ≤ d_{G^*}(T) + 2` (when `u^* ∉ T`) or `2 d ≤ d_{G^*}(T) + (n - r + 2)` (when `u^* ∈ T`). -/
lemma mergedHypergraph_codegree_ge (G : SimpleHypergraph V r) {d : ℕ}
    (hr : 3 ≤ r) (hn : r ≤ Fintype.card V)
    (hmin : G.HasMinCodegree d) {u v : V} (huv : u ≠ v)
    (T : Finset {x : V // x ≠ v})
    (hT : T ∈ (Finset.univ : Finset {x : V // x ≠ v}).powersetCard (r - 1)) :
    (d ≤ (mergedHypergraph G u v huv).codegree T + 2) ∨
    (2 * d ≤ (mergedHypergraph G u v huv).codegree T + (Fintype.card V - r + 2)) := by
  by_cases huT : (⟨u, huv⟩ : {x : V // x ≠ v}) ∈ T
  · exact Or.inr (G.mergedHypergraph_codegree_ge_mem hr hn hmin huv T hT huT)
  · exact Or.inl (G.mergedHypergraph_codegree_ge_notMem hr hmin huv T hT huT)

/-- Real-valued minimum codegree bound for `G_{u,v}^*`:
if `δ_{r-1}(G) ≥ (1 - γ) n` with `γ ∈ [0, 1 / 2]` and `r ≥ 3`, then every `(r - 1)`-set `T` in
`G_{u,v}^*` has `d_{G^*}(T) ≥ (1 - 2 γ)(n - 1) - 2`. -/
lemma mergedHypergraph_codegree_real_ge (G : SimpleHypergraph V r) {d : ℕ} {γ : ℝ}
    (hr : 3 ≤ r) (hn : r ≤ Fintype.card V)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 2)
    (hmin : G.HasMinCodegree d)
    (hd : (1 - γ) * (Fintype.card V : ℝ) ≤ (d : ℝ))
    {u v : V} (huv : u ≠ v)
    (T : Finset {x : V // x ≠ v})
    (hT : T ∈ (Finset.univ : Finset {x : V // x ≠ v}).powersetCard (r - 1)) :
    (1 - 2 * γ) * ((Fintype.card {x : V // x ≠ v} : ℕ) : ℝ) - 2 ≤
      ((mergedHypergraph G u v huv).codegree T : ℝ) := by
  have hcard : Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := card_merged_vertices v
  rw [hcard]
  have hcast_n : ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
    have : 1 ≤ Fintype.card V := by omega
    rw [Nat.cast_sub this]; simp
  rw [hcast_n]
  rcases G.mergedHypergraph_codegree_ge hr hn hmin huv T hT with h1 | h2
  · have h1R : (d : ℝ) ≤ ((mergedHypergraph G u v huv).codegree T : ℝ) + 2 := by exact_mod_cast h1
    have hn_nonneg : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have h2R : 2 * (d : ℝ) ≤ ((mergedHypergraph G u v huv).codegree T : ℝ) +
        ((Fintype.card V - r + 2 : ℕ) : ℝ) := by exact_mod_cast h2
    have hcast_r : ((Fintype.card V - r + 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) - (r : ℝ) + 2 := by
      have hle : r ≤ Fintype.card V := hn
      rw [Nat.cast_add, Nat.cast_sub hle]; simp
    have hr3 : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    rw [hcast_r] at h2R
    nlinarith

/-- Any `q`-clique of `G_{u,v}^*` containing the merged vertex `u^* = ⟨u, huv⟩` yields a
`(q - 1)`-set `K ⊆ V \ {u, v}` extending to a `q`-clique of `G` with both `u` and `v`. -/
lemma merged_clique_gives_extension (G : SimpleHypergraph V r) {q : ℕ} {u v : V} (huv : u ≠ v)
    (Q : Finset {x : V // x ≠ v})
    (hQ : Q ∈ (mergedHypergraph G u v huv).cliques q)
    (huQ : (⟨u, huv⟩ : {x : V // x ≠ v}) ∈ Q) :
    ∃ K : Finset V, K.card = q - 1 ∧ u ∉ K ∧ v ∉ K ∧
      insert u K ∈ G.cliques q ∧ insert v K ∈ G.cliques q := by
  rw [mem_cliques] at hQ
  set uStar : {x : V // x ≠ v} := ⟨u, huv⟩
  have huL : u ∈ liftFinset Q := mem_liftFinset.mpr ⟨huv, huQ⟩
  set K : Finset V := (liftFinset Q).erase u
  have hKcard : K.card = q - 1 := by
    rw [Finset.card_erase_of_mem huL, card_liftFinset, hQ.1]
  have huK : u ∉ K := Finset.notMem_erase u _
  have hvK : v ∉ K := fun hv => not_mem_liftFinset_self Q (Finset.erase_subset u _ hv)
  have hu_ins_eq : insert u K = liftFinset Q := Finset.insert_erase huL
  have hv_card : (insert v K).card = q := by
    rw [Finset.card_insert_of_notMem hvK, hKcard]
    have hq_pos : 1 ≤ q := by
      have : 0 < Q.card := Finset.card_pos.mpr ⟨uStar, huQ⟩
      omega
    omega
  refine ⟨K, hKcard, huK, hvK, ?_, ?_⟩
  · -- `insert u K ∈ G.cliques q`
    rw [mem_cliques, hu_ins_eq]
    refine ⟨by rw [card_liftFinset, hQ.1], ?_⟩
    intro e he
    rw [Finset.mem_powersetCard] at he
    -- Pull `e ⊆ liftFinset Q` back to `eStar ⊆ Q`.
    let eStar : Finset {x : V // x ≠ v} := Q.filter (fun y => y.1 ∈ e)
    have hlift_eStar : liftFinset eStar = e := by
      ext y
      simp only [mem_liftFinset, eStar, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hye⟩; exact hye
      · intro hye
        rcases mem_liftFinset.mp (he.1 hye) with ⟨hyv, hyQ⟩
        exact ⟨hyv, hyQ, hye⟩
    have heStar_card : eStar.card = r := by
      rw [← card_liftFinset, hlift_eStar, he.2]
    have heStar_in : eStar ∈ (mergedHypergraph G u v huv).edges :=
      hQ.2 eStar (Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, heStar_card⟩)
    simp only [mergedHypergraph, Finset.mem_filter] at heStar_in
    split_ifs at heStar_in with h_in
    · exact hlift_eStar ▸ heStar_in.2.1
    · exact hlift_eStar ▸ heStar_in.2
  · -- `insert v K ∈ G.cliques q`
    rw [mem_cliques]
    refine ⟨hv_card, ?_⟩
    intro e he
    rw [Finset.mem_powersetCard] at he
    by_cases hve : v ∈ e
    · -- `e = insert v S` where `S ⊆ K` has size `r - 1`.
      set S : Finset V := e.erase v
      have hSsubK : S ⊆ K := by
        intro x hx
        have hx1 := Finset.mem_erase.mp hx
        rcases Finset.mem_insert.mp (he.1 hx1.2) with rfl | hxK
        · exact absurd rfl hx1.1
        · exact hxK
      have hu_not_S : u ∉ S := fun hu => huK (hSsubK hu)
      let eStar : Finset {x : V // x ≠ v} := insert uStar (Q.filter (fun y => y.1 ∈ S))
      have hlift_eStar : liftFinset eStar = insert u S := by
        ext y
        simp only [mem_liftFinset, eStar, Finset.mem_insert, Finset.mem_filter]
        constructor
        · rintro ⟨hyv, heq | ⟨_, hyS⟩⟩
          · left; exact congrArg Subtype.val heq
          · right; exact hyS
        · rintro (rfl | hyS)
          · exact ⟨huv, Or.inl rfl⟩
          · rcases mem_liftFinset.mp (Finset.erase_subset u _ (hSsubK hyS)) with ⟨hyv, hyQ⟩
            exact ⟨hyv, Or.inr ⟨hyQ, hyS⟩⟩
      have heStar_sub : eStar ⊆ Q := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyf
        · exact huQ
        · exact (Finset.mem_filter.mp hyf).1
      have heStar_card : eStar.card = r := by
        rw [← card_liftFinset, hlift_eStar, Finset.card_insert_of_notMem hu_not_S,
          Finset.card_erase_of_mem hve, he.2]
        have hr1 : 1 ≤ r := by
          have : 0 < e.card := Finset.card_pos.mpr ⟨v, hve⟩
          omega
        omega
      have heStar_in : eStar ∈ (mergedHypergraph G u v huv).edges :=
        hQ.2 eStar (Finset.mem_powersetCard.mpr ⟨heStar_sub, heStar_card⟩)
      simp only [mergedHypergraph, Finset.mem_filter] at heStar_in
      have huStar_in : (⟨u, huv⟩ : {y : V // y ≠ v}) ∈ eStar := Finset.mem_insert_self _ _
      simp only [huStar_in, ite_true] at heStar_in
      have h2 := heStar_in.2.2
      rw [hlift_eStar, Finset.erase_insert hu_not_S, Finset.insert_erase hve] at h2
      exact h2
    · -- `v ∉ e`, so `e ⊆ K ⊆ liftFinset Q` and `u ∉ e`.
      have heK : e ⊆ K := by
        intro x hx
        rcases Finset.mem_insert.mp (he.1 hx) with rfl | hxK
        · exact absurd hx hve
        · exact hxK
      let eStar : Finset {x : V // x ≠ v} := Q.filter (fun y => y.1 ∈ e)
      have hlift_eStar : liftFinset eStar = e := by
        ext y
        simp only [mem_liftFinset, eStar, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, hye⟩; exact hye
        · intro hye
          rcases mem_liftFinset.mp (Finset.erase_subset u _ (heK hye)) with ⟨hyv, hyQ⟩
          exact ⟨hyv, hyQ, hye⟩
      have heStar_card : eStar.card = r := by
        rw [← card_liftFinset, hlift_eStar, he.2]
      have heStar_in : eStar ∈ (mergedHypergraph G u v huv).edges :=
        hQ.2 eStar (Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, heStar_card⟩)
      simp only [mergedHypergraph, Finset.mem_filter] at heStar_in
      split_ifs at heStar_in with h_in
      · exact hlift_eStar ▸ heStar_in.2.1
      · exact hlift_eStar ▸ heStar_in.2

/-! ### Part 2: Transferral-lattice integral `K_q^(r)`-factor from `q`-extendability -/

/-- If `G` is `q`-extendable, `q > 0`, `q ∣ |V|`, and `|V| ≥ 2`, then `G` admits an integral
`K_q^(r)`-factor `ω : K_q^(r)(G) → ℤ`. -/
theorem integralFactor_of_qExtendable (G : SimpleHypergraph V r) {q : ℕ}
    (_hq : 0 < q) (hdvd : q ∣ Fintype.card V) (hn2 : 2 ≤ Fintype.card V)
    (hExt : G.IsQExtendable q) :
    ∃ ω : Finset V → ℤ, G.IsIntegralFactor q ω := by
  classical
  -- Step 1: Write `|V| = m * q` and fix a bijection `e : V ≃ Fin m × Fin q`.
  rcases hdvd with ⟨m, hm⟩
  have heqCard : Fintype.card V = Fintype.card (Fin m × Fin q) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hm, mul_comm]
  let e : V ≃ Fin m × Fin q := Fintype.equivOfCardEq heqCard
  -- Step 2: Pick an initial `q`-clique `Q₀ ∈ G.cliques q` using `|V| ≥ 2` and `hExt`.
  have hne : ∃ u₀ v₀ : V, u₀ ≠ v₀ := Fintype.one_lt_card_iff.mp (by omega)
  rcases hne with ⟨u₀, v₀, huv₀⟩
  rcases hExt u₀ v₀ huv₀ with ⟨K₀, _, _, _, hQ₀, _⟩
  set Q₀ : Finset V := insert u₀ K₀
  have hQ₀_card : Q₀.card = q := (mem_cliques.mp hQ₀).1
  let σ₀ : {x // x ∈ Q₀} ≃ Fin q := Fintype.equivOfCardEq (by simp [hQ₀_card])
  -- Step 3: For every pair `(a, b)`, define a transferral weight `tr a b : Finset V → ℤ`
  -- realizing `1_a - 1_b` in the integer lattice of `q`-cliques.
  let tr : V → V → Finset V → ℤ := fun a b Q =>
    if h : a = b then 0
    else
      let K := Classical.choose (hExt a b h)
      (if Q = insert a K then 1 else 0) - (if Q = insert b K then 1 else 0)
  have htr_sum : ∀ (a b w : V),
      ∑ Q ∈ (G.cliques q).filter (fun Q => w ∈ Q), tr a b Q =
      (if w = a then (1 : ℤ) else 0) - (if w = b then 1 else 0) := by
    intro a b w
    by_cases hab : a = b
    · subst hab; simp [tr]
    · simp only [tr, hab, dite_false]
      set K := Classical.choose (hExt a b hab)
      have hK := Classical.choose_spec (hExt a b hab)
      have hQa : insert a K ∈ G.cliques q := hK.2.2.2.1
      have hQb : insert b K ∈ G.cliques q := hK.2.2.2.2
      have haK : a ∉ K := hK.2.1
      have hbK : b ∉ K := hK.2.2.1
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_filter, hQa, hQb, true_and, Finset.mem_insert]
      by_cases hwa : w = a
      · subst hwa; simp [haK, hab]
      · by_cases hwb : w = b
        · subst hwb; simp [hbK, Ne.symm hab]
        · by_cases hwK : w ∈ K <;> simp [hwa, hwb, hwK]
  -- Step 4: Assemble `ω(Q) = m · 1_{Q = Q₀} + ∑_{i : Fin m} ∑_{x ∈ Q₀} tr (e.symm (i, σ₀ x)) x Q`.
  let ω : Finset V → ℤ := fun Q =>
    (m : ℤ) * (if Q = Q₀ then 1 else 0) +
    ∑ i : Fin m, ∑ x : {y // y ∈ Q₀}, tr (e.symm (i, σ₀ x)) x.1 Q
  refine ⟨ω, ?_⟩
  intro w
  let Qw := (G.cliques q).filter (fun Q => w ∈ Q)
  have hQ₀_sum : ∑ Q ∈ Qw, (m : ℤ) * (if Q = Q₀ then 1 else 0) =
      (m : ℤ) * (if w ∈ Q₀ then 1 else 0) := by
    rw [← Finset.mul_sum, Finset.sum_ite_eq']
    simp [Qw, hQ₀]
  have htr_total :
      ∑ Q ∈ Qw, ∑ i : Fin m, ∑ x : {y // y ∈ Q₀}, tr (e.symm (i, σ₀ x)) x.1 Q =
      ∑ i : Fin m, ∑ x : {y // y ∈ Q₀},
        ((if w = e.symm (i, σ₀ x) then (1 : ℤ) else 0) - (if w = x.1 then 1 else 0)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    exact htr_sum _ _ w
  have hinner : ∀ i : Fin m,
      ∑ x : {y // y ∈ Q₀},
        ((if w = e.symm (i, σ₀ x) then (1 : ℤ) else 0) - (if w = x.1 then 1 else 0)) =
      (if (e w).1 = i then (1 : ℤ) else 0) - (if w ∈ Q₀ then 1 else 0) := by
    intro i
    rw [Finset.sum_sub_distrib]
    congr 1
    · by_cases hi : (e w).1 = i
      · simp only [hi, ite_true]
        let x0 : {y // y ∈ Q₀} := σ₀.symm (e w).2
        have hx0_eq : ∀ x : {y // y ∈ Q₀}, w = e.symm (i, σ₀ x) ↔ x = x0 := by
          intro x
          constructor
          · intro h
            have h1 : e w = (i, σ₀ x) := by rw [h, Equiv.apply_symm_apply]
            have h2 : (e w).2 = σ₀ x := by rw [h1]
            exact σ₀.injective (by simp [x0, h2])
          · rintro rfl
            have h1 : (i, σ₀ x0) = e w := Prod.ext hi.symm (by simp [x0])
            rw [h1, Equiv.symm_apply_apply]
        simp_rw [hx0_eq]
        simp
      · simp only [hi, ite_false]
        apply Finset.sum_eq_zero
        intro x _
        have hne : w ≠ e.symm (i, σ₀ x) := by
          intro h
          have h1 : e w = (i, σ₀ x) := by rw [h, Equiv.apply_symm_apply]
          exact hi (by rw [h1])
        simp [hne]
    · by_cases hw : w ∈ Q₀
      · simp only [hw, ite_true]
        have h1 : ∀ x : {y // y ∈ Q₀}, (w = x.1) ↔ x = ⟨w, hw⟩ := by
          intro x
          exact ⟨fun h => Subtype.ext h.symm, fun h => by rw [h]⟩
        simp_rw [h1]
        simp
      · simp only [hw, ite_false]
        apply Finset.sum_eq_zero
        intro x _
        have hne : w ≠ x.1 := fun h => hw (h ▸ x.2)
        simp [hne]
  calc ∑ Q ∈ Qw, ω Q
      = (∑ Q ∈ Qw, (m : ℤ) * (if Q = Q₀ then 1 else 0)) +
        (∑ Q ∈ Qw, ∑ i : Fin m, ∑ x : {y // y ∈ Q₀}, tr (e.symm (i, σ₀ x)) x.1 Q) :=
        Finset.sum_add_distrib
    _ = (m : ℤ) * (if w ∈ Q₀ then 1 else 0) +
        ∑ i : Fin m, ((if (e w).1 = i then (1 : ℤ) else 0) - (if w ∈ Q₀ then 1 else 0)) := by
        rw [hQ₀_sum, htr_total]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        exact hinner i
    _ = (m : ℤ) * (if w ∈ Q₀ then 1 else 0) +
        ((∑ i : Fin m, if (e w).1 = i then (1 : ℤ) else 0) -
         (∑ _i : Fin m, if w ∈ Q₀ then (1 : ℤ) else 0)) := by
        rw [Finset.sum_sub_distrib]
    _ = (m : ℤ) * (if w ∈ Q₀ then 1 else 0) +
        (1 - (m : ℤ) * (if w ∈ Q₀ then 1 else 0)) := by
        simp [Finset.sum_const]
    _ = 1 := by ring

/-! ### Part 3: Complement duality for equitable hypergraph colorings -/

/-- For any `r`-graph `H` on `n` vertices with `Δ_{r-1}(H) ≤ D`, its complement `Hᶜ` has
minimum `(r - 1)`-degree at least `(n - r + 1) - D`. -/
lemma complement_hasMinCodegree (H : SimpleHypergraph V r) {D : ℕ}
    (hr : 1 ≤ r) (hn : r ≤ Fintype.card V) (hmax : H.HasMaxCodegree D) :
    H.complement.HasMinCodegree ((Fintype.card V - r + 1) - D) := by
  intro S hS
  have hScard : S.card = r - 1 := (Finset.mem_powersetCard.mp hS).2
  have hHD : H.codegree S ≤ D := hmax S hS
  let allExt := ((Finset.univ : Finset V).powersetCard r).filter (fun e => S ⊆ e)
  have hall_card : allExt.card = Fintype.card V - r + 1 := by
    let f : V → Finset V := fun x => insert x S
    have hinj : Set.InjOn f ((Finset.univ \ S : Finset V) : Set V) := by
      intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_coe, Finset.mem_sdiff] at hx₁ hx₂
      dsimp only [f] at heq
      have h1 : x₁ ∈ insert x₂ S := heq ▸ Finset.mem_insert_self x₁ S
      rcases Finset.mem_insert.mp h1 with rfl | hS1
      · rfl
      · exact absurd hS1 hx₁.2
    have himg : (Finset.univ \ S).image f = allExt := by
      ext e
      simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and, allExt,
        Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, f]
      constructor
      · rintro ⟨x, hxS, rfl⟩
        refine ⟨?_, Finset.subset_insert _ _⟩
        rw [Finset.card_insert_of_notMem hxS, hScard]; omega
      · rintro ⟨hecard, hSe⟩
        have hdiff : (e \ S).card = 1 := by
          rw [Finset.card_sdiff_of_subset hSe, hecard, hScard]; omega
        rcases Finset.card_eq_one.mp hdiff with ⟨x, hx⟩
        have hxe : x ∈ e := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
        have hxS : x ∉ S := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).2
        refine ⟨x, hxS, ?_⟩
        ext y; simp only [Finset.mem_insert]
        constructor
        · rintro (rfl | hyS)
          · exact hxe
          · exact hSe hyS
        · intro hye
          by_cases hyS : y ∈ S
          · exact Or.inr hyS
          · left
            have hyin : y ∈ e \ S := Finset.mem_sdiff.mpr ⟨hye, hyS⟩
            rw [hx, Finset.mem_singleton] at hyin
            exact hyin
    rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, hScard]
    omega
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := allExt) (p := fun e => e ∈ H.edges)
  have hH_eq : (allExt.filter (fun e => e ∈ H.edges)).card = H.codegree S := by
    unfold codegree
    congr 1
    ext e
    simp only [allExt, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨H.uniform e h.1, h.2⟩, h.1⟩⟩
  have hC_eq : (allExt.filter (fun e => e ∉ H.edges)).card = H.complement.codegree S := by
    unfold codegree complement
    congr 1
    ext e
    simp only [allExt, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    tauto
  omega

/-- A `K_q^(r)`-factor in `Hᶜ` yields an `(n / q)`-equitable proper coloring of `H`. -/
theorem equitableColoring_of_cliqueFactor (H : SimpleHypergraph V r) {q : ℕ}
    (hF : H.complement.HasCliqueFactor q) : H.HasEquitableColoring q := by
  rcases hF with ⟨F, hcliques, hdisj, hcov⟩
  refine ⟨F, ?_, hdisj, hcov⟩
  intro I hI
  have hcl := mem_cliques.mp (hcliques I hI)
  refine ⟨hcl.1, ?_⟩
  intro e heH heI
  have heComp : e ∈ H.complement.edges :=
    hcl.2 e (Finset.mem_powersetCard.mpr ⟨heI, H.uniform e heH⟩)
  exact (Finset.mem_filter.mp heComp).2 heH

end SimpleHypergraph

end HypergraphHajnalSzemeredi
