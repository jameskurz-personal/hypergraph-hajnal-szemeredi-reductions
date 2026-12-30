module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Tactic

/-!
# Neumann-Series Reduction from Fractional Clique Decompositions to Fractional Clique Factors

Author: James Kurz (james.kurz@gmail.com, ORCID: 0009-0005-1784-7675), Independent Researcher.

Proves that for every fixed uniformity `r ≥ 3`, clique order `q > r`, and `n ≥ 10 q`,
every `n`-vertex simple `r`-uniform hypergraph `G` with minimum `(r - 1)`-degree at least
`(1 - γ)(n - r + 1)` (in particular, at least `(1 - γ) n`) for `0 ≤ γ ≤ 1 / (10 q)` that
admits a fractional `K_q^(r)`-decomposition also admits an exact fractional `K_q^(r)`-factor
(as well as a robust vertex-weighted fractional `K_q^(r)`-factor for any vertex demand `t`
with `|t u - 1| ≤ 1 / (10 q)`).

The proof reweights each `q`-clique `Q` by `w Q * ∑ v ∈ Q, β v`, reduces the vertex-coverage
equation to a perturbation `M̃ = A₀ - E` of the rank-one-shifted identity
`A₀ = (1 - b) I + b J` (`b = (q - 1) / (n - 1)`), inverts `A₀` explicitly by
`B₀ = a⁻¹ (I - (b / q) J)`, proves the `ℓ_∞` contraction bound `‖B₀ E‖_∞ ≤ 2 / 9 < 1`,
and applies the Banach fixed-point theorem (`ContractingWith.fixedPoint`) on `V → ℝ` to
obtain strictly positive vertex weights `β u > 0`.
-/

@[expose] public section

namespace HypergraphHajnalSzemeredi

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

lemma mem_cliques {G : SimpleHypergraph V r} {q : ℕ} {Q : Finset V} :
    Q ∈ G.cliques q ↔ Q.card = q ∧ ∀ e ∈ Q.powersetCard r, e ∈ G.edges := by
  simp [cliques, Finset.mem_powersetCard]

/-- The `(r - 1)`-codegree of a subset `S ⊆ V`: number of edges of `G` containing `S`. -/
def codegree (G : SimpleHypergraph V r) (S : Finset V) : ℕ :=
  (G.edges.filter (fun e => S ⊆ e)).card

/-- `G` has minimum `(r - 1)`-degree at least `d`. -/
def HasMinCodegree (G : SimpleHypergraph V r) (d : ℕ) : Prop :=
  ∀ S ∈ (Finset.univ : Finset V).powersetCard (r - 1), d ≤ G.codegree S

/-- The vertex degree `d_G(u)` of `u ∈ V`. -/
def vertexDeg (G : SimpleHypergraph V r) (u : V) : ℕ :=
  (G.edges.filter (fun e => u ∈ e)).card

/-- The pair degree `d_G({u, v})` of `u, v ∈ V`. -/
def pairDeg (G : SimpleHypergraph V r) (u v : V) : ℕ :=
  (G.edges.filter (fun e => u ∈ e ∧ v ∈ e)).card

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

lemma isCliqueCovered_of_isFracFactor {G : SimpleHypergraph V r} {q : ℕ} {ω : Finset V → ℝ}
    (hω : G.IsFracFactor q ω) : G.IsCliqueCovered q := by
  intro u
  by_contra h
  push Not at h
  have hempty : (G.cliques q).filter (fun Q => u ∈ Q) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    exact fun Q hQ => h Q hQ
  have hsum := hω.2 u
  rw [hempty, Finset.sum_empty] at hsum
  norm_num at hsum

/-! ### Exact binomial and double-counting degree bounds -/

/-- Exact binomial identity `(k + 1) * C(m, k + 1) = (m - k) * C(m, k)`. -/
lemma succ_mul_choose_eq (m k : ℕ) :
    (k + 1) * Nat.choose m (k + 1) = (m - k) * Nat.choose m k := by
  have h2 := Nat.choose_succ_right_eq m k
  linarith

/-- Upper bound `d_G(u) ≤ C(n - 1, r - 1)` for `r ≥ 1`. -/
lemma vertexDeg_le_choose (G : SimpleHypergraph V r) (u : V) :
    G.vertexDeg u ≤ Nat.choose (Fintype.card V - 1) (r - 1) := by
  unfold vertexDeg
  let f : Finset V → Finset V := fun e => e.erase u
  have hinj : Set.InjOn f (G.edges.filter (fun e => u ∈ e) : Set (Finset V)) := by
    intro e₁ he₁ e₂ he₂ hfe
    simp only [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
    dsimp only [f] at hfe
    have h1 := Finset.insert_erase he₁.2
    have h2 := Finset.insert_erase he₂.2
    rw [← h1, ← h2, hfe]
  have hmaps : Finset.image f (G.edges.filter (fun e => u ∈ e)) ⊆
      ((Finset.univ : Finset V).erase u).powersetCard (r - 1) := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
    rw [Finset.mem_filter] at he
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_erase] at hx ⊢
      exact ⟨hx.1, Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem he.2, G.uniform e he.1]
  calc (G.edges.filter (fun e => u ∈ e)).card
      = (Finset.image f (G.edges.filter (fun e => u ∈ e))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (((Finset.univ : Finset V).erase u).powersetCard (r - 1)).card :=
        Finset.card_le_card hmaps
    _ = Nat.choose (((Finset.univ : Finset V).erase u).card) (r - 1) :=
        Finset.card_powersetCard _ _
    _ = Nat.choose (Fintype.card V - 1) (r - 1) := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]

/-- Upper bound `d_G({u, v}) ≤ C(n - 2, r - 2)` for `u ≠ v` and `r ≥ 2`. -/
lemma pairDeg_le_choose (G : SimpleHypergraph V r) (hr : 2 ≤ r) {u v : V} (huv : u ≠ v) :
    G.pairDeg u v ≤ Nat.choose (Fintype.card V - 2) (r - 2) := by
  unfold pairDeg
  let f : Finset V → Finset V := fun e => (e.erase u).erase v
  have hinj : Set.InjOn f (G.edges.filter (fun e => u ∈ e ∧ v ∈ e) : Set (Finset V)) := by
    intro e₁ he₁ e₂ he₂ hfe
    simp only [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
    dsimp only [f] at hfe
    have hv1 : v ∈ e₁.erase u := Finset.mem_erase.mpr ⟨huv.symm, he₁.2.2⟩
    have hv2 : v ∈ e₂.erase u := Finset.mem_erase.mpr ⟨huv.symm, he₂.2.2⟩
    have h1 : e₁.erase u = e₂.erase u := by
      rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, hfe]
    rw [← Finset.insert_erase he₁.2.1, ← Finset.insert_erase he₂.2.1, h1]
  have hmaps : Finset.image f (G.edges.filter (fun e => u ∈ e ∧ v ∈ e)) ⊆
      (((Finset.univ : Finset V).erase u).erase v).powersetCard (r - 2) := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
    rw [Finset.mem_filter] at he
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_erase] at hx ⊢
      refine ⟨hx.1, ?_⟩
      rw [Finset.mem_erase] at hx ⊢
      exact ⟨hx.2.1, Finset.mem_univ _⟩
    · have hv : v ∈ e.erase u := Finset.mem_erase.mpr ⟨huv.symm, he.2.2⟩
      rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem he.2.1, G.uniform e he.1]
      omega
  calc (G.edges.filter (fun e => u ∈ e ∧ v ∈ e)).card
      = (Finset.image f (G.edges.filter (fun e => u ∈ e ∧ v ∈ e))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((((Finset.univ : Finset V).erase u).erase v).powersetCard (r - 2)).card :=
        Finset.card_le_card hmaps
    _ = Nat.choose ((((Finset.univ : Finset V).erase u).erase v).card) (r - 2) :=
        Finset.card_powersetCard _ _
    _ = Nat.choose (Fintype.card V - 2) (r - 2) := by
        have hv : v ∈ (Finset.univ : Finset V).erase u :=
          Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ]
        have : Fintype.card V - 1 - 1 = Fintype.card V - 2 := by omega
        rw [this]

/-- Double-counting lower bound `(r - 1) * d_G(u) ≥ C(n - 1, r - 2) * d` from minimum codegree `d`. -/
lemma vertexDeg_double_count (G : SimpleHypergraph V r) {d : ℕ} (hr : 2 ≤ r)
    (hmin : G.HasMinCodegree d) (u : V) :
    Nat.choose (Fintype.card V - 1) (r - 2) * d ≤ (r - 1) * G.vertexDeg u := by
  let Sset := ((Finset.univ : Finset V).powersetCard (r - 1)).filter (fun S => u ∈ S)
  let Eset := G.edges.filter (fun e => u ∈ e)
  have hS_card : Sset.card = Nat.choose (Fintype.card V - 1) (r - 2) := by
    let f : Finset V → Finset V := fun S => S.erase u
    have hinj : Set.InjOn f (Sset : Set (Finset V)) := by
      intro s₁ hs₁ s₂ hs₂ hfe
      simp only [Finset.mem_coe, Sset, Finset.mem_filter] at hs₁ hs₂
      dsimp only [f] at hfe
      rw [← Finset.insert_erase hs₁.2, ← Finset.insert_erase hs₂.2, hfe]
    have himg : Finset.image f Sset = ((Finset.univ : Finset V).erase u).powersetCard (r - 2) := by
      ext t
      simp only [Finset.mem_image, Sset, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨S, ⟨hScard, huS⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · intro x hx
          rw [Finset.mem_erase] at hx ⊢
          exact ⟨hx.1, Finset.mem_univ _⟩
        · rw [Finset.card_erase_of_mem huS, hScard]; omega
      · rintro ⟨htsub, htcard⟩
        have hu_not : u ∉ t := fun hu => (Finset.mem_erase.mp (htsub hu)).1 rfl
        refine ⟨insert u t, ⟨?_, Finset.mem_insert_self u t⟩, ?_⟩
        · rw [Finset.card_insert_of_notMem hu_not, htcard]; omega
        · dsimp only [f]; exact Finset.erase_insert hu_not
    rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_powersetCard,
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
  have hdouble :
      ∑ S ∈ Sset, (Eset.filter (fun e => S ⊆ e)).card =
      ∑ e ∈ Eset, (Sset.filter (fun S => S ⊆ e)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hLHS : Sset.card * d ≤ ∑ S ∈ Sset, (Eset.filter (fun e => S ⊆ e)).card := by
    calc Sset.card * d
        = ∑ _S ∈ Sset, d := by simp
      _ ≤ ∑ S ∈ Sset, (Eset.filter (fun e => S ⊆ e)).card := by
          apply Finset.sum_le_sum
          intro S hS
          rw [Finset.mem_filter] at hS
          have hdeg := hmin S hS.1
          have hfilt : Eset.filter (fun e => S ⊆ e) = G.edges.filter (fun e => S ⊆ e) := by
            ext e
            simp only [Eset, Finset.mem_filter]
            exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 hS.2⟩, h.2⟩⟩
          rw [hfilt]
          exact hdeg
  have hRHS : ∑ e ∈ Eset, (Sset.filter (fun S => S ⊆ e)).card = (r - 1) * Eset.card := by
    calc ∑ e ∈ Eset, (Sset.filter (fun S => S ⊆ e)).card
        = ∑ _e ∈ Eset, (r - 1) := by
          apply Finset.sum_congr rfl
          intro e he
          rw [Finset.mem_filter] at he
          have hecard : e.card = r := G.uniform e he.1
          have hbij : Finset.image (fun x => e.erase x) (e.erase u) =
              Sset.filter (fun S => S ⊆ e) := by
            ext S
            simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_filter, Sset,
              Finset.mem_powersetCard, Finset.subset_univ, true_and]
            constructor
            · rintro ⟨x, ⟨hxu, hxe⟩, rfl⟩
              refine ⟨⟨?_, Finset.mem_erase.mpr ⟨Ne.symm hxu, he.2⟩⟩, Finset.erase_subset _ _⟩
              rw [Finset.card_erase_of_mem hxe, hecard]
            · rintro ⟨⟨hScard, huS⟩, hSe⟩
              have hdiff_card : (e \ S).card = 1 := by
                rw [Finset.card_sdiff_of_subset hSe, hecard, hScard]; omega
              rcases Finset.card_eq_one.mp hdiff_card with ⟨x, hx⟩
              have hxe : x ∈ e := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
              have hxS : x ∉ S := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).2
              have hxu : x ≠ u := fun h => hxS (h ▸ huS)
              refine ⟨x, ⟨hxu, hxe⟩, ?_⟩
              ext y
              simp only [Finset.mem_erase]
              constructor
              · rintro ⟨hyx, hye⟩
                by_contra hyS
                have hmem : y ∈ e \ S := Finset.mem_sdiff.mpr ⟨hye, hyS⟩
                rw [hx, Finset.mem_singleton] at hmem
                exact hyx hmem
              · intro hyS
                exact ⟨fun h => hxS (h ▸ hyS), hSe hyS⟩
          have hinj2 : Set.InjOn (fun x => e.erase x) (e.erase u : Set V) := by
            intro x₁ hx₁ x₂ hx₂ heq
            simp only [Finset.mem_coe, Finset.mem_erase] at hx₁ hx₂
            dsimp only at heq
            by_contra hne
            have h1 : x₂ ∈ e.erase x₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hx₂.2⟩
            rw [heq] at h1
            exact (Finset.mem_erase.mp h1).1 rfl
          rw [← hbij, Finset.card_image_of_injOn hinj2, Finset.card_erase_of_mem he.2, hecard]
      _ = Eset.card * (r - 1) := by simp
      _ = (r - 1) * Eset.card := Nat.mul_comm _ _
  rw [hS_card] at hLHS
  rw [hdouble, hRHS] at hLHS
  exact hLHS

/-- Double-counting lower bound `(r - 2) * d_G({u, v}) ≥ C(n - 2, r - 3) * d` for `r ≥ 3`, `u ≠ v`. -/
lemma pairDeg_double_count (G : SimpleHypergraph V r) {d : ℕ} (hr : 3 ≤ r)
    (hmin : G.HasMinCodegree d) {u v : V} (huv : u ≠ v) :
    Nat.choose (Fintype.card V - 2) (r - 3) * d ≤ (r - 2) * G.pairDeg u v := by
  let Sset := ((Finset.univ : Finset V).powersetCard (r - 1)).filter (fun S => u ∈ S ∧ v ∈ S)
  let Eset := G.edges.filter (fun e => u ∈ e ∧ v ∈ e)
  have hS_card : Sset.card = Nat.choose (Fintype.card V - 2) (r - 3) := by
    let f : Finset V → Finset V := fun S => (S.erase u).erase v
    have hinj : Set.InjOn f (Sset : Set (Finset V)) := by
      intro s₁ hs₁ s₂ hs₂ hfe
      simp only [Finset.mem_coe, Sset, Finset.mem_filter] at hs₁ hs₂
      dsimp only [f] at hfe
      have hv1 : v ∈ s₁.erase u := Finset.mem_erase.mpr ⟨huv.symm, hs₁.2.2⟩
      have hv2 : v ∈ s₂.erase u := Finset.mem_erase.mpr ⟨huv.symm, hs₂.2.2⟩
      have h1 : s₁.erase u = s₂.erase u := by
        rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, hfe]
      rw [← Finset.insert_erase hs₁.2.1, ← Finset.insert_erase hs₂.2.1, h1]
    have himg : Finset.image f Sset =
        (((Finset.univ : Finset V).erase u).erase v).powersetCard (r - 3) := by
      ext t
      simp only [Finset.mem_image, Sset, Finset.mem_filter, Finset.mem_powersetCard,
        Finset.subset_univ, true_and]
      constructor
      · rintro ⟨S, ⟨hScard, huS, hvS⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · intro x hx
          rw [Finset.mem_erase] at hx ⊢
          refine ⟨hx.1, ?_⟩
          rw [Finset.mem_erase] at hx ⊢
          exact ⟨hx.2.1, Finset.mem_univ _⟩
        · have hvS' : v ∈ S.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvS⟩
          rw [Finset.card_erase_of_mem hvS', Finset.card_erase_of_mem huS, hScard]; omega
      · rintro ⟨htsub, htcard⟩
        have hv_not : v ∉ t := fun hv => (Finset.mem_erase.mp (htsub hv)).1 rfl
        have hu_not : u ∉ t := fun hu =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp (htsub hu)).2).1 rfl
        have hu_not' : u ∉ insert v t := by
          rw [Finset.mem_insert]; push Not; exact ⟨huv, hu_not⟩
        refine ⟨insert u (insert v t), ⟨?_, Finset.mem_insert_self u _,
          Finset.mem_insert_of_mem (Finset.mem_insert_self v t)⟩, ?_⟩
        · rw [Finset.card_insert_of_notMem hu_not', Finset.card_insert_of_notMem hv_not, htcard]
          omega
        · dsimp only [f]; rw [Finset.erase_insert hu_not', Finset.erase_insert hv_not]
    have hv_mem : v ∈ (Finset.univ : Finset V).erase u :=
      Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_powersetCard,
      Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ]
    have : Fintype.card V - 1 - 1 = Fintype.card V - 2 := by omega
    rw [this]
  have hdouble :
      ∑ S ∈ Sset, (Eset.filter (fun e => S ⊆ e)).card =
      ∑ e ∈ Eset, (Sset.filter (fun S => S ⊆ e)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hLHS : Sset.card * d ≤ ∑ S ∈ Sset, (Eset.filter (fun e => S ⊆ e)).card := by
    calc Sset.card * d
        = ∑ _S ∈ Sset, d := by simp
      _ ≤ ∑ S ∈ Sset, (Eset.filter (fun e => S ⊆ e)).card := by
          apply Finset.sum_le_sum
          intro S hS
          rw [Finset.mem_filter] at hS
          have hdeg := hmin S hS.1
          have hfilt : Eset.filter (fun e => S ⊆ e) = G.edges.filter (fun e => S ⊆ e) := by
            ext e
            simp only [Eset, Finset.mem_filter]
            exact ⟨fun h => ⟨h.1.1, h.2⟩,
              fun h => ⟨⟨h.1, h.2 hS.2.1, h.2 hS.2.2⟩, h.2⟩⟩
          rw [hfilt]
          exact hdeg
  have hRHS : ∑ e ∈ Eset, (Sset.filter (fun S => S ⊆ e)).card = (r - 2) * Eset.card := by
    calc ∑ e ∈ Eset, (Sset.filter (fun S => S ⊆ e)).card
        = ∑ _e ∈ Eset, (r - 2) := by
          apply Finset.sum_congr rfl
          intro e he
          rw [Finset.mem_filter] at he
          have hecard : e.card = r := G.uniform e he.1
          have hv_mem : v ∈ e.erase u := Finset.mem_erase.mpr ⟨huv.symm, he.2.2⟩
          have hbij : Finset.image (fun x => e.erase x) ((e.erase u).erase v) =
              Sset.filter (fun S => S ⊆ e) := by
            ext S
            simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_filter, Sset,
              Finset.mem_powersetCard, Finset.subset_univ, true_and]
            constructor
            · rintro ⟨x, ⟨hxv, hxu, hxe⟩, rfl⟩
              refine ⟨⟨?_, Finset.mem_erase.mpr ⟨Ne.symm hxu, he.2.1⟩,
                Finset.mem_erase.mpr ⟨Ne.symm hxv, he.2.2⟩⟩, Finset.erase_subset _ _⟩
              rw [Finset.card_erase_of_mem hxe, hecard]
            · rintro ⟨⟨hScard, huS, hvS⟩, hSe⟩
              have hdiff_card : (e \ S).card = 1 := by
                rw [Finset.card_sdiff_of_subset hSe, hecard, hScard]; omega
              rcases Finset.card_eq_one.mp hdiff_card with ⟨x, hx⟩
              have hxe : x ∈ e := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).1
              have hxS : x ∉ S := (Finset.mem_sdiff.mp (hx ▸ Finset.mem_singleton_self x)).2
              have hxu : x ≠ u := fun h => hxS (h ▸ huS)
              have hxv : x ≠ v := fun h => hxS (h ▸ hvS)
              refine ⟨x, ⟨hxv, hxu, hxe⟩, ?_⟩
              ext y
              simp only [Finset.mem_erase]
              constructor
              · rintro ⟨hyx, hye⟩
                by_contra hyS
                have hmem : y ∈ e \ S := Finset.mem_sdiff.mpr ⟨hye, hyS⟩
                rw [hx, Finset.mem_singleton] at hmem
                exact hyx hmem
              · intro hyS
                exact ⟨fun h => hxS (h ▸ hyS), hSe hyS⟩
          have hinj2 : Set.InjOn (fun x => e.erase x) (((e.erase u).erase v) : Set V) := by
            intro x₁ hx₁ x₂ hx₂ heq
            simp only [Finset.mem_coe, Finset.mem_erase] at hx₁ hx₂
            dsimp only at heq
            by_contra hne
            have h1 : x₂ ∈ e.erase x₁ := Finset.mem_erase.mpr ⟨Ne.symm hne, hx₂.2.2⟩
            rw [heq] at h1
            exact (Finset.mem_erase.mp h1).1 rfl
          rw [← hbij, Finset.card_image_of_injOn hinj2, Finset.card_erase_of_mem hv_mem,
            Finset.card_erase_of_mem he.2.1, hecard]
          omega
      _ = Eset.card * (r - 2) := by simp
      _ = (r - 2) * Eset.card := Nat.mul_comm _ _
  rw [hS_card] at hLHS
  rw [hdouble, hRHS] at hLHS
  exact hLHS

/-- Real lower bound `d_G(u) ≥ (1 - γ) * C(n - 1, r - 1)` when `d ≥ (1 - γ) * (n - r + 1)`. -/
lemma vertexDeg_real_ge (G : SimpleHypergraph V r) {d : ℕ} {γ : ℝ}
    (hr : 2 ≤ r) (hn : r ≤ Fintype.card V)
    (hmin : G.HasMinCodegree d)
    (hd : (1 - γ) * ((Fintype.card V - r + 1 : ℕ) : ℝ) ≤ (d : ℝ)) (u : V) :
    (1 - γ) * (Nat.choose (Fintype.card V - 1) (r - 1) : ℝ) ≤ (G.vertexDeg u : ℝ) := by
  have hdc := G.vertexDeg_double_count hr hmin u
  have hdcR : (Nat.choose (Fintype.card V - 1) (r - 2) : ℝ) * (d : ℝ) ≤
      ((r - 1 : ℕ) : ℝ) * (G.vertexDeg u : ℝ) := by exact_mod_cast hdc
  have hbin : (r - 1) * Nat.choose (Fintype.card V - 1) (r - 1) =
      (Fintype.card V - r + 1) * Nat.choose (Fintype.card V - 1) (r - 2) := by
    have h1 := succ_mul_choose_eq (Fintype.card V - 1) (r - 2)
    have h2 : r - 2 + 1 = r - 1 := by omega
    have h3 : Fintype.card V - 1 - (r - 2) = Fintype.card V - r + 1 := by omega
    rw [h2, h3] at h1
    exact h1
  have hbinR : ((r - 1 : ℕ) : ℝ) * (Nat.choose (Fintype.card V - 1) (r - 1) : ℝ) =
      ((Fintype.card V - r + 1 : ℕ) : ℝ) * (Nat.choose (Fintype.card V - 1) (r - 2) : ℝ) := by
    exact_mod_cast hbin
  have hrpos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
    have : 0 < r - 1 := by omega
    exact_mod_cast this
  have hchoose_nonneg : (0 : ℝ) ≤ (Nat.choose (Fintype.card V - 1) (r - 2) : ℝ) :=
    Nat.cast_nonneg _
  have hmul : ((r - 1 : ℕ) : ℝ) * ((1 - γ) * (Nat.choose (Fintype.card V - 1) (r - 1) : ℝ)) ≤
      ((r - 1 : ℕ) : ℝ) * (G.vertexDeg u : ℝ) := by
    calc ((r - 1 : ℕ) : ℝ) * ((1 - γ) * (Nat.choose (Fintype.card V - 1) (r - 1) : ℝ))
        = (1 - γ) * (((r - 1 : ℕ) : ℝ) * (Nat.choose (Fintype.card V - 1) (r - 1) : ℝ)) := by ring
      _ = (1 - γ) * (((Fintype.card V - r + 1 : ℕ) : ℝ) *
            (Nat.choose (Fintype.card V - 1) (r - 2) : ℝ)) := by rw [hbinR]
      _ = (Nat.choose (Fintype.card V - 1) (r - 2) : ℝ) *
            ((1 - γ) * ((Fintype.card V - r + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (Nat.choose (Fintype.card V - 1) (r - 2) : ℝ) * (d : ℝ) :=
            mul_le_mul_of_nonneg_left hd hchoose_nonneg
      _ ≤ ((r - 1 : ℕ) : ℝ) * (G.vertexDeg u : ℝ) := hdcR
  exact le_of_mul_le_mul_left hmul hrpos

/-- Real lower bound `d_G({u, v}) ≥ (1 - γ) * C(n - 2, r - 2)` when `d ≥ (1 - γ) * (n - r + 1)`. -/
lemma pairDeg_real_ge (G : SimpleHypergraph V r) {d : ℕ} {γ : ℝ}
    (hr : 3 ≤ r) (hn : r ≤ Fintype.card V)
    (hmin : G.HasMinCodegree d)
    (hd : (1 - γ) * ((Fintype.card V - r + 1 : ℕ) : ℝ) ≤ (d : ℝ))
    {u v : V} (huv : u ≠ v) :
    (1 - γ) * (Nat.choose (Fintype.card V - 2) (r - 2) : ℝ) ≤ (G.pairDeg u v : ℝ) := by
  have hdc := G.pairDeg_double_count hr hmin huv
  have hdcR : (Nat.choose (Fintype.card V - 2) (r - 3) : ℝ) * (d : ℝ) ≤
      ((r - 2 : ℕ) : ℝ) * (G.pairDeg u v : ℝ) := by exact_mod_cast hdc
  have hbin : (r - 2) * Nat.choose (Fintype.card V - 2) (r - 2) =
      (Fintype.card V - r + 1) * Nat.choose (Fintype.card V - 2) (r - 3) := by
    have h1 := succ_mul_choose_eq (Fintype.card V - 2) (r - 3)
    have h2 : r - 3 + 1 = r - 2 := by omega
    have h3 : Fintype.card V - 2 - (r - 3) = Fintype.card V - r + 1 := by omega
    rw [h2, h3] at h1
    exact h1
  have hbinR : ((r - 2 : ℕ) : ℝ) * (Nat.choose (Fintype.card V - 2) (r - 2) : ℝ) =
      ((Fintype.card V - r + 1 : ℕ) : ℝ) * (Nat.choose (Fintype.card V - 2) (r - 3) : ℝ) := by
    exact_mod_cast hbin
  have hrpos : (0 : ℝ) < ((r - 2 : ℕ) : ℝ) := by
    have : 0 < r - 2 := by omega
    exact_mod_cast this
  have hchoose_nonneg : (0 : ℝ) ≤ (Nat.choose (Fintype.card V - 2) (r - 3) : ℝ) :=
    Nat.cast_nonneg _
  have hmul : ((r - 2 : ℕ) : ℝ) * ((1 - γ) * (Nat.choose (Fintype.card V - 2) (r - 2) : ℝ)) ≤
      ((r - 2 : ℕ) : ℝ) * (G.pairDeg u v : ℝ) := by
    calc ((r - 2 : ℕ) : ℝ) * ((1 - γ) * (Nat.choose (Fintype.card V - 2) (r - 2) : ℝ))
        = (1 - γ) * (((r - 2 : ℕ) : ℝ) * (Nat.choose (Fintype.card V - 2) (r - 2) : ℝ)) := by ring
      _ = (1 - γ) * (((Fintype.card V - r + 1 : ℕ) : ℝ) *
            (Nat.choose (Fintype.card V - 2) (r - 3) : ℝ)) := by rw [hbinR]
      _ = (Nat.choose (Fintype.card V - 2) (r - 3) : ℝ) *
            ((1 - γ) * ((Fintype.card V - r + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (Nat.choose (Fintype.card V - 2) (r - 3) : ℝ) * (d : ℝ) :=
            mul_le_mul_of_nonneg_left hd hchoose_nonneg
      _ ≤ ((r - 2 : ℕ) : ℝ) * (G.pairDeg u v : ℝ) := hdcR
  exact le_of_mul_le_mul_left hmul hrpos

/-! ### Double-counting clique sums from a fractional decomposition -/

/-- For any fractional `K_q^(r)`-decomposition `w`,
`C(q - 1, r - 1) * ∑_{Q ∋ u} w(Q) = d_G(u)`. -/
lemma choose_mul_sum_cliques_vertex (G : SimpleHypergraph V r) {q : ℕ} {w : Finset V → ℝ}
    (hr : 1 ≤ r) (hw : G.IsFracDecomp q w) (u : V) :
    (Nat.choose (q - 1) (r - 1) : ℝ) *
      ∑ Q ∈ (G.cliques q).filter (fun Q => u ∈ Q), w Q = (G.vertexDeg u : ℝ) := by
  let Qset := (G.cliques q).filter (fun Q => u ∈ Q)
  let Eset := G.edges.filter (fun e => u ∈ e)
  have hcount : ∀ Q ∈ Qset,
      (Eset.filter (fun e => e ⊆ Q)).card = Nat.choose (q - 1) (r - 1) := by
    intro Q hQ
    rw [Finset.mem_filter, mem_cliques] at hQ
    let f : Finset V → Finset V := fun e => e.erase u
    have hinj : Set.InjOn f (Eset.filter (fun e => e ⊆ Q) : Set (Finset V)) := by
      intro e₁ he₁ e₂ he₂ hfe
      simp only [Finset.mem_coe, Finset.mem_filter, Eset] at he₁ he₂
      dsimp only [f] at hfe
      rw [← Finset.insert_erase he₁.1.2, ← Finset.insert_erase he₂.1.2, hfe]
    have himg : Finset.image f (Eset.filter (fun e => e ⊆ Q)) =
        (Q.erase u).powersetCard (r - 1) := by
      ext s
      simp only [Finset.mem_image, Finset.mem_filter, Eset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨e, ⟨⟨heE, hue⟩, heQ⟩, rfl⟩
        refine ⟨Finset.erase_subset_erase u heQ, ?_⟩
        rw [Finset.card_erase_of_mem hue, G.uniform e heE]
      · rintro ⟨hsQ, hscard⟩
        have hu_not : u ∉ s := fun hu => (Finset.mem_erase.mp (hsQ hu)).1 rfl
        have hsub : insert u s ⊆ Q := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact hQ.2
          · exact (Finset.mem_erase.mp (hsQ hxs)).2
        have hcard : (insert u s).card = r := by
          rw [Finset.card_insert_of_notMem hu_not, hscard]; omega
        have hinE : insert u s ∈ G.edges :=
          hQ.1.2 (insert u s) (Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩)
        exact ⟨insert u s, ⟨⟨hinE, Finset.mem_insert_self u s⟩, hsub⟩,
          Finset.erase_insert hu_not⟩
    rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_powersetCard,
      Finset.card_erase_of_mem hQ.2, hQ.1.1]
  calc (Nat.choose (q - 1) (r - 1) : ℝ) * ∑ Q ∈ Qset, w Q
      = ∑ Q ∈ Qset, (Nat.choose (q - 1) (r - 1) : ℝ) * w Q := by rw [Finset.mul_sum]
    _ = ∑ Q ∈ Qset, ∑ e ∈ Eset, if e ⊆ Q then w Q else 0 := by
        apply Finset.sum_congr rfl
        intro Q hQ
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount Q hQ]
    _ = ∑ e ∈ Eset, ∑ Q ∈ Qset, if e ⊆ Q then w Q else 0 := Finset.sum_comm
    _ = ∑ e ∈ Eset, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro e he
        rw [← Finset.sum_filter]
        rw [Finset.mem_filter] at he
        have hfilt : Qset.filter (fun Q => e ⊆ Q) = (G.cliques q).filter (fun Q => e ⊆ Q) := by
          ext Q
          simp only [Qset, Finset.mem_filter]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 he.2⟩, h.2⟩⟩
        rw [hfilt]
        exact hw.2 e he.1
    _ = (G.vertexDeg u : ℝ) := by
        simp [Eset, vertexDeg]

/-- For any fractional `K_q^(r)`-decomposition `w` and distinct `u ≠ v`,
`C(q - 2, r - 2) * ∑_{Q ⊇ {u, v}} w(Q) = d_G({u, v})`. -/
lemma choose_mul_sum_cliques_pair (G : SimpleHypergraph V r) {q : ℕ} {w : Finset V → ℝ}
    (hr : 2 ≤ r) (hw : G.IsFracDecomp q w) {u v : V} (huv : u ≠ v) :
    (Nat.choose (q - 2) (r - 2) : ℝ) *
      ∑ Q ∈ (G.cliques q).filter (fun Q => u ∈ Q ∧ v ∈ Q), w Q = (G.pairDeg u v : ℝ) := by
  let Qset := (G.cliques q).filter (fun Q => u ∈ Q ∧ v ∈ Q)
  let Eset := G.edges.filter (fun e => u ∈ e ∧ v ∈ e)
  have hcount : ∀ Q ∈ Qset,
      (Eset.filter (fun e => e ⊆ Q)).card = Nat.choose (q - 2) (r - 2) := by
    intro Q hQ
    rw [Finset.mem_filter, mem_cliques] at hQ
    let f : Finset V → Finset V := fun e => (e.erase u).erase v
    have hinj : Set.InjOn f (Eset.filter (fun e => e ⊆ Q) : Set (Finset V)) := by
      intro e₁ he₁ e₂ he₂ hfe
      simp only [Finset.mem_coe, Finset.mem_filter, Eset] at he₁ he₂
      dsimp only [f] at hfe
      have hv1 : v ∈ e₁.erase u := Finset.mem_erase.mpr ⟨huv.symm, he₁.1.2.2⟩
      have hv2 : v ∈ e₂.erase u := Finset.mem_erase.mpr ⟨huv.symm, he₂.1.2.2⟩
      have h1 : e₁.erase u = e₂.erase u := by
        rw [← Finset.insert_erase hv1, ← Finset.insert_erase hv2, hfe]
      rw [← Finset.insert_erase he₁.1.2.1, ← Finset.insert_erase he₂.1.2.1, h1]
    have himg : Finset.image f (Eset.filter (fun e => e ⊆ Q)) =
        ((Q.erase u).erase v).powersetCard (r - 2) := by
      ext s
      simp only [Finset.mem_image, Finset.mem_filter, Eset, Finset.mem_powersetCard]
      constructor
      · rintro ⟨e, ⟨⟨heE, hue, hve⟩, heQ⟩, rfl⟩
        refine ⟨Finset.erase_subset_erase v (Finset.erase_subset_erase u heQ), ?_⟩
        have hv : v ∈ e.erase u := Finset.mem_erase.mpr ⟨huv.symm, hve⟩
        rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hue, G.uniform e heE]
        omega
      · rintro ⟨hsQ, hscard⟩
        have hv_not : v ∉ s := fun hv => (Finset.mem_erase.mp (hsQ hv)).1 rfl
        have hu_not : u ∉ s := fun hu =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp (hsQ hu)).2).1 rfl
        have hu_not' : u ∉ insert v s := by
          rw [Finset.mem_insert]; push Not; exact ⟨huv, hu_not⟩
        have hsub : insert u (insert v s) ⊆ Q := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx1
          · exact hQ.2.1
          · rcases Finset.mem_insert.mp hx1 with rfl | hxs
            · exact hQ.2.2
            · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hsQ hxs)).2).2
        have hcard : (insert u (insert v s)).card = r := by
          rw [Finset.card_insert_of_notMem hu_not', Finset.card_insert_of_notMem hv_not, hscard]
          omega
        have hinE : insert u (insert v s) ∈ G.edges :=
          hQ.1.2 _ (Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩)
        refine ⟨insert u (insert v s), ⟨⟨hinE, Finset.mem_insert_self u _,
          Finset.mem_insert_of_mem (Finset.mem_insert_self v s)⟩, hsub⟩, ?_⟩
        dsimp only [f]; rw [Finset.erase_insert hu_not', Finset.erase_insert hv_not]
    have hvQ : v ∈ Q.erase u := Finset.mem_erase.mpr ⟨huv.symm, hQ.2.2⟩
    rw [← Finset.card_image_of_injOn hinj, himg, Finset.card_powersetCard,
      Finset.card_erase_of_mem hvQ, Finset.card_erase_of_mem hQ.2.1, hQ.1.1]
    have : q - 1 - 1 = q - 2 := by omega
    rw [this]
  calc (Nat.choose (q - 2) (r - 2) : ℝ) * ∑ Q ∈ Qset, w Q
      = ∑ Q ∈ Qset, (Nat.choose (q - 2) (r - 2) : ℝ) * w Q := by rw [Finset.mul_sum]
    _ = ∑ Q ∈ Qset, ∑ e ∈ Eset, if e ⊆ Q then w Q else 0 := by
        apply Finset.sum_congr rfl
        intro Q hQ
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount Q hQ]
    _ = ∑ e ∈ Eset, ∑ Q ∈ Qset, if e ⊆ Q then w Q else 0 := Finset.sum_comm
    _ = ∑ e ∈ Eset, (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro e he
        rw [← Finset.sum_filter]
        rw [Finset.mem_filter] at he
        have hfilt : Qset.filter (fun Q => e ⊆ Q) = (G.cliques q).filter (fun Q => e ⊆ Q) := by
          ext Q
          simp only [Qset, Finset.mem_filter]
          exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2 he.2.1, h.2 he.2.2⟩, h.2⟩⟩
        rw [hfilt]
        exact hw.2 e he.1
    _ = (G.pairDeg u v : ℝ) := by
        simp [Eset, pairDeg]

/-! ### Neumann-series / Banach fixed-point inversion and exact fractional factor -/

/-- Exact Sherman-Morrison operator `A₀ x = a x + b (∑ v, x v)` and its explicit inverse
`B₀ y = a⁻¹ (y - (b / q) ∑ v, y v)`. -/
private noncomputable def opA0 (n q : ℕ) (x : V → ℝ) : V → ℝ :=
  let b : ℝ := ((q - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)
  let a : ℝ := 1 - b
  fun u => a * x u + b * ∑ v : V, x v

private noncomputable def opB0 (n q : ℕ) (y : V → ℝ) : V → ℝ :=
  let b : ℝ := ((q - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)
  let a : ℝ := 1 - b
  fun u => a⁻¹ * (y u - (b / (q : ℝ)) * ∑ v : V, y v)

omit [DecidableEq V] in
private lemma opA0_opB0 {n q : ℕ} (hn : Fintype.card V = n) (hq : 1 ≤ q) (hnq : q < n)
    (y : V → ℝ) : opA0 n q (opB0 n q y) = y := by
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by
    have : 0 < n - 1 := by omega
    exact_mod_cast this.ne'
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show 0 < q by omega).ne'
  have ha0 : (1 : ℝ) - ((q - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) ≠ 0 := by
    have hlt : ((q - 1 : ℕ) : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show q - 1 < n - 1 by omega)
    have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hdiv : ((q - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) < 1 := (div_lt_one hpos).mpr hlt
    linarith
  have hnb : (n : ℝ) * (((q - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) +
      (1 - ((q - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)) = (q : ℝ) := by
    have hcast_n : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
      have : n = (n - 1) + 1 := by omega
      exact_mod_cast this
    have hcast_q : (q : ℝ) = ((q - 1 : ℕ) : ℝ) + 1 := by
      have : q = (q - 1) + 1 := by omega
      exact_mod_cast this
    rw [hcast_n, hcast_q]
    field_simp [hn1]
    ring
  ext u
  simp only [opA0, opB0]
  set b : ℝ := ((q - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)
  set a : ℝ := 1 - b
  have hsum : ∑ v : V, a⁻¹ * (y v - b / (q : ℝ) * ∑ w : V, y w) =
      a⁻¹ * (1 - (n : ℝ) * b / (q : ℝ)) * ∑ w : V, y w := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hn,
      nsmul_eq_mul]
    ring
  rw [hsum]
  have hq_eq : a + (n : ℝ) * b = (q : ℝ) := by linarith [hnb]
  have h1 : 1 - (n : ℝ) * b / (q : ℝ) = a / (q : ℝ) := by
    field_simp [hq0]
    linarith
  rw [h1]
  field_simp [ha0, hq0]
  ring

omit [DecidableEq V] in
private lemma opB0_const_one {n q : ℕ} (hn : Fintype.card V = n) (hq : 1 ≤ q) (hnq : q < n) :
    opB0 (V := V) n q (fun _ => 1) = fun _ => (q : ℝ)⁻¹ := by
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 0 < n - 1 by omega).ne'
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (show 0 < q by omega).ne'
  have ha0 : (1 : ℝ) - ((q - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) ≠ 0 := by
    have hlt : ((q - 1 : ℕ) : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show q - 1 < n - 1 by omega)
    have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hdiv : ((q - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) < 1 := (div_lt_one hpos).mpr hlt
    linarith
  have hcast_n : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
    have : n = (n - 1) + 1 := by omega
    exact_mod_cast this
  have hcast_q : (q : ℝ) = ((q - 1 : ℕ) : ℝ) + 1 := by
    have : q = (q - 1) + 1 := by omega
    exact_mod_cast this
  ext u
  simp only [opB0, Finset.sum_const, Finset.card_univ, hn, nsmul_eq_mul, mul_one]
  set b : ℝ := ((q - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)
  set a : ℝ := 1 - b
  have ha_eq : a = (q : ℝ) - (n : ℝ) * b := by
    show 1 - ((q - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) =
      (q : ℝ) - (n : ℝ) * (((q - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ))
    rw [hcast_n, hcast_q]
    field_simp [hn1]
    ring
  have hnum : 1 - b / (q : ℝ) * (n : ℝ) = a / (q : ℝ) := by
    field_simp [hq0]
    linarith
  rw [hnum]
  field_simp [ha0, hq0]

private lemma opB0_norm_le {n q : ℕ} (hn : Fintype.card V = n) (hq : 2 ≤ q) (hnq : 10 * q ≤ n)
    (y : V → ℝ) : ‖opB0 n q y‖ ≤ (20 / 9 : ℝ) * ‖y‖ := by
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  set b : ℝ := ((q - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)
  set a : ℝ := 1 - b
  have hb_nonneg : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) hn1_pos.le
  have hb_le : b ≤ 1 / 10 := by
    rw [div_le_div_iff₀ hn1_pos (by norm_num : (0 : ℝ) < 10)]
    have hnat : (q - 1) * 10 ≤ 1 * (n - 1) := by omega
    exact_mod_cast hnat
  have ha_ge : (9 / 10 : ℝ) ≤ a := by linarith
  have ha_pos : 0 < a := by linarith
  have hbq_le : b / (q : ℝ) ≤ 1 := by
    have : b ≤ (q : ℝ) := by
      have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    exact (div_le_one hq_pos).mpr this
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg y))]
  intro u
  rw [Real.norm_eq_abs]
  simp only [opB0]
  have hrew : y u - b / (q : ℝ) * ∑ v : V, y v =
      (1 - b / (q : ℝ)) * y u - (b / (q : ℝ)) * ∑ v ∈ Finset.univ.erase u, y v := by
    rw [← Finset.add_sum_erase Finset.univ y (Finset.mem_univ u)]
    ring
  rw [hrew, abs_mul, abs_inv, abs_of_pos ha_pos]
  have htri : |(1 - b / (q : ℝ)) * y u - b / (q : ℝ) * ∑ v ∈ Finset.univ.erase u, y v| ≤
      (1 - b / (q : ℝ)) * ‖y‖ + (b / (q : ℝ)) * (((n - 1 : ℕ) : ℝ) * ‖y‖) := by
    calc |(1 - b / (q : ℝ)) * y u - b / (q : ℝ) * ∑ v ∈ Finset.univ.erase u, y v|
        ≤ |(1 - b / (q : ℝ)) * y u| + |b / (q : ℝ) * ∑ v ∈ Finset.univ.erase u, y v| :=
          abs_sub _ _
      _ = (1 - b / (q : ℝ)) * |y u| + (b / (q : ℝ)) * |∑ v ∈ Finset.univ.erase u, y v| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith),
            abs_of_nonneg (div_nonneg hb_nonneg hq_pos.le)]
      _ ≤ (1 - b / (q : ℝ)) * ‖y‖ + (b / (q : ℝ)) * (((n - 1 : ℕ) : ℝ) * ‖y‖) := by
          have hyu : |y u| ≤ ‖y‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm y u
          have hsum_le : |∑ v ∈ Finset.univ.erase u, y v| ≤ ((n - 1 : ℕ) : ℝ) * ‖y‖ := by
            calc |∑ v ∈ Finset.univ.erase u, y v|
                ≤ ∑ v ∈ Finset.univ.erase u, |y v| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _v ∈ Finset.univ.erase u, ‖y‖ := by
                  apply Finset.sum_le_sum
                  intro v _
                  simpa [Real.norm_eq_abs] using norm_le_pi_norm y v
              _ = ((n - 1 : ℕ) : ℝ) * ‖y‖ := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
                    Finset.card_univ, hn, nsmul_eq_mul]
          gcongr
  have hcoeff : (1 - b / (q : ℝ)) + (b / (q : ℝ)) * ((n - 1 : ℕ) : ℝ) ≤ 2 := by
    have hbn1 : b * ((n - 1 : ℕ) : ℝ) = ((q - 1 : ℕ) : ℝ) := div_mul_cancel₀ _ hn1_pos.ne'
    have hq1_le : ((q - 1 : ℕ) : ℝ) / (q : ℝ) ≤ 1 := by
      rw [div_le_one hq_pos]
      exact_mod_cast (show q - 1 ≤ q by omega)
    have hbq_nonneg : 0 ≤ b / (q : ℝ) := div_nonneg hb_nonneg hq_pos.le
    calc (1 - b / (q : ℝ)) + (b / (q : ℝ)) * ((n - 1 : ℕ) : ℝ)
        = 1 - b / (q : ℝ) + (b * ((n - 1 : ℕ) : ℝ)) / (q : ℝ) := by ring
      _ = 1 - b / (q : ℝ) + ((q - 1 : ℕ) : ℝ) / (q : ℝ) := by rw [hbn1]
      _ ≤ 1 - 0 + 1 := by linarith
      _ = 2 := by ring
  have hinv_le : a⁻¹ ≤ 10 / 9 := by
    rw [inv_le_comm₀ ha_pos (by norm_num : (0 : ℝ) < 10 / 9)]
    linarith
  calc a⁻¹ * |(1 - b / (q : ℝ)) * y u - b / (q : ℝ) * ∑ v ∈ Finset.univ.erase u, y v|
      ≤ a⁻¹ * ((1 - b / (q : ℝ)) * ‖y‖ + (b / (q : ℝ)) * (((n - 1 : ℕ) : ℝ) * ‖y‖)) :=
        mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr ha_pos.le)
    _ = a⁻¹ * (((1 - b / (q : ℝ)) + (b / (q : ℝ)) * ((n - 1 : ℕ) : ℝ)) * ‖y‖) := by ring
    _ ≤ a⁻¹ * (2 * ‖y‖) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr ha_pos.le)
        exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg y)
    _ ≤ (10 / 9 : ℝ) * (2 * ‖y‖) :=
        mul_le_mul_of_nonneg_right hinv_le (mul_nonneg (by norm_num) (norm_nonneg y))
    _ = (20 / 9 : ℝ) * ‖y‖ := by ring

/-- **Explicit Robust Neumann-Series Reduction Theorem.**
For `r ≥ 3`, `q > r`, `n ≥ 10 q`, and `0 ≤ γ ≤ 1 / (10 q)`, if an `n`-vertex simple `r`-graph
`G` has minimum `(r - 1)`-degree at least `(1 - γ)(n - r + 1)` and admits a fractional
`K_q^(r)`-decomposition `w`, then for every target vertex demand `t : V → ℝ` with
`|t u - 1| ≤ 1 / (10 q)`, there exist strictly positive vertex weights `β : V → ℝ` (satisfying
the explicit scaled lower bound `3 / (7 q) ≤ α * β u` where `α = C(n-1, r-1) / C(q-1, r-1)`)
such that the reweighted clique function `ω Q := w Q * ∑ v ∈ Q, β v` is a nonnegative
vertex-weighted fractional `K_q^(r)`-factor covering every vertex `u` to exact weight `t u`. -/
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
      G.IsWeightedFracFactor q t (fun Q => w Q * ∑ v ∈ Q, β v) := by
  set n : ℕ := Fintype.card V with hn_def
  have hnq : q < n := by omega
  have hq2 : 2 ≤ q := by omega
  have hnr : r ≤ n := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
  have hcn1_pos : (0 : ℝ) < (Nat.choose (n - 1) (r - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show r - 1 ≤ n - 1 by omega)
  have hcn2_pos : (0 : ℝ) < (Nat.choose (n - 2) (r - 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show r - 2 ≤ n - 2 by omega)
  have hcq1_pos : (0 : ℝ) < (Nat.choose (q - 1) (r - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show r - 1 ≤ q - 1 by omega)
  have hcq2_pos : (0 : ℝ) < (Nat.choose (q - 2) (r - 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (show r - 2 ≤ q - 2 by omega)
  set α : ℝ := (Nat.choose (n - 1) (r - 1) : ℝ) / (Nat.choose (q - 1) (r - 1) : ℝ)
  have hα_pos : 0 < α := div_pos hcn1_pos hcq1_pos
  set b : ℝ := ((q - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ)
  -- Normalized matrix entries `M̃_{u,v}` and error entries `E_{u,v} = (A₀)_{u,v} - M̃_{u,v}`.
  let Mtilde : V → V → ℝ := fun u v =>
    if u = v then (G.vertexDeg u : ℝ) / (Nat.choose (n - 1) (r - 1) : ℝ)
    else b * ((G.pairDeg u v : ℝ) / (Nat.choose (n - 2) (r - 2) : ℝ))
  let Emat : V → V → ℝ := fun u v =>
    if u = v then 1 - (G.vertexDeg u : ℝ) / (Nat.choose (n - 1) (r - 1) : ℝ)
    else b * (1 - (G.pairDeg u v : ℝ) / (Nat.choose (n - 2) (r - 2) : ℝ))
  let opE : (V → ℝ) → (V → ℝ) := fun x u => ∑ v : V, Emat u v * x v
  -- Exact decomposition `A₀ x - E x = M̃ x`.
  have hA0_sub_E : ∀ (x : V → ℝ) (u : V),
      opA0 n q x u - opE x u = ∑ v : V, Mtilde u v * x v := by
    intro x u
    simp only [opA0, opE, Mtilde, Emat]
    have hsum_A0 : (1 - b) * x u + b * ∑ v : V, x v =
        ∑ v : V, (if u = v then (1 : ℝ) else b) * x v := by
      rw [← Finset.add_sum_erase Finset.univ (fun v => (if u = v then (1 : ℝ) else b) * x v)
        (Finset.mem_univ u)]
      rw [← Finset.add_sum_erase Finset.univ x (Finset.mem_univ u)]
      have hother : ∑ v ∈ Finset.univ.erase u, (if u = v then (1 : ℝ) else b) * x v =
          b * ∑ v ∈ Finset.univ.erase u, x v := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v hv
        have hne : u ≠ v := (Finset.mem_erase.mp hv).1.symm
        simp [hne]
      rw [hother]
      simp only [ite_true, one_mul]
      ring
    rw [hsum_A0, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    by_cases huv : u = v <;> simp [huv] <;> ring
  -- Entrywise error bounds `0 ≤ E_{u,u} ≤ γ` and `0 ≤ E_{u,v} ≤ γ b`.
  have hE_diag : ∀ u : V, 0 ≤ Emat u u ∧ Emat u u ≤ γ := by
    intro u
    simp only [Emat, ite_true]
    have hle : (G.vertexDeg u : ℝ) ≤ (Nat.choose (n - 1) (r - 1) : ℝ) := by
      exact_mod_cast G.vertexDeg_le_choose u
    have hge : (1 - γ) * (Nat.choose (n - 1) (r - 1) : ℝ) ≤ (G.vertexDeg u : ℝ) :=
      G.vertexDeg_real_ge (by omega) hnr hmin hd u
    have hdiv_le : (G.vertexDeg u : ℝ) / (Nat.choose (n - 1) (r - 1) : ℝ) ≤ 1 :=
      (div_le_one hcn1_pos).mpr hle
    have hdiv_ge : 1 - γ ≤ (G.vertexDeg u : ℝ) / (Nat.choose (n - 1) (r - 1) : ℝ) :=
      (le_div_iff₀ hcn1_pos).mpr hge
    exact ⟨by linarith, by linarith⟩
  have hE_off : ∀ {u v : V}, u ≠ v → 0 ≤ Emat u v ∧ Emat u v ≤ γ * b := by
    intro u v huv
    simp only [Emat, huv, ite_false]
    have hb_nonneg : 0 ≤ b := div_nonneg (Nat.cast_nonneg _) hn1_pos.le
    have hle : (G.pairDeg u v : ℝ) ≤ (Nat.choose (n - 2) (r - 2) : ℝ) := by
      exact_mod_cast G.pairDeg_le_choose (by omega) huv
    have hge : (1 - γ) * (Nat.choose (n - 2) (r - 2) : ℝ) ≤ (G.pairDeg u v : ℝ) :=
      G.pairDeg_real_ge hr hnr hmin hd huv
    have hdiv_le : (G.pairDeg u v : ℝ) / (Nat.choose (n - 2) (r - 2) : ℝ) ≤ 1 :=
      (div_le_one hcn2_pos).mpr hle
    have hdiv_ge : 1 - γ ≤ (G.pairDeg u v : ℝ) / (Nat.choose (n - 2) (r - 2) : ℝ) :=
      (le_div_iff₀ hcn2_pos).mpr hge
    exact ⟨mul_nonneg hb_nonneg (by linarith),
      by nlinarith⟩
  -- Operator norm bound `‖E x‖ ≤ (1 / 10) * ‖x‖`.
  have hE_norm : ∀ x : V → ℝ, ‖opE x‖ ≤ (1 / 10 : ℝ) * ‖x‖ := by
    intro x
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg x))]
    intro u
    rw [Real.norm_eq_abs]
    have hrow : ∑ v : V, |Emat u v| ≤ γ * (q : ℝ) := by
      rw [← Finset.add_sum_erase Finset.univ (fun v => |Emat u v|) (Finset.mem_univ u)]
      have h1 : |Emat u u| ≤ γ := by
        rw [abs_of_nonneg (hE_diag u).1]
        exact (hE_diag u).2
      have h2 : ∑ v ∈ Finset.univ.erase u, |Emat u v| ≤ ((n - 1 : ℕ) : ℝ) * (γ * b) := by
        calc ∑ v ∈ Finset.univ.erase u, |Emat u v|
            ≤ ∑ _v ∈ Finset.univ.erase u, (γ * b) := by
              apply Finset.sum_le_sum
              intro v hv
              have hne : u ≠ v := (Finset.mem_erase.mp hv).1.symm
              rw [abs_of_nonneg (hE_off hne).1]
              exact (hE_off hne).2
          _ = ((n - 1 : ℕ) : ℝ) * (γ * b) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
                Finset.card_univ, ← hn_def, nsmul_eq_mul]
      have hnb : ((n - 1 : ℕ) : ℝ) * (γ * b) = γ * ((q - 1 : ℕ) : ℝ) := by
        have hbn1 : ((n - 1 : ℕ) : ℝ) * b = ((q - 1 : ℕ) : ℝ) := mul_div_cancel₀ _ hn1_pos.ne'
        calc ((n - 1 : ℕ) : ℝ) * (γ * b) = γ * (((n - 1 : ℕ) : ℝ) * b) := by ring
          _ = γ * ((q - 1 : ℕ) : ℝ) := by rw [hbn1]
      have hqcast : (1 : ℝ) + ((q - 1 : ℕ) : ℝ) = (q : ℝ) := by
        have : 1 + (q - 1) = q := by omega
        exact_mod_cast this
      calc |Emat u u| + ∑ v ∈ Finset.univ.erase u, |Emat u v|
          ≤ γ + γ * ((q - 1 : ℕ) : ℝ) := by linarith
        _ = γ * (1 + ((q - 1 : ℕ) : ℝ)) := by ring
        _ = γ * (q : ℝ) := by rw [hqcast]
    have hγq : γ * (q : ℝ) ≤ 1 / 10 := by
      calc γ * (q : ℝ) ≤ (1 / (10 * (q : ℝ))) * (q : ℝ) :=
            mul_le_mul_of_nonneg_right hγ hq_pos.le
        _ = 1 / 10 := by field_simp [hq_pos.ne']
    calc |opE x u|
        ≤ ∑ v : V, |Emat u v * x v| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ v : V, |Emat u v| * |x v| := by simp_rw [abs_mul]
      _ ≤ ∑ v : V, |Emat u v| * ‖x‖ := by
          apply Finset.sum_le_sum
          intro v _
          exact mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x v) (abs_nonneg _)
      _ = (∑ v : V, |Emat u v|) * ‖x‖ := by rw [← Finset.sum_mul]
      _ ≤ (γ * (q : ℝ)) * ‖x‖ := mul_le_mul_of_nonneg_right hrow (norm_nonneg x)
      _ ≤ (1 / 10 : ℝ) * ‖x‖ := mul_le_mul_of_nonneg_right hγq (norm_nonneg x)
  -- Linearity of `opB0` and `opE` for differences.
  have hB0_sub : ∀ y₁ y₂ : V → ℝ, opB0 n q y₁ - opB0 n q y₂ = opB0 n q (y₁ - y₂) := by
    intro y₁ y₂; ext u
    simp only [Pi.sub_apply, opB0, Finset.sum_sub_distrib]
    ring
  have hE_sub : ∀ x₁ x₂ : V → ℝ, opE x₁ - opE x₂ = opE (x₁ - x₂) := by
    intro x₁ x₂; ext u
    simp only [Pi.sub_apply, opE, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro v _; ring
  -- Contraction map `Φ(x) = B₀ t + B₀ (E x)` with constant `2 / 9 < 1`.
  let Φ : (V → ℝ) → (V → ℝ) := fun x u => opB0 n q t u + opB0 n q (opE x) u
  have hContr : ContractingWith (2 / 9 : NNReal) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : Φ x - Φ y = opB0 n q (opE (x - y)) := by
      have h1 : Φ x - Φ y = opB0 n q (opE x) - opB0 n q (opE y) := by
        ext u; simp [Φ]
      rw [h1, hB0_sub, hE_sub]
    rw [hdiff]
    calc ‖opB0 n q (opE (x - y))‖
        ≤ (20 / 9 : ℝ) * ‖opE (x - y)‖ := opB0_norm_le hn_def.symm hq2 hn _
      _ ≤ (20 / 9 : ℝ) * ((1 / 10 : ℝ) * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (hE_norm _) (by norm_num)
      _ = ((2 / 9 : NNReal) : ℝ) * ‖x - y‖ := by norm_num; ring
  -- Obtain the fixed point `β̃ = Φ(β̃)` via Banach's fixed-point theorem.
  let βtilde : V → ℝ := hContr.fixedPoint Φ
  have hfix : Φ βtilde = βtilde := hContr.fixedPoint_isFixedPt
  -- Verify `M̃ β̃ = t`.
  have hM_eq : ∀ u : V, ∑ v : V, Mtilde u v * βtilde v = t u := by
    have hA0_β : opA0 n q βtilde = fun u => t u + opE βtilde u := by
      have hB0_add : Φ βtilde = opB0 n q (fun u => t u + opE βtilde u) := by
        ext u
        simp only [Φ, opB0, Finset.sum_add_distrib]
        ring
      calc opA0 n q βtilde = opA0 n q (Φ βtilde) := by rw [hfix]
        _ = opA0 n q (opB0 n q (fun u => t u + opE βtilde u)) := by rw [hB0_add]
        _ = fun u => t u + opE βtilde u := opA0_opB0 hn_def.symm (by omega) hnq _
    intro u
    rw [← hA0_sub_E βtilde u, hA0_β]
    ring
  -- Positivity of `β̃`: `β̃ u ≥ 3 / (7 q) > 0`.
  have hB0t_close : ∀ u : V, |opB0 n q t u - (q : ℝ)⁻¹| ≤ 2 / (9 * (q : ℝ)) := by
    have hsub : opB0 n q t - opB0 n q (fun _ => 1) = opB0 n q (t - fun _ => 1) := hB0_sub _ _
    have ht_norm : ‖t - fun _ => (1 : ℝ)‖ ≤ 1 / (10 * (q : ℝ)) := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro u
      simpa [Real.norm_eq_abs] using ht u
    have hnorm : ‖opB0 n q (t - fun _ => 1)‖ ≤ 2 / (9 * (q : ℝ)) := by
      calc ‖opB0 n q (t - fun _ => 1)‖
          ≤ (20 / 9 : ℝ) * ‖t - fun _ => (1 : ℝ)‖ := opB0_norm_le hn_def.symm hq2 hn _
        _ ≤ (20 / 9 : ℝ) * (1 / (10 * (q : ℝ))) :=
            mul_le_mul_of_nonneg_left ht_norm (by norm_num)
        _ = 2 / (9 * (q : ℝ)) := by field_simp [hq_pos.ne']; ring
    intro u
    have hpt : |opB0 n q t u - opB0 n q (fun _ => (1 : ℝ)) u| ≤ 2 / (9 * (q : ℝ)) := by
      have heq : opB0 n q t u - opB0 n q (fun _ => (1 : ℝ)) u =
          opB0 n q (t - fun _ => (1 : ℝ)) u := congrFun hsub u
      calc |opB0 n q t u - opB0 n q (fun _ => (1 : ℝ)) u|
          = ‖opB0 n q (t - fun _ => (1 : ℝ)) u‖ := by rw [heq, Real.norm_eq_abs]
        _ ≤ ‖opB0 n q (t - fun _ => (1 : ℝ))‖ := norm_le_pi_norm _ u
        _ ≤ 2 / (9 * (q : ℝ)) := hnorm
    have h1 := opB0_const_one (V := V) hn_def.symm (by omega) hnq
    simpa [h1] using hpt
  have hB0t_norm : ‖opB0 n q t‖ ≤ 11 / (9 * (q : ℝ)) := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro u
    rw [Real.norm_eq_abs]
    have h1 := hB0t_close u
    have h2 : |opB0 n q t u| ≤ (q : ℝ)⁻¹ + 2 / (9 * (q : ℝ)) := by
      have := abs_sub_abs_le_abs_sub (opB0 n q t u) (q : ℝ)⁻¹
      rw [abs_of_pos (inv_pos.mpr hq_pos)] at this
      linarith
    have h3 : (q : ℝ)⁻¹ + 2 / (9 * (q : ℝ)) = 11 / (9 * (q : ℝ)) := by
      field_simp [hq_pos.ne']; ring
    linarith
  have hβ_norm : ‖βtilde‖ ≤ 11 / (7 * (q : ℝ)) := by
    have hstep : ‖βtilde‖ ≤ ‖opB0 n q t‖ + (2 / 9 : ℝ) * ‖βtilde‖ := by
      have htri : ‖Φ βtilde‖ ≤ ‖opB0 n q t‖ + ‖opB0 n q (opE βtilde)‖ := norm_add_le _ _
      rw [hfix] at htri
      have h2 : ‖opB0 n q (opE βtilde)‖ ≤ (2 / 9 : ℝ) * ‖βtilde‖ := by
        calc ‖opB0 n q (opE βtilde)‖
            ≤ (20 / 9 : ℝ) * ‖opE βtilde‖ := opB0_norm_le hn_def.symm hq2 hn _
          _ ≤ (20 / 9 : ℝ) * ((1 / 10 : ℝ) * ‖βtilde‖) :=
              mul_le_mul_of_nonneg_left (hE_norm _) (by norm_num)
          _ = (2 / 9 : ℝ) * ‖βtilde‖ := by ring
      linarith
    have hscale : (7 / 9 : ℝ) * (11 / (7 * (q : ℝ))) = 11 / (9 * (q : ℝ)) := by
      field_simp [hq_pos.ne']
    linarith [hB0t_norm, hscale]
  have hβ_ge : ∀ u : V, 3 / (7 * (q : ℝ)) ≤ βtilde u := by
    intro u
    have hdiff : |βtilde u - opB0 n q t u| ≤ 22 / (63 * (q : ℝ)) := by
      have heq : βtilde u - opB0 n q t u = opB0 n q (opE βtilde) u := by
        have hu := congrFun hfix u
        simp only [Φ] at hu
        linarith
      rw [heq]
      calc |opB0 n q (opE βtilde) u|
          ≤ ‖opB0 n q (opE βtilde)‖ := by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (opB0 n q (opE βtilde)) u
        _ ≤ (20 / 9 : ℝ) * ‖opE βtilde‖ := opB0_norm_le hn_def.symm hq2 hn _
        _ ≤ (20 / 9 : ℝ) * ((1 / 10 : ℝ) * ‖βtilde‖) :=
            mul_le_mul_of_nonneg_left (hE_norm _) (by norm_num)
        _ ≤ (20 / 9 : ℝ) * ((1 / 10 : ℝ) * (11 / (7 * (q : ℝ)))) := by
            gcongr
        _ = 22 / (63 * (q : ℝ)) := by ring
    have hclose := hB0t_close u
    have h1 := (abs_le.mp hdiff).1
    have h2 := (abs_le.mp hclose).1
    have h3 : 3 / (7 * (q : ℝ)) = (q : ℝ)⁻¹ - 2 / (9 * (q : ℝ)) - 22 / (63 * (q : ℝ)) := by
      field_simp [hq_pos.ne']; ring
    linarith
  have hβ_pos : ∀ u : V, 0 < βtilde u := fun u =>
    lt_of_lt_of_le (by positivity) (hβ_ge u)
  -- Construct `β v = βtilde v / α > 0` and `ω(Q) = w(Q) * ∑ v ∈ Q, β v`.
  let β : V → ℝ := fun v => βtilde v / α
  let ω : Finset V → ℝ := fun Q => w Q * ∑ v ∈ Q, β v
  refine ⟨β, fun v => div_pos (hβ_pos v) hα_pos, ?_, ?_, ?_⟩
  · intro u
    show 3 / (7 * (q : ℝ)) ≤ α * (βtilde u / α)
    rw [mul_div_cancel₀ _ hα_pos.ne']
    exact hβ_ge u
  · intro Q hQ
    apply mul_nonneg (hw.1 Q hQ)
    exact Finset.sum_nonneg fun v _ => div_nonneg (hβ_pos v).le hα_pos.le
  · intro u
    change ∑ Q ∈ (G.cliques q).filter (fun Q => u ∈ Q), ω Q = t u
    -- Link `α⁻¹ * ∑_{Q ⊇ {u, v}} w(Q) = Mtilde u v`.
    have hM_link : ∀ v : V,
        α⁻¹ * ∑ Q ∈ (G.cliques q).filter (fun Q => u ∈ Q ∧ v ∈ Q), w Q = Mtilde u v := by
      intro v
      by_cases huv : u = v
      · subst huv
        have hfilt : (G.cliques q).filter (fun Q => u ∈ Q ∧ u ∈ Q) =
            (G.cliques q).filter (fun Q => u ∈ Q) := by
          ext Q; simp
        rw [hfilt]
        have hsum := G.choose_mul_sum_cliques_vertex (by omega) hw u
        simp only [Mtilde, ite_true, α]
        have hdiv : ∑ Q ∈ (G.cliques q).filter (fun Q => u ∈ Q), w Q =
            (G.vertexDeg u : ℝ) / (Nat.choose (q - 1) (r - 1) : ℝ) := by
          rw [eq_div_iff hcq1_pos.ne', mul_comm]; exact hsum
        rw [hdiv]
        field_simp [hcn1_pos.ne', hcq1_pos.ne']
      · simp only [Mtilde, huv, ite_false, α, b]
        have hsum := G.choose_mul_sum_cliques_pair (by omega) hw huv
        have hdiv : ∑ Q ∈ (G.cliques q).filter (fun Q => u ∈ Q ∧ v ∈ Q), w Q =
            (G.pairDeg u v : ℝ) / (Nat.choose (q - 2) (r - 2) : ℝ) := by
          rw [eq_div_iff hcq2_pos.ne', mul_comm]; exact hsum
        rw [hdiv]
        -- Use exact binomial ratios `(r-1)*C(n-1,r-1) = (n-1)*C(n-2,r-2)` and
        -- `(r-1)*C(q-1,r-1) = (q-1)*C(q-2,r-2)`.
        have hbn : (r - 1) * Nat.choose (n - 1) (r - 1) = (n - 1) * Nat.choose (n - 2) (r - 2) := by
          have h := Nat.add_one_mul_choose_eq (n - 2) (r - 2)
          have h1 : n - 2 + 1 = n - 1 := by omega
          have h2 : r - 2 + 1 = r - 1 := by omega
          rw [h1, h2] at h
          linarith
        have hbq : (r - 1) * Nat.choose (q - 1) (r - 1) = (q - 1) * Nat.choose (q - 2) (r - 2) := by
          have h := Nat.add_one_mul_choose_eq (q - 2) (r - 2)
          have h1 : q - 2 + 1 = q - 1 := by omega
          have h2 : r - 2 + 1 = r - 1 := by omega
          rw [h1, h2] at h
          linarith
        have hbnR : ((r - 1 : ℕ) : ℝ) * (Nat.choose (n - 1) (r - 1) : ℝ) =
            ((n - 1 : ℕ) : ℝ) * (Nat.choose (n - 2) (r - 2) : ℝ) := by exact_mod_cast hbn
        have hbqR : ((r - 1 : ℕ) : ℝ) * (Nat.choose (q - 1) (r - 1) : ℝ) =
            ((q - 1 : ℕ) : ℝ) * (Nat.choose (q - 2) (r - 2) : ℝ) := by exact_mod_cast hbq
        have hr1 : ((r - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 0 < r - 1 by omega).ne'
        have hratio : (Nat.choose (q - 1) (r - 1) : ℝ) / (Nat.choose (n - 1) (r - 1) : ℝ) /
            (Nat.choose (q - 2) (r - 2) : ℝ) =
            ((q - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) / (Nat.choose (n - 2) (r - 2) : ℝ) := by
          field_simp [hcn1_pos.ne', hcn2_pos.ne', hcq1_pos.ne', hcq2_pos.ne', hn1_pos.ne']
          have hprod : ((r - 1 : ℕ) : ℝ) *
              ((Nat.choose (q - 1) (r - 1) : ℝ) * ((n - 1 : ℕ) : ℝ) *
                (Nat.choose (n - 2) (r - 2) : ℝ)) =
              ((r - 1 : ℕ) : ℝ) *
              ((Nat.choose (n - 1) (r - 1) : ℝ) * (Nat.choose (q - 2) (r - 2) : ℝ) *
                ((q - 1 : ℕ) : ℝ)) := by
            calc ((r - 1 : ℕ) : ℝ) * ((Nat.choose (q - 1) (r - 1) : ℝ) *
                    ((n - 1 : ℕ) : ℝ) * (Nat.choose (n - 2) (r - 2) : ℝ))
                = (((r - 1 : ℕ) : ℝ) * (Nat.choose (q - 1) (r - 1) : ℝ)) *
                    (((n - 1 : ℕ) : ℝ) * (Nat.choose (n - 2) (r - 2) : ℝ)) := by ring
              _ = (((q - 1 : ℕ) : ℝ) * (Nat.choose (q - 2) (r - 2) : ℝ)) *
                    (((r - 1 : ℕ) : ℝ) * (Nat.choose (n - 1) (r - 1) : ℝ)) := by rw [hbqR, ← hbnR]
              _ = ((r - 1 : ℕ) : ℝ) * ((Nat.choose (n - 1) (r - 1) : ℝ) *
                    (Nat.choose (q - 2) (r - 2) : ℝ) * ((q - 1 : ℕ) : ℝ)) := by ring
          exact mul_left_cancel₀ hr1 hprod
        calc ((Nat.choose (n - 1) (r - 1) : ℝ) / (Nat.choose (q - 1) (r - 1) : ℝ))⁻¹ *
              ((G.pairDeg u v : ℝ) / (Nat.choose (q - 2) (r - 2) : ℝ))
            = (G.pairDeg u v : ℝ) *
              ((Nat.choose (q - 1) (r - 1) : ℝ) / (Nat.choose (n - 1) (r - 1) : ℝ) /
                (Nat.choose (q - 2) (r - 2) : ℝ)) := by
                field_simp [hcn1_pos.ne', hcq1_pos.ne', hcq2_pos.ne']
          _ = (G.pairDeg u v : ℝ) *
              (((q - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) / (Nat.choose (n - 2) (r - 2) : ℝ)) := by
                rw [hratio]
          _ = ((q - 1 : ℕ) : ℝ) / ((n - 1 : ℕ) : ℝ) *
              ((G.pairDeg u v : ℝ) / (Nat.choose (n - 2) (r - 2) : ℝ)) := by ring
    -- Exchange summation order between cliques `Q ∋ u` and vertices `v ∈ Q`.
    calc ∑ Q ∈ (G.cliques q).filter (fun Q => u ∈ Q), ω Q
        = ∑ Q ∈ (G.cliques q).filter (fun Q => u ∈ Q),
            ∑ v : V, if v ∈ Q then w Q * β v else 0 := by
          apply Finset.sum_congr rfl
          intro Q _
          simp only [ω, Finset.mul_sum]
          rw [← Finset.sum_filter]
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext v; simp
      _ = ∑ v : V, ∑ Q ∈ (G.cliques q).filter (fun Q => u ∈ Q),
            if v ∈ Q then w Q * β v else 0 := Finset.sum_comm
      _ = ∑ v : V, (∑ Q ∈ (G.cliques q).filter (fun Q => u ∈ Q ∧ v ∈ Q), w Q) * β v := by
          apply Finset.sum_congr rfl
          intro v _
          rw [← Finset.sum_filter, ← Finset.sum_mul]
          congr 1
          apply Finset.sum_congr _ (fun _ _ => rfl)
          ext Q; simp [and_assoc]
      _ = ∑ v : V, (α⁻¹ * ∑ Q ∈ (G.cliques q).filter (fun Q => u ∈ Q ∧ v ∈ Q), w Q) * βtilde v := by
          apply Finset.sum_congr rfl
          intro v _
          simp only [β]
          ring
      _ = ∑ v : V, Mtilde u v * βtilde v := by
          apply Finset.sum_congr rfl
          intro v _
          rw [hM_link v]
      _ = t u := hM_eq u

/-- **Robust Neumann-Series Reduction Theorem (Existence Form).**
Immediate corollary of `weightedFracFactor_of_fracDecomp_explicit`. -/
theorem weightedFracFactor_of_fracDecomp (G : SimpleHypergraph V r) {q d : ℕ} {γ : ℝ}
    {w : Finset V → ℝ} {t : V → ℝ}
    (hr : 3 ≤ r) (hq : r < q) (hn : 10 * q ≤ Fintype.card V)
    (_hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / (10 * (q : ℝ)))
    (hmin : G.HasMinCodegree d)
    (hd : (1 - γ) * ((Fintype.card V - r + 1 : ℕ) : ℝ) ≤ (d : ℝ))
    (hw : G.IsFracDecomp q w)
    (ht : ∀ u : V, |t u - 1| ≤ 1 / (10 * (q : ℝ))) :
    ∃ ω : Finset V → ℝ, G.IsWeightedFracFactor q t ω := by
  rcases G.weightedFracFactor_of_fracDecomp_explicit hr hq hn _hγ0 hγ hmin hd hw ht with
    ⟨β, _, _, hω⟩
  exact ⟨fun Q => w Q * ∑ v ∈ Q, β v, hω⟩

/-- **Main Neumann-Series Reduction Theorem (Exact Uniform Fractional Clique Factor).**
For `r ≥ 3`, `q > r`, `n ≥ 10 q`, and `0 ≤ γ ≤ 1 / (10 q)`, every `n`-vertex simple `r`-graph `G`
with minimum `(r - 1)`-degree at least `(1 - γ)(n - r + 1)` that admits a fractional
`K_q^(r)`-decomposition admits an exact fractional `K_q^(r)`-factor `ω : K_q^(r)(G) → [0, 1]`. -/
theorem fracFactor_of_fracDecomp (G : SimpleHypergraph V r) {q d : ℕ} {γ : ℝ}
    {w : Finset V → ℝ}
    (hr : 3 ≤ r) (hq : r < q) (hn : 10 * q ≤ Fintype.card V)
    (_hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / (10 * (q : ℝ)))
    (hmin : G.HasMinCodegree d)
    (hd : (1 - γ) * ((Fintype.card V - r + 1 : ℕ) : ℝ) ≤ (d : ℝ))
    (hw : G.IsFracDecomp q w) :
    ∃ ω : Finset V → ℝ, G.IsFracFactor q ω := by
  rcases G.weightedFracFactor_of_fracDecomp hr hq hn _hγ0 hγ hmin hd hw (t := fun _ => 1)
    (fun _ => by simp) with ⟨ω, hω_nonneg, hω_sum⟩
  refine ⟨ω, ?_, hω_sum⟩
  intro Q hQ
  refine ⟨hω_nonneg Q hQ, ?_⟩
  have hQcard : Q.card = q := (mem_cliques.mp hQ).1
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
  rcases hQne with ⟨u, hu⟩
  have hle : ω Q ≤ ∑ Q' ∈ (G.cliques q).filter (fun Q' => u ∈ Q'), ω Q' :=
    Finset.single_le_sum (fun Q' hQ' => hω_nonneg Q' (Finset.mem_filter.mp hQ').1)
      (Finset.mem_filter.mpr ⟨hQ, hu⟩)
  linarith [hω_sum u]

/-- Corollary with standard `δ_{r-1}(G) ≥ (1 - γ) n` normalization. -/
theorem fracFactor_of_fracDecomp_norm_n (G : SimpleHypergraph V r) {q d : ℕ} {γ : ℝ}
    {w : Finset V → ℝ}
    (hr : 3 ≤ r) (hq : r < q) (hn : 10 * q ≤ Fintype.card V)
    (_hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / (10 * (q : ℝ)))
    (hmin : G.HasMinCodegree d)
    (hd : (1 - γ) * (Fintype.card V : ℝ) ≤ (d : ℝ))
    (hw : G.IsFracDecomp q w) :
    ∃ ω : Finset V → ℝ, G.IsFracFactor q ω := by
  have h1γ : 0 ≤ 1 - γ := by
    have hq_pos : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
    have : γ ≤ 1 / 10 := by
      calc γ ≤ 1 / (10 * (q : ℝ)) := hγ
        _ ≤ 1 / (10 * 1) := by gcongr
        _ = 1 / 10 := by norm_num
    linarith
  have hle_n : ((Fintype.card V - r + 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by
    exact_mod_cast (show Fintype.card V - r + 1 ≤ Fintype.card V by omega)
  exact G.fracFactor_of_fracDecomp hr hq hn _hγ0 hγ hmin
    (le_trans (mul_le_mul_of_nonneg_left hle_n h1γ) hd) hw

end SimpleHypergraph

end HypergraphHajnalSzemeredi
