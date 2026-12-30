/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LovaszVT.Basic
public import LovaszVT.Menger

public import Mathlib.Tactic.Conv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto

/-!
# Prong 1: Universal Constant-Free Longest-Cycle Law `3 · c(X)^5 ≥ 5 · n^3` (`Theorem 1A`)

Generated and checked by AI systems.

Formalizes completely from first principles over Mathlib `SimpleGraph`, with zero external
classification hypotheses:

1. **Lemma 1.1 (`transitive_hitting_sum`, `transitive_hitting_card_mul_ge`):**
   For vertex subsets `A, B` of a finite nonempty vertex-transitive simple graph `G`, orbit
   averaging gives `|V| · ∑ σ, |A ∩ σ(B)| = |Aut(G)| · |A| · |B|`, summing over automorphisms.
   For a fixed natural number `r`, if `|A ∩ σ(B)| ≥ r` for every automorphism `σ`, then
   `r · |V| ≤ |A| · |B|`.
2. **Lemma 1.2 (`vt_two_connected`, `vt_three_connected` — Watkins 1970):**
   Self-contained atom-partition proof that every finite connected vertex-transitive simple graph
   of valency `d ≥ 3` is `3`-vertex-connected (`κ(G) ≥ 3`).
3. **Lemma 1.3 (`no_path_between_same_endpoint_segments_oriented`, `no_two_paths_same_segment_oriented`,
   `two_longest_cycles_inter_ge_three`):**
   Direct two-cycle rerouting on longest simple cycles and proof that any two longest cycles
   `C₁, C₂` with `V(C₁) ≠ V(C₂)` in a `3`-connected graph satisfy `|V(C₁) ∩ V(C₂)| ≥ 3`.
4. **Lemma 1.4 (`exists_refined_separator_hit_ge_two`):**
   In a finite `3`-vertex-connected simple graph, suppose two longest cycles with distinct vertex
   sets minimize the intersection size `k` among all such pairs. Then `k ≥ 3` and a set of at
   most `sElem k` vertices meets every longest cycle in at least two vertices. The proof uses
   Menger's theorem after deleting the common vertices. The bounds are `sElem 3 = 9`,
   `sElem 4 = 18` and `sElem k = k(k+1)` for `k ≥ 5`.
5. **Theorem 1A (`theorem1A_universal_3c5_ge_5n3`, `theorem1A_unique_equality_1125`,
   `theorem1A_babai_crossover_64`, `theorem1A_devos_crossover_445`):**
   Proves unconditionally for EVERY finite connected vertex-transitive simple graph `G` on
   `n ≥ 3` vertices:
   $$3 \cdot c(G)^5 \ge 5 \cdot n^3 \quad \text{and} \quad c(G) \ge B_{\mathrm{new}}(n),$$
   together with the unique equality case `(k, n, t) = (5, 1125, 75)` of `3t^5 = 5n^3`
   among natural numbers `k ≥ 3` and `n, t ≥ 1` satisfying `kn ≤ t^2` and `2n ≤ sElem(k)t`
   (`3 · 75^5 = 5 · 1125^3`, not a graph witness) and exact crossovers for the finite-`n` envelopes
   compared in Lean against Babai's `⌈√(3n)⌉` bound at `n = 64` (`B_new` vs. Babai) and `n = 445`
   (`B_DeVos` vs. Babai).
-/

@[expose] public section

namespace LovaszVT

open Finset SimpleGraph

/-! ## Section 1: Lemma 1.1 — Transitive Hitting / Double-Counting -/

section Lemma11

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Finite type equivalence between graph automorphisms `G ≃g G` and adjacency-preserving
permutations of `V`. -/
def autSubtypeEquiv (G : SimpleGraph V) :
    (G ≃g G) ≃ {σ : Equiv.Perm V // ∀ u v : V, G.Adj (σ u) (σ v) ↔ G.Adj u v} where
  toFun σ := ⟨σ.toEquiv, fun _ _ => σ.map_adj_iff⟩
  invFun p := ⟨p.1, p.2 _ _⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Any finite simple graph has finitely many automorphisms. -/
@[instance_reducible]
noncomputable def instFintypeAut (G : SimpleGraph V) : Fintype (G ≃g G) := by
  classical
  have : Finite (G ≃g G) := Finite.of_equiv _ (autSubtypeEquiv G).symm
  exact Fintype.ofFinite _

/-- **Lemma 1.1 (Orbit-Averaging Identity):**
For any finite nonempty vertex-transitive simple graph `G` and subsets `A, B ⊆ V`,
$$|V| \cdot \sum_{\sigma \in \operatorname{Aut}(G)} |A \cap \sigma(B)| = |\operatorname{Aut}(G)| \cdot |A| \cdot |B|.$$ -/
theorem transitive_hitting_sum [Nonempty V] (hvt : IsVertexTransitive G) (A B : Finset V) :
    letI : Fintype (G ≃g G) := instFintypeAut G
    Fintype.card V * ∑ σ : G ≃g G, (A ∩ B.image σ).card =
      Fintype.card (G ≃g G) * A.card * B.card := by
  classical
  let : Fintype (G ≃g G) := instFintypeAut G
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let τ : V → (G ≃g G) := fun z => Classical.choose (hvt v₀ z)
  have hτ : ∀ z : V, τ z v₀ = z := fun z => Classical.choose_spec (hvt v₀ z)
  let stab : Finset (G ≃g G) := Finset.univ.filter (fun σ : G ≃g G => σ v₀ = v₀)
  -- For every `x, y : V`, the coset `{σ | σ x = y}` has the same cardinality as `stab`.
  have hcoset_card : ∀ x y : V,
      (Finset.univ.filter (fun σ : G ≃g G => σ x = y)).card = stab.card := by
    intro x y
    refine Finset.card_bij (fun σ _ => (τ x).trans (σ.trans (τ y).symm)) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and, RelIso.trans_apply]
      rw [hτ x, hσ]
      have hy : (τ y).symm y = v₀ := by
        have := (τ y).symm_apply_apply v₀
        rwa [hτ y] at this
      exact hy
    · intro σ₁ _ σ₂ _ heq
      ext v
      have hv := congrArg (fun ρ : G ≃g G => ρ ((τ x).symm v)) heq
      simp only [RelIso.trans_apply, RelIso.apply_symm_apply] at hv
      exact (τ y).symm.injective hv
    · intro ρ hρ
      simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      refine ⟨(τ x).symm.trans (ρ.trans (τ y)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, RelIso.trans_apply]
        have hx : (τ x).symm x = v₀ := by
          have := (τ x).symm_apply_apply v₀
          rwa [hτ x] at this
        rw [hx, hρ, hτ y]
      · ext v
        simp only [RelIso.trans_apply, RelIso.symm_apply_apply]
  -- Orbit-stabilizer count: `|Aut(G)| = |V| * |stab|`.
  have horb_stab : Fintype.card (G ≃g G) = Fintype.card V * stab.card := by
    have hpart : (Finset.univ : Finset (G ≃g G)).card =
        ∑ y : V, (Finset.univ.filter (fun σ : G ≃g G => σ v₀ = y)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext σ; simp
      · intro y₁ _ y₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro σ h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    rw [Finset.card_univ] at hpart
    rw [hpart]
    simp [hcoset_card]
  -- Double count `∑ σ, |A ∩ σ(B)| = |A| * |B| * |stab|`.
  have hsum : ∑ σ : G ≃g G, (A ∩ B.image σ).card = A.card * B.card * stab.card := by
    have hstep1 : ∀ σ : G ≃g G,
        (A ∩ B.image σ).card = ∑ x ∈ B, if σ x ∈ A then 1 else 0 := by
      intro σ
      have heq : A ∩ B.image σ = (B.filter (fun x => σ x ∈ A)).image σ := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨hyA, x, hxB, rfl⟩; exact ⟨x, ⟨hxB, hyA⟩, rfl⟩
        · rintro ⟨x, ⟨hxB, hxA⟩, rfl⟩; exact ⟨hxA, x, hxB, rfl⟩
      rw [heq, Finset.card_image_of_injective _ σ.injective, Finset.card_filter]
    simp_rw [hstep1]
    rw [Finset.sum_comm]
    have hinner : ∀ x : V,
        (∑ σ : G ≃g G, if σ x ∈ A then (1 : ℕ) else 0) = A.card * stab.card := by
      intro x
      have hsplit : ∀ σ : G ≃g G,
          (if σ x ∈ A then (1 : ℕ) else 0) = ∑ y ∈ A, if σ x = y then 1 else 0 := by
        intro σ
        by_cases h : σ x ∈ A
        · simp only [h, ↓reduceIte]
          rw [Finset.sum_eq_single (σ x)]
          · simp
          · intro y _ hy; simp [Ne.symm hy]
          · intro h'; exact absurd h h'
        · simp only [h, ↓reduceIte]
          symm
          apply Finset.sum_eq_zero
          intro y hy
          have hne : σ x ≠ y := fun heq => h (heq ▸ hy)
          simp [hne]
      simp_rw [hsplit]
      rw [Finset.sum_comm]
      have hcard_each : ∀ y ∈ A, (∑ σ : G ≃g G, if σ x = y then (1 : ℕ) else 0) = stab.card := by
        intro y _
        rw [← Finset.card_filter]
        exact hcoset_card x y
      rw [Finset.sum_congr rfl hcard_each]
      simp
    rw [Finset.sum_congr rfl (fun x _ => hinner x)]
    simp [mul_left_comm, mul_assoc]
  rw [hsum, horb_stab]
  ring

end Lemma11

/-- **Lemma 1.1 (Transitive Hitting Lower Bound):**
Let `A, B` be vertex subsets of a finite nonempty vertex-transitive simple graph `G` and `r` a
natural number. If `|A ∩ σ(B)| ≥ r` for every automorphism `σ`, then `r * |V| ≤ |A| * |B|`. -/
theorem transitive_hitting_card_mul_ge {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Nonempty V] (hvt : IsVertexTransitive G) (A B : Finset V) (r : ℕ)
    (hhit : ∀ σ : G ≃g G, r ≤ (A ∩ B.image σ).card) :
    r * Fintype.card V ≤ A.card * B.card := by
  classical
  let : Fintype (G ≃g G) := instFintypeAut G
  have hsum := transitive_hitting_sum hvt A B
  have hge : Fintype.card (G ≃g G) * r ≤ ∑ σ : G ≃g G, (A ∩ B.image σ).card := by
    calc Fintype.card (G ≃g G) * r
        = ∑ _σ : G ≃g G, r := by simp
      _ ≤ ∑ σ : G ≃g G, (A ∩ B.image σ).card := Finset.sum_le_sum (fun σ _ => hhit σ)
  have hmul : Fintype.card (G ≃g G) * (r * Fintype.card V) ≤
      Fintype.card (G ≃g G) * (A.card * B.card) := by
    calc Fintype.card (G ≃g G) * (r * Fintype.card V)
        = Fintype.card V * (Fintype.card (G ≃g G) * r) := by ring
      _ ≤ Fintype.card V * ∑ σ : G ≃g G, (A ∩ B.image σ).card :=
          Nat.mul_le_mul_left _ hge
      _ = Fintype.card (G ≃g G) * A.card * B.card := hsum
      _ = Fintype.card (G ≃g G) * (A.card * B.card) := by ring
  have haut_pos : 0 < Fintype.card (G ≃g G) :=
    Fintype.card_pos_iff.mpr ⟨RelIso.refl _⟩
  exact Nat.le_of_mul_le_mul_left hmul haut_pos

section Lemma11b

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- **Lemma 1.1 (Pigeonhole Existence Form):**
There exists `σ : G ≃g G` with `|A| * |B| ≤ |A ∩ σ(B)| * |V|`. -/
theorem exists_aut_inter_card_ge [Nonempty V] (hvt : IsVertexTransitive G) (A B : Finset V) :
    ∃ σ : G ≃g G, A.card * B.card ≤ (A ∩ B.image σ).card * Fintype.card V := by
  classical
  let : Fintype (G ≃g G) := instFintypeAut G
  by_contra hno
  push Not at hno
  have hsum := transitive_hitting_sum hvt A B
  have hlt : Fintype.card V * ∑ σ : G ≃g G, (A ∩ B.image σ).card <
      Fintype.card (G ≃g G) * A.card * B.card := by
    have hlt_each : ∀ σ : G ≃g G, (A ∩ B.image σ).card * Fintype.card V < A.card * B.card := hno
    have hne : (Finset.univ : Finset (G ≃g G)).Nonempty := ⟨RelIso.refl _, Finset.mem_univ _⟩
    have hsum_lt := Finset.sum_lt_sum_of_nonempty hne (fun σ _ => hlt_each σ)
    have hrew : ∑ σ : G ≃g G, (A ∩ B.image σ).card * Fintype.card V =
        Fintype.card V * ∑ σ : G ≃g G, (A ∩ B.image σ).card := by
      rw [← Finset.sum_mul, mul_comm]
    rw [hrew] at hsum_lt
    simpa [mul_assoc] using hsum_lt
  omega

end Lemma11b

/-! ## Section 2: Lemma 1.2 — Elementary `3`-Connectivity of Connected VT Graphs (`d ≥ 3`) -/

section Lemma12

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The external neighborhood `N_G(A)` of a vertex subset `A`: vertices outside `A` adjacent
to at least one vertex of `A`. -/
def extN (A : Finset V) : Finset V :=
  (Finset.univ \ A).filter (fun u => ∃ a ∈ A, G.Adj a u)

variable {G}

theorem mem_extN {A : Finset V} {u : V} :
    u ∈ extN G A ↔ u ∉ A ∧ ∃ a ∈ A, G.Adj a u := by
  simp [extN]

theorem extN_image_iso (σ : G ≃g G) (A : Finset V) :
    extN G (A.image σ) = (extN G A).image σ := by
  ext y
  simp only [mem_extN, Finset.mem_image]
  constructor
  · rintro ⟨hy, b, ⟨a, ha, rfl⟩, hadj⟩
    refine ⟨σ.symm y, ⟨?_, a, ha, ?_⟩, σ.apply_symm_apply y⟩
    · intro hmem; exact hy ⟨σ.symm y, hmem, σ.apply_symm_apply y⟩
    · have := σ.symm.map_adj_iff.mpr hadj
      simpa using this
  · rintro ⟨x, ⟨hxA, a, ha, hax⟩, rfl⟩
    refine ⟨?_, σ a, ⟨a, ha, rfl⟩, σ.map_adj_iff.mpr hax⟩
    rintro ⟨z, hz, heq⟩
    exact hxA (σ.injective heq ▸ hz)

/-- If `a ∈ A` and `b ∉ A ∪ extN G A`, then no walk in `G - extN G A` connects `a` to `b`. -/
theorem not_reachable_across_extN {A : Finset V} {a b : V}
    (ha : a ∈ A) (hb : b ∉ A) (hbN : b ∉ extN G A) :
    ¬ (G.induce ((extN G A : Set V)ᶜ)).Reachable
        ⟨a, fun h => (mem_extN.mp h).1 ha⟩
        ⟨b, hbN⟩ := by
  intro ⟨p⟩
  have hstay : ∀ {x y : {v : V // v ∉ (extN G A : Set V)}}
      (q : (G.induce ((extN G A : Set V)ᶜ)).Walk x y), x.1 ∈ A → y.1 ∈ A := by
    intro x y q
    induction q with
    | nil => exact id
    | @cons x y z hxy _ ih =>
      intro hxA
      apply ih
      by_contra hyA
      exact y.2 (mem_extN.mpr ⟨hyA, x.1, hxA, hxy⟩)
  exact hb (hstay p ha)

omit [Fintype V] [DecidableRel G.Adj] in
/-- Automorphisms preserve induced preconnectedness of vertex-cut complements. -/
theorem preconnected_induce_compl_image (σ : G ≃g G) {S : Finset V}
    (hpre : (G.induce (Sᶜ : Set V)).Preconnected) :
    (G.induce ((S.image σ : Set V)ᶜ)).Preconnected := by
  intro ⟨u, hu⟩ ⟨v, hv⟩
  have hu' : σ.symm u ∈ (Sᶜ : Set V) := by
    intro hmem; exact hu (Finset.mem_image.mpr ⟨σ.symm u, hmem, σ.apply_symm_apply u⟩)
  have hv' : σ.symm v ∈ (Sᶜ : Set V) := by
    intro hmem; exact hv (Finset.mem_image.mpr ⟨σ.symm v, hmem, σ.apply_symm_apply v⟩)
  obtain ⟨p⟩ := hpre ⟨σ.symm u, hu'⟩ ⟨σ.symm v, hv'⟩
  let f : G.induce (Sᶜ : Set V) →g G.induce ((S.image σ : Set V)ᶜ) :=
    { toFun := fun x => ⟨σ x.1, by
        intro hmem
        rw [Finset.mem_coe, Finset.mem_image] at hmem
        obtain ⟨z, hz, hzeq⟩ := hmem
        exact x.2 (σ.injective hzeq ▸ hz)⟩
      map_rel' := fun h => σ.map_adj_iff.mpr h }
  refine ⟨(p.map f).copy ?_ ?_⟩
  · exact Subtype.ext (σ.apply_symm_apply u)
  · exact Subtype.ext (σ.apply_symm_apply v)

omit [DecidableRel G.Adj] in
/-- Every finite connected vertex-transitive graph on `n ≥ 3` vertices is `2`-vertex-connected. -/
theorem vt_two_connected (hconn : G.Connected) (hvt : IsVertexTransitive G)
    (hn : 3 ≤ Fintype.card V) : IsKVertexConnected G 2 := by
  refine ⟨by omega, ?_⟩
  intro S hS
  have h01 : S.card = 0 ∨ S.card = 1 := by omega
  rcases h01 with h0 | h1
  · have hSe : S = ∅ := Finset.card_eq_zero.mp h0
    subst hSe
    intro ⟨u, _⟩ ⟨v, _⟩
    obtain ⟨p⟩ := hconn u v
    let f : G →g G.induce ((∅ : Finset V)ᶜ : Set V) :=
      { toFun := fun x => ⟨x, by simp⟩, map_rel' := id }
    exact ⟨p.map f⟩
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
    obtain ⟨v₀, hv₀⟩ := hconn.exists_preconnected_induce_compl_singleton_of_finite
    obtain ⟨σ, hσ⟩ := hvt v₀ v
    have hpre0 : (G.induce (({v₀} : Finset V)ᶜ : Set V)).Preconnected := by
      rw [Finset.coe_singleton]
      exact hv₀
    have himg : ({v₀} : Finset V).image σ = {v} := by simp [hσ]
    rw [← himg]
    exact preconnected_induce_compl_image σ hpre0

end Lemma12

/-- **Lemma 1.2 (Watkins 1970, Elementary Atom-Partition Proof):**
Every finite connected vertex-transitive simple graph `G` of valency `d ≥ 3` is
`3`-vertex-connected (`κ(G) ≥ 3`). -/
theorem vt_three_connected {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hvt : IsVertexTransitive G)
    (hdeg : ∀ v : V, 3 ≤ G.degree v) : IsKVertexConnected G 3 := by
  classical
  have : Nonempty V := hconn.nonempty
  have hn4 : 4 ≤ Fintype.card V := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have h3 : 3 ≤ (G.neighborFinset v₀).card := hdeg v₀
    have hvnot : v₀ ∉ G.neighborFinset v₀ := by simp [mem_neighborFinset]
    have h4 : 4 ≤ (insert v₀ (G.neighborFinset v₀)).card := by
      rw [Finset.card_insert_of_notMem hvnot]; omega
    exact h4.trans (Finset.card_le_univ _)
  have h2conn : IsKVertexConnected G 2 := vt_two_connected hconn hvt (by omega)
  -- Helper: any nonempty `A` with `univ \ (A ∪ extN G A)` nonempty satisfies `2 ≤ (extN G A).card`.
  have hextN_ge2 : ∀ A : Finset V, A.Nonempty → (Finset.univ \ (A ∪ extN G A)).Nonempty →
      2 ≤ (extN G A).card := by
    intro A ⟨a, ha⟩ ⟨b, hb⟩
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hb
    by_contra hlt
    have hpre := h2conn.2 (extN G A) (by omega)
    exact not_reachable_across_extN ha hb.1 hb.2 (hpre _ _)
  refine ⟨by omega, ?_⟩
  intro S₀ hS₀
  by_cases hlt2 : S₀.card < 2
  · exact h2conn.2 S₀ hlt2
  · have hS₀_card : S₀.card = 2 := by omega
    by_contra hnot_pre
    -- Define `2`-fragments: nonempty `A` with nonempty exterior `B = univ \ (A ∪ extN G A)` and `|extN G A| = 2`.
    let IsTwoFrag : Finset V → Prop := fun A =>
      A.Nonempty ∧ (Finset.univ \ (A ∪ extN G A)).Nonempty ∧ (extN G A).card = 2
    -- Show a `2`-fragment exists from the disconnecting `2`-cut `S₀`.
    have hex_frag : ∃ A : Finset V, IsTwoFrag A := by
      have hnot_all : ∃ u v : {x : V // x ∉ (S₀ : Set V)}, ¬ (G.induce (S₀ᶜ : Set V)).Reachable u v := by
        simpa [SimpleGraph.Preconnected] using hnot_pre
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, hnot_reach⟩ := hnot_all
      let A : Finset V := (Finset.univ \ S₀).filter (fun w =>
        ∃ hw : w ∉ (S₀ : Set V), (G.induce (S₀ᶜ : Set V)).Reachable ⟨u, hu⟩ ⟨w, hw⟩)
      have huA : u ∈ A := by
        simp only [A, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        exact ⟨hu, hu, Reachable.refl _⟩
      have hvA : v ∉ A := by
        simp only [A, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        rintro ⟨_, _, hreach⟩
        exact hnot_reach hreach
      have hext_sub : extN G A ⊆ S₀ := by
        intro w hw
        obtain ⟨hwA, a, haA, haw⟩ := mem_extN.mp hw
        by_contra hwS
        simp only [A, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and] at haA
        obtain ⟨haS, _, hreach_a⟩ := haA
        have hreach_w : (G.induce (S₀ᶜ : Set V)).Reachable ⟨u, hu⟩ ⟨w, hwS⟩ :=
          hreach_a.trans (SimpleGraph.Adj.reachable haw)
        exact hwA (by
          simp only [A, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact ⟨hwS, hwS, hreach_w⟩)
      have hvB : v ∈ Finset.univ \ (A ∪ extN G A) := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
        exact ⟨hvA, fun h => hv (hext_sub h)⟩
      have hle2 : (extN G A).card ≤ 2 := (Finset.card_le_card hext_sub).trans hS₀_card.le
      have hge2 : 2 ≤ (extN G A).card := hextN_ge2 A ⟨u, huA⟩ ⟨v, hvB⟩
      exact ⟨A, ⟨u, huA⟩, ⟨v, hvB⟩, le_antisymm hle2 hge2⟩
    -- Choose an atom `A₀` minimizing `A.card` among all `2`-fragments.
    let frags : Finset (Finset V) := Finset.univ.filter IsTwoFrag
    have hfrags_ne : frags.Nonempty := by
      obtain ⟨A, hA⟩ := hex_frag
      exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩⟩
    obtain ⟨A₀, hA₀_mem, hA₀_min⟩ := Finset.exists_min_image frags Finset.card hfrags_ne
    let m := A₀.card
    let IsAtom : Finset V → Prop := fun A => IsTwoFrag A ∧ A.card = m
    have hmin : ∀ A : Finset V, IsTwoFrag A → m ≤ A.card :=
      fun A hA => hA₀_min A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA⟩)
    -- Every atom has `2 ≤ |A|`, `m ≤ |B|`, and `G[A]` preconnected.
    have hatom_ge2 : ∀ A, IsAtom A → 2 ≤ A.card := by
      intro A ⟨⟨hAne, _, hN2⟩, _⟩
      by_contra hlt
      have h1 : A.card = 1 := by have := Finset.card_pos.mpr hAne; omega
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
      have heq : extN G ({x} : Finset V) = G.neighborFinset x := by
        ext u
        simp only [mem_extN, Finset.mem_singleton, mem_neighborFinset]
        exact ⟨fun ⟨_, _, rfl, hadj⟩ => hadj, fun hadj => ⟨hadj.ne.symm, x, rfl, hadj⟩⟩
      have h3 := hdeg x
      rw [SimpleGraph.degree, ← heq, hN2] at h3
      omega
    have hatom_B_ge : ∀ A, IsAtom A → m ≤ (Finset.univ \ (A ∪ extN G A)).card := by
      intro A ⟨⟨hAne, hBne, hN2⟩, _⟩
      set B := Finset.univ \ (A ∪ extN G A)
      have hNB_sub : extN G B ⊆ extN G A := by
        intro u hu
        obtain ⟨huB, b, hbB, hbu⟩ := mem_extN.mp hu
        simp only [B, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hbB
        by_contra huN
        have huA : u ∈ A := by
          by_contra huA
          exact huB (by simp [B, huA, huN])
        exact hbB.2 (mem_extN.mpr ⟨hbB.1, u, huA, hbu.symm⟩)
      have hA_sub : A ⊆ Finset.univ \ (B ∪ extN G B) := by
        intro a ha
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
        refine ⟨by simp [B, ha], fun h => (mem_extN.mp (hNB_sub h)).1 ha⟩
      have hBfrag : IsTwoFrag B := by
        refine ⟨hBne, hAne.mono hA_sub, ?_⟩
        exact le_antisymm ((Finset.card_le_card hNB_sub).trans hN2.le)
          (hextN_ge2 B hBne (hAne.mono hA_sub))
      exact hmin B hBfrag
    have hatom_preconn : ∀ A, IsAtom A → (G.induce (A : Set V)).Preconnected := by
      intro A ⟨⟨_, hBne, hN2⟩, hAm⟩
      by_contra hnot
      have hnot_all : ∃ u v : {x : V // x ∈ (A : Set V)}, ¬ (G.induce (A : Set V)).Reachable u v := by
        simpa [SimpleGraph.Preconnected] using hnot
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, hnot_reach⟩ := hnot_all
      let A₁ : Finset V := A.filter (fun w => ∃ hw : w ∈ (A : Set V), (G.induce (A : Set V)).Reachable ⟨u, hu⟩ ⟨w, hw⟩)
      have huA₁ : u ∈ A₁ := Finset.mem_filter.mpr ⟨hu, hu, Reachable.refl _⟩
      have hvA₁ : v ∉ A₁ := fun h => hnot_reach (Finset.mem_filter.mp h).2.choose_spec
      have hA₁_ssub : A₁ ⊂ A := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _, fun h => hvA₁ (h ▸ hv)⟩
      have hNA₁_sub : extN G A₁ ⊆ extN G A := by
        intro w hw
        obtain ⟨hwA₁, a, haA₁, haw⟩ := mem_extN.mp hw
        have haA : a ∈ A := (Finset.mem_filter.mp haA₁).1
        refine mem_extN.mpr ⟨?_, a, haA, haw⟩
        intro hwA
        have hreach_a := (Finset.mem_filter.mp haA₁).2.choose_spec
        exact hwA₁ (Finset.mem_filter.mpr ⟨hwA, hwA, hreach_a.trans (SimpleGraph.Adj.reachable haw)⟩)
      have hB_sub : Finset.univ \ (A ∪ extN G A) ⊆ Finset.univ \ (A₁ ∪ extN G A₁) := by
        intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hx ⊢
        exact ⟨fun h => hx.1 (hA₁_ssub.1 h), fun h => hx.2 (hNA₁_sub h)⟩
      have hA₁_frag : IsTwoFrag A₁ := ⟨⟨u, huA₁⟩, hBne.mono hB_sub,
        le_antisymm ((Finset.card_le_card hNA₁_sub).trans hN2.le) (hextN_ge2 A₁ ⟨u, huA₁⟩ (hBne.mono hB_sub))⟩
      have hle := hmin A₁ hA₁_frag
      have hlt := Finset.card_lt_card hA₁_ssub
      omega
    -- Automorphism invariance of atoms.
    have hatom_image : ∀ (σ : G ≃g G) A, IsAtom A → IsAtom (A.image σ) := by
      intro σ A ⟨⟨hAne, hBne, hN2⟩, hAm⟩
      refine ⟨⟨hAne.image σ, ?_, ?_⟩, ?_⟩
      · obtain ⟨b, hb⟩ := hBne
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hb
        refine ⟨σ b, ?_⟩
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or,
          extN_image_iso, Finset.mem_image]
        exact ⟨fun ⟨a, ha, heq⟩ => hb.1 (σ.injective heq ▸ ha),
               fun ⟨s, hs, heq⟩ => hb.2 (σ.injective heq ▸ hs)⟩
      · rw [extN_image_iso, Finset.card_image_of_injective _ σ.injective, hN2]
      · rw [Finset.card_image_of_injective _ σ.injective, hAm]
    -- Distinct atoms are pairwise disjoint!
    have hatom_disj : ∀ A A', IsAtom A → IsAtom A' → A ≠ A' → Disjoint A A' := by
      intro A A' hA hA' hne
      rw [Finset.disjoint_left]
      intro x hxA hxA'
      set S := extN G A
      set S' := extN G A'
      set B := Finset.univ \ (A ∪ S)
      set B' := Finset.univ \ (A' ∪ S')
      have hAA'_ne : (A ∩ A').Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hxA, hxA'⟩⟩
      have hAA'_lt : (A ∩ A').card < m := by
        have hssub : A ∩ A' ⊂ A := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.inter_subset_left, fun heq => hne ?_⟩
          have hsub : A ⊆ A' := heq ▸ Finset.inter_subset_right
          exact Finset.eq_of_subset_of_card_le hsub (by rw [hA.2, hA'.2])
        rw [← hA.2]
        exact Finset.card_lt_card hssub
      -- Partition `V = A ⊔ S ⊔ B` (and `A' ⊔ S' ⊔ B'`).
      have hAS_disj : Disjoint A S :=
        Finset.disjoint_left.mpr (fun z hzA hzS => (mem_extN.mp hzS).1 hzA)
      have hAS'_disj : Disjoint A' S' :=
        Finset.disjoint_left.mpr (fun z hzA hzS => (mem_extN.mp hzS).1 hzA)
      by_cases hBB' : (B ∩ B').Nonempty
      · -- Subcase 1: `B ∩ B'` is nonempty.
        let U := (S ∩ A') ∪ (S ∩ S') ∪ (A ∩ S')
        let W := (S ∩ B') ∪ (S ∩ S') ∪ (B ∩ S')
        have hNU_sub : extN G (A ∩ A') ⊆ U := by
          intro u hu
          obtain ⟨huAA', a, haAA', hau⟩ := mem_extN.mp hu
          rw [Finset.mem_inter] at haAA' huAA'
          by_cases huA : u ∈ A
          · have huA' : u ∉ A' := fun h => huAA' ⟨huA, h⟩
            have huS' : u ∈ S' := mem_extN.mpr ⟨huA', a, haAA'.2, hau⟩
            simp [U, huA, huS']
          · have huS : u ∈ S := mem_extN.mpr ⟨huA, a, haAA'.1, hau⟩
            by_cases huA' : u ∈ A'
            · simp [U, huS, huA']
            · have huS' : u ∈ S' := mem_extN.mpr ⟨huA', a, haAA'.2, hau⟩
              simp [U, huS, huS']
        have hNW_sub : extN G (B ∩ B') ⊆ W := by
          intro u hu
          obtain ⟨huBB', b, hbBB', hbu⟩ := mem_extN.mp hu
          rw [Finset.mem_inter] at hbBB' huBB'
          have hb_outA : b ∉ A ∧ b ∉ S := by
            have := hbBB'.1
            simp only [B, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at this
            exact this
          have hb_outA' : b ∉ A' ∧ b ∉ S' := by
            have := hbBB'.2
            simp only [B', Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at this
            exact this
          have hu_notA : u ∉ A := fun huA => hb_outA.2 (mem_extN.mpr ⟨hb_outA.1, u, huA, hbu.symm⟩)
          have hu_notA' : u ∉ A' := fun huA' => hb_outA'.2 (mem_extN.mpr ⟨hb_outA'.1, u, huA', hbu.symm⟩)
          by_cases huB : u ∈ B
          · have huB' : u ∉ B' := fun h => huBB' ⟨huB, h⟩
            have huS' : u ∈ S' := by
              by_contra huS'
              exact huB' (by simp [B', hu_notA', huS'])
            simp [W, huB, huS']
          · have huS : u ∈ S := by
              by_contra huS
              exact huB (by simp [B, hu_notA, huS])
            by_cases huB' : u ∈ B'
            · simp [W, huS, huB']
            · have huS' : u ∈ S' := by
                by_contra huS'
                exact huB' (by simp [B', hu_notA', huS'])
              simp [W, huS, huS']
        -- Bound `|U| + |W| ≤ |S| + |S'| = 4` by splitting `S` and `S'` into disjoint parts.
        have hS_split : (S ∩ A').card + (S ∩ S').card + (S ∩ B').card = S.card := by
          have h1 : Disjoint (S ∩ A') (S ∩ S') := Finset.disjoint_left.mpr (fun z h1 h2 =>
            Finset.disjoint_left.mp hAS'_disj (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2)
          have h2 : Disjoint ((S ∩ A') ∪ (S ∩ S')) (S ∩ B') := Finset.disjoint_left.mpr (fun z h1 h2 => by
            have hzB' := (Finset.mem_inter.mp h2).2
            simp only [B', Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hzB'
            simp only [Finset.mem_union, Finset.mem_inter] at h1
            rcases h1 with ⟨_, h⟩ | ⟨_, h⟩
            · exact hzB'.1 h
            · exact hzB'.2 h)
          have hunion : (S ∩ A') ∪ (S ∩ S') ∪ (S ∩ B') = S := by
            ext z
            simp only [Finset.mem_union, Finset.mem_inter, B', Finset.mem_sdiff, Finset.mem_univ,
              true_and, not_or]
            tauto
          conv_rhs => rw [← hunion]
          rw [Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1]
        have hS'_split : (A ∩ S').card + (S ∩ S').card + (B ∩ S').card = S'.card := by
          have h1 : Disjoint (A ∩ S') (S ∩ S') := Finset.disjoint_left.mpr (fun z h1 h2 =>
            Finset.disjoint_left.mp hAS_disj (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1)
          have h2 : Disjoint ((A ∩ S') ∪ (S ∩ S')) (B ∩ S') := Finset.disjoint_left.mpr (fun z h1 h2 => by
            have hzB := (Finset.mem_inter.mp h2).1
            simp only [B, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hzB
            simp only [Finset.mem_union, Finset.mem_inter] at h1
            rcases h1 with ⟨h, _⟩ | ⟨h, _⟩
            · exact hzB.1 h
            · exact hzB.2 h)
          have hunion : (A ∩ S') ∪ (S ∩ S') ∪ (B ∩ S') = S' := by
            ext z
            simp only [Finset.mem_union, Finset.mem_inter, B, Finset.mem_sdiff, Finset.mem_univ,
              true_and, not_or]
            tauto
          conv_rhs => rw [← hunion]
          rw [Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1]
        have hUW_le : U.card + W.card ≤ 4 := by
          have hU_le : U.card ≤ (S ∩ A').card + (S ∩ S').card + (A ∩ S').card := by
            calc U.card ≤ ((S ∩ A') ∪ (S ∩ S')).card + (A ∩ S').card := Finset.card_union_le _ _
              _ ≤ (S ∩ A').card + (S ∩ S').card + (A ∩ S').card := Nat.add_le_add_right (Finset.card_union_le _ _) _
          have hW_le : W.card ≤ (S ∩ B').card + (S ∩ S').card + (B ∩ S').card := by
            calc W.card ≤ ((S ∩ B') ∪ (S ∩ S')).card + (B ∩ S').card := Finset.card_union_le _ _
              _ ≤ (S ∩ B').card + (S ∩ S').card + (B ∩ S').card := Nat.add_le_add_right (Finset.card_union_le _ _) _
          have hS2 : S.card = 2 := hA.1.2.2
          have hS'2 : S'.card = 2 := hA'.1.2.2
          omega
        -- `B ∩ B'` lies outside `(A ∩ A') ∪ U`, and `A ∩ A'` lies outside `(B ∩ B') ∪ W`.
        have hBB'_out : B ∩ B' ⊆ Finset.univ \ (A ∩ A' ∪ extN G (A ∩ A')) := by
          intro z hz
          rw [Finset.mem_inter] at hz
          simp only [B, B', Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at hz ⊢
          refine ⟨fun h => hz.1.1 (Finset.mem_inter.mp h).1, fun h => ?_⟩
          have hzU := hNU_sub h
          simp only [U, Finset.mem_union, Finset.mem_inter] at hzU
          rcases hzU with (⟨h1, _⟩ | ⟨h1, _⟩) | ⟨_, h2⟩
          · exact hz.1.2 h1
          · exact hz.1.2 h1
          · exact hz.2.2 h2
        have hAA'_out : A ∩ A' ⊆ Finset.univ \ (B ∩ B' ∪ extN G (B ∩ B')) := by
          intro z hz
          rw [Finset.mem_inter] at hz
          simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or]
          refine ⟨fun h => by
            have h1 := (Finset.mem_inter.mp h).1
            simp only [B, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, not_or] at h1
            exact h1.1 hz.1, fun h => ?_⟩
          have hzW := hNW_sub h
          simp only [W, Finset.mem_union, Finset.mem_inter] at hzW
          rcases hzW with (⟨h1, _⟩ | ⟨h1, _⟩) | ⟨_, h2⟩
          · exact Finset.disjoint_left.mp hAS_disj hz.1 h1
          · exact Finset.disjoint_left.mp hAS_disj hz.1 h1
          · exact Finset.disjoint_left.mp hAS'_disj hz.2 h2
        have hU_ge2 : 2 ≤ (extN G (A ∩ A')).card := hextN_ge2 (A ∩ A') hAA'_ne (hBB'.mono hBB'_out)
        have hW_ge2 : 2 ≤ (extN G (B ∩ B')).card := hextN_ge2 (B ∩ B') hBB' (hAA'_ne.mono hAA'_out)
        have hNU_le : (extN G (A ∩ A')).card ≤ U.card := Finset.card_le_card hNU_sub
        have hNW_le : (extN G (B ∩ B')).card ≤ W.card := Finset.card_le_card hNW_sub
        have hNU_eq2 : (extN G (A ∩ A')).card = 2 := by omega
        have hfrag : IsTwoFrag (A ∩ A') := ⟨hAA'_ne, hBB'.mono hBB'_out, hNU_eq2⟩
        have hge_m := hmin (A ∩ A') hfrag
        omega
      · -- Subcase 2: `B ∩ B' = ∅`, so `(A ∪ S) ∪ (A' ∪ S') = univ`.
        rw [Finset.not_nonempty_iff_eq_empty] at hBB'
        have hunion_univ : (A ∪ S) ∪ (A' ∪ S') = Finset.univ := by
          ext z
          simp only [Finset.mem_union, Finset.mem_univ, iff_true]
          by_contra h
          push Not at h
          have hz : z ∈ B ∩ B' := by
            simp [B, B', h.1.1, h.1.2, h.2.1, h.2.2]
          rw [hBB'] at hz
          exact Finset.notMem_empty _ hz
        have hAS_card : (A ∪ S).card = m + 2 := by
          rw [Finset.card_union_of_disjoint hAS_disj, hA.2, hA.1.2.2]
        have hAS'_card : (A' ∪ S').card = m + 2 := by
          rw [Finset.card_union_of_disjoint hAS'_disj, hA'.2, hA'.1.2.2]
        have hn_ge : 2 * m + 2 ≤ Fintype.card V := by
          have hB_ge : m ≤ B.card := hatom_B_ge A hA
          have hcardB : B.card = Fintype.card V - (A ∪ S).card := by
            simp only [B, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
          have hle := Finset.card_le_univ (A ∪ S)
          omega
        have hinter_le2 : ((A ∪ S) ∩ (A' ∪ S')).card ≤ 2 := by
          have hie := Finset.card_union_add_card_inter (A ∪ S) (A' ∪ S')
          rw [hunion_univ, Finset.card_univ, hAS_card, hAS'_card] at hie
          omega
        have hAA'_le2 : (A ∩ A').card ≤ 2 :=
          (Finset.card_le_card (Finset.inter_subset_inter Finset.subset_union_left Finset.subset_union_left)).trans hinter_le2
        have h12 : (A ∩ A').card = 1 ∨ (A ∩ A').card = 2 := by
          have := Finset.card_pos.mpr hAA'_ne; omega
        rcases h12 with h1 | h2
        · -- `|A ∩ A'| = 1`, so `A ∩ A' = {x}`. By connectedness and `|A|, |A'| ≥ 2`, `x` has
          -- neighbors `y ∈ A' ∩ S` and `z ∈ A ∩ S'`, giving `3` distinct elements in `(A ∪ S) ∩ (A' ∪ S')`!
          have hAA'_eq : A ∩ A' = {x} := by
            obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
            have : x ∈ ({w} : Finset V) := hw ▸ Finset.mem_inter.mpr ⟨hxA, hxA'⟩
            rw [← Finset.mem_singleton.mp this] at hw; exact hw
          -- Find neighbor `y ∈ A' \ {x}` of `x` (which must lie in `S`).
          have hex_y : ∃ y ∈ A', y ∉ A ∧ G.Adj x y := by
            have hge2 := hatom_ge2 A' hA'
            have hex_other : ∃ w ∈ A', w ≠ x := by
              have hlt : ({x} : Finset V).card < A'.card := by simp; omega
              obtain ⟨w, hwA', hwx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
              exact ⟨w, hwA', by simpa using hwx⟩
            obtain ⟨w, hwA', hwx⟩ := hex_other
            obtain ⟨p⟩ := hatom_preconn A' hA' ⟨x, hxA'⟩ ⟨w, hwA'⟩
            cases p with
            | nil => exact absurd rfl hwx
            | @cons _ y _ hxy _ =>
              have hyA : y.1 ∉ A := by
                intro h
                have : y.1 ∈ A ∩ A' := Finset.mem_inter.mpr ⟨h, y.2⟩
                rw [hAA'_eq, Finset.mem_singleton] at this
                exact hxy.ne (Subtype.ext this.symm)
              exact ⟨y.1, y.2, hyA, hxy⟩
          -- Symmetrically, find neighbor `z ∈ A \ A'` of `x` (which must lie in `S'`).
          have hex_z : ∃ z ∈ A, z ∉ A' ∧ G.Adj x z := by
            have hge2 := hatom_ge2 A hA
            have hex_other : ∃ w ∈ A, w ≠ x := by
              have hlt : ({x} : Finset V).card < A.card := by simp; omega
              obtain ⟨w, hwA, hwx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
              exact ⟨w, hwA, by simpa using hwx⟩
            obtain ⟨w, hwA, hwx⟩ := hex_other
            obtain ⟨p⟩ := hatom_preconn A hA ⟨x, hxA⟩ ⟨w, hwA⟩
            cases p with
            | nil => exact absurd rfl hwx
            | @cons _ z _ hxz _ =>
              have hzA' : z.1 ∉ A' := by
                intro h
                have : z.1 ∈ A ∩ A' := Finset.mem_inter.mpr ⟨z.2, h⟩
                rw [hAA'_eq, Finset.mem_singleton] at this
                exact hxz.ne (Subtype.ext this.symm)
              exact ⟨z.1, z.2, hzA', hxz⟩
          obtain ⟨y, hyA', hyA, hxy⟩ := hex_y
          obtain ⟨z, hzA, hzA', hxz⟩ := hex_z
          have hyS : y ∈ S := mem_extN.mpr ⟨hyA, x, hxA, hxy⟩
          have hzS' : z ∈ S' := mem_extN.mpr ⟨hzA', x, hxA', hxz⟩
          have hsub3 : ({x, y, z} : Finset V) ⊆ (A ∪ S) ∩ (A' ∪ S') := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hxA, Finset.mem_union_left _ hxA'⟩
            · exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hyS, Finset.mem_union_left _ hyA'⟩
            · exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hzA, Finset.mem_union_right _ hzS'⟩
          have hxy_ne : x ≠ y := hxy.ne
          have hxz_ne : x ≠ z := hxz.ne
          have hyz_ne : y ≠ z := fun heq => hyA (heq ▸ hzA)
          have hcard3 : ({x, y, z} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hxy_ne, hxz_ne]), Finset.card_pair hyz_ne]
          have h3le := Finset.card_le_card hsub3
          omega
        · -- `|A ∩ A'| = 2`: then `(A ∪ S) ∩ (A' ∪ S') = A ∩ A'`, so `A' ∩ S = ∅`, forcing `A' ⊆ A`!
          have heq_inter : A ∩ A' = (A ∪ S) ∩ (A' ∪ S') :=
            Finset.eq_of_subset_of_card_le
              (Finset.inter_subset_inter Finset.subset_union_left Finset.subset_union_left)
              (by omega)
          have hA'_sub_A : A' ⊆ A := by
            intro y hyA'
            obtain ⟨p⟩ := hatom_preconn A' hA' ⟨x, hxA'⟩ ⟨y, hyA'⟩
            have hstay : ∀ {u v : {w : V // w ∈ (A' : Set V)}}
                (q : (G.induce (A' : Set V)).Walk u v), u.1 ∈ A → v.1 ∈ A := by
              intro u v q
              induction q with
              | nil => exact id
              | @cons u v w huv _ ih =>
                intro huA
                apply ih
                by_contra hvA
                have hvS : v.1 ∈ S := mem_extN.mpr ⟨hvA, u.1, huA, huv⟩
                have hv_in : v.1 ∈ (A ∪ S) ∩ (A' ∪ S') :=
                  Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hvS, Finset.mem_union_left _ v.2⟩
                rw [← heq_inter] at hv_in
                exact hvA (Finset.mem_inter.mp hv_in).1
            exact hstay p hxA
          exact hne (Finset.eq_of_subset_of_card_le hA'_sub_A (by rw [hA.2, hA'.2])).symm
    -- Now the atoms partition `V`! For each `v : V`, define the unique atom `atomOf v`.
    have hex_atom : ∀ v : V, ∃ A : Finset V, IsAtom A ∧ v ∈ A := by
      intro v
      have hA₀_atom : IsAtom A₀ := ⟨(Finset.mem_filter.mp hA₀_mem).2, rfl⟩
      obtain ⟨a₀, ha₀⟩ := hA₀_atom.1.1
      obtain ⟨σ, hσ⟩ := hvt a₀ v
      exact ⟨A₀.image σ, hatom_image σ A₀ hA₀_atom, Finset.mem_image.mpr ⟨a₀, ha₀, hσ⟩⟩
    let atomOf : V → Finset V := fun v => Classical.choose (hex_atom v)
    have hatomOf : ∀ v : V, IsAtom (atomOf v) ∧ v ∈ atomOf v :=
      fun v => Classical.choose_spec (hex_atom v)
    have hatom_unique : ∀ v A, IsAtom A → v ∈ A → A = atomOf v := by
      intro v A hA hvA
      by_contra hne
      exact Finset.disjoint_left.mp (hatom_disj A (atomOf v) hA (hatomOf v).1 hne) hvA (hatomOf v).2
    have hatom_image_eq : ∀ (σ : G ≃g G) v, (atomOf v).image σ = atomOf (σ v) := by
      intro σ v
      exact hatom_unique (σ v) ((atomOf v).image σ) (hatom_image σ (atomOf v) (hatomOf v).1)
        (Finset.mem_image_of_mem σ (hatomOf v).2)
    -- Every atom `A` has `extN G A` meeting TWO distinct atoms!
    have hextN_two_atoms : ∀ v : V, ∃ s₁ s₂ : V,
        extN G (atomOf v) = {s₁, s₂} ∧ atomOf s₁ ≠ atomOf s₂ := by
      intro v
      obtain ⟨s₁, s₂, hs12, hset⟩ := Finset.card_eq_two.mp (hatomOf v).1.1.2.2
      refine ⟨s₁, s₂, hset, ?_⟩
      intro hsame
      -- If `extN G (atomOf v) ⊆ atomOf s₁`, then by VT every atom `X` has `extN G X` contained in
      -- a single atom, so `atomOf v ∪ atomOf s₁` has NO external neighbors, contradicting connectedness!
      have hall_single : ∀ u : V, ∃ A' : Finset V, IsAtom A' ∧ extN G (atomOf u) ⊆ A' := by
        intro u
        obtain ⟨σ, hσ⟩ := hvt v u
        refine ⟨(atomOf s₁).image σ, hatom_image σ _ (hatomOf s₁).1, ?_⟩
        rw [← hσ, ← hatom_image_eq σ v, extN_image_iso, hset]
        intro w hw
        simp only [Finset.image_insert, Finset.image_singleton, Finset.mem_insert,
          Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_image_of_mem σ (hatomOf s₁).2
        · exact Finset.mem_image_of_mem σ (hsame ▸ (hatomOf s₂).2)
      obtain ⟨A', hA', hsub'⟩ := hall_single s₁
      have hs₁_in_N : s₁ ∈ extN G (atomOf v) := by rw [hset]; simp
      obtain ⟨hs₁_not, a₁, ha₁, ha₁s₁⟩ := mem_extN.mp hs₁_in_N
      have ha₁_not_s₁ : a₁ ∉ atomOf s₁ := fun h =>
        Finset.disjoint_left.mp (hatom_disj _ _ (hatomOf v).1 (hatomOf s₁).1
          (fun heq => hs₁_not (heq ▸ (hatomOf s₁).2))) ha₁ h
      have ha₁_in_Ns₁ : a₁ ∈ extN G (atomOf s₁) := mem_extN.mpr ⟨ha₁_not_s₁, s₁, (hatomOf s₁).2, ha₁s₁.symm⟩
      have hA'_eq : A' = atomOf v := hatom_unique a₁ A' hA' (hsub' ha₁_in_Ns₁) |> fun h =>
        h.trans (hatom_unique a₁ (atomOf v) (hatomOf v).1 ha₁).symm
      rw [hA'_eq] at hsub'
      -- Now `extN G (atomOf v ∪ atomOf s₁) = ∅`!
      have hdisj_vs₁ : Disjoint (atomOf v) (atomOf s₁) :=
        hatom_disj _ _ (hatomOf v).1 (hatomOf s₁).1 (fun heq => hs₁_not (heq ▸ (hatomOf s₁).2))
      have hcard_pair : (atomOf v ∪ atomOf s₁).card = 2 * m := by
        rw [Finset.card_union_of_disjoint hdisj_vs₁, (hatomOf v).1.2, (hatomOf s₁).1.2]; omega
      have hn_gt : 2 * m < Fintype.card V := by
        have hB_ge := hatom_B_ge (atomOf v) (hatomOf v).1
        have hAS_disj : Disjoint (atomOf v) (extN G (atomOf v)) :=
          Finset.disjoint_left.mpr (fun z hz1 hz2 => (mem_extN.mp hz2).1 hz1)
        have hAS_card : (atomOf v ∪ extN G (atomOf v)).card = m + 2 := by
          rw [Finset.card_union_of_disjoint hAS_disj, (hatomOf v).1.2, (hatomOf v).1.1.2.2]
        have hcardB : (Finset.univ \ (atomOf v ∪ extN G (atomOf v))).card =
            Fintype.card V - (atomOf v ∪ extN G (atomOf v)).card := by
          simp [Finset.card_sdiff]
        have hle := Finset.card_le_univ (atomOf v ∪ extN G (atomOf v))
        omega
      have hex_out : ∃ z : V, z ∉ atomOf v ∪ atomOf s₁ := by
        have hlt : (atomOf v ∪ atomOf s₁).card < (Finset.univ : Finset V).card := by
          rw [Finset.card_univ]; omega
        obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨z, hz⟩
      obtain ⟨z, hz_out⟩ := hex_out
      have hN_empty : extN G (atomOf v ∪ atomOf s₁) = ∅ := by
        ext u
        simp only [Finset.notMem_empty, iff_false, mem_extN, Finset.mem_union, not_and, not_exists]
        intro hu_out a ha hau
        rcases ha with hav | has₁
        · have huN : u ∈ extN G (atomOf v) := mem_extN.mpr ⟨fun h => hu_out (Or.inl h), a, hav, hau⟩
          rw [hset, Finset.mem_insert, Finset.mem_singleton] at huN
          rcases huN with h | h
          · rw [h] at hu_out; exact hu_out (Or.inr (hatomOf s₁).2)
          · rw [h] at hu_out; exact hu_out (Or.inr (hsame ▸ (hatomOf s₂).2))
        · have huN : u ∈ extN G (atomOf s₁) := mem_extN.mpr ⟨fun h => hu_out (Or.inr h), a, has₁, hau⟩
          exact hu_out (Or.inl (hsub' huN))
      have hz_notN : z ∉ extN G (atomOf v ∪ atomOf s₁) := by rw [hN_empty]; simp
      have hnr := not_reachable_across_extN (A := atomOf v ∪ atomOf s₁)
        (Finset.mem_union_left _ (hatomOf v).2) hz_out hz_notN
      apply hnr
      obtain ⟨p⟩ := hconn v z
      let f : G →g G.induce ((extN G (atomOf v ∪ atomOf s₁) : Set V)ᶜ) :=
        { toFun := fun w => ⟨w, by rw [hN_empty]; simp⟩, map_rel' := id }
      exact ⟨p.map f⟩
    -- Pick a base vertex `v₀` and count external edges leaving `A := atomOf v₀`!
    obtain ⟨v₀⟩ := ‹Nonempty V›
    set A := atomOf v₀
    obtain ⟨s₁, s₂, hN_eq, hA12_ne⟩ := hextN_two_atoms v₀
    -- There is at most 1 edge from `A` to `atomOf s₁` and at most 1 edge from `A` to `atomOf s₂`,
    -- hence at most 2 external directed edges `(a, s)` with `a ∈ A, s ∉ A, G.Adj a s`!
    have hcard_inter_le1 : ∀ s ∈ extN G A, (extN G (atomOf s) ∩ A).card ≤ 1 := by
      intro s hs
      obtain ⟨t₁, t₂, hNs_eq, hT12_ne⟩ := hextN_two_atoms s
      rw [hNs_eq]
      by_cases ht1 : t₁ ∈ A
      · have ht2 : t₂ ∉ A := by
          intro ht2
          have h1 := hatom_unique t₁ A (hatomOf v₀).1 ht1
          have h2 := hatom_unique t₂ A (hatomOf v₀).1 ht2
          exact hT12_ne (h1.symm.trans h2)
        have : ({t₁, t₂} ∩ A : Finset V) = {t₁} := by
          ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl, hzA⟩
            · rfl
            · exact absurd hzA ht2
          · rintro rfl; exact ⟨Or.inl rfl, ht1⟩
        rw [this]; simp
      · have : ({t₁, t₂} ∩ A : Finset V) ⊆ {t₂} := by
          intro z hz
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
          rcases hz.1 with rfl | rfl
          · exact absurd hz.2 ht1
          · rfl
        exact (Finset.card_le_card this).trans (by simp)
    -- Bound the sum of external degrees over `a ∈ A`: `∑ a ∈ A, (G.neighborFinset a \ A).card ≤ 2`!
    have hsum_ext_le2 : ∑ a ∈ A, (G.neighborFinset a \ A).card ≤ 2 := by
      -- Every pair `(a, s)` with `a ∈ A, s ∈ G.neighborFinset a \ A` has `s ∈ {s₁, s₂}` and
      -- `a ∈ extN G (atomOf s) ∩ A`!
      have hswap : ∑ a ∈ A, (G.neighborFinset a \ A).card =
          ∑ s ∈ extN G A, (A.filter (fun a => G.Adj a s)).card := by
        have h1 : ∀ a ∈ A, (G.neighborFinset a \ A).card =
            ∑ s ∈ extN G A, if G.Adj a s then 1 else 0 := by
          intro a ha
          have heq : G.neighborFinset a \ A = (extN G A).filter (fun s => G.Adj a s) := by
            ext s
            simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_filter, mem_extN]
            exact ⟨fun ⟨has, hsA⟩ => ⟨⟨hsA, a, ha, has⟩, has⟩, fun ⟨⟨hsA, _⟩, has⟩ => ⟨has, hsA⟩⟩
          rw [heq, Finset.card_filter]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl (fun s _ => by rw [Finset.card_filter])
      rw [hswap]
      have hle_each : ∀ s ∈ extN G A, (A.filter (fun a => G.Adj a s)).card ≤ 1 := by
        intro s hs
        have hsub : A.filter (fun a => G.Adj a s) ⊆ extN G (atomOf s) ∩ A := by
          intro a ha
          simp only [Finset.mem_filter] at ha
          refine Finset.mem_inter.mpr ⟨mem_extN.mpr ⟨?_, s, (hatomOf s).2, ha.2.symm⟩, ha.1⟩
          intro ha_s
          have hsame := hatom_unique a A (hatomOf v₀).1 ha.1
          have hsame2 := hatom_unique a (atomOf s) (hatomOf s).1 ha_s
          exact (mem_extN.mp hs).1 ((hsame.trans hsame2.symm).symm ▸ (hatomOf s).2)
        exact (Finset.card_le_card hsub).trans (hcard_inter_le1 s hs)
      calc ∑ s ∈ extN G A, (A.filter (fun a => G.Adj a s)).card
          ≤ ∑ _s ∈ extN G A, 1 := Finset.sum_le_sum hle_each
        _ = (extN G A).card := by simp
        _ = 2 := (hatomOf v₀).1.1.2.2
    -- Every vertex `a ∈ A` has the SAME external degree `d_ext = (G.neighborFinset v₀ \ A).card`!
    have hconst_ext : ∀ a ∈ A, (G.neighborFinset a \ A).card = (G.neighborFinset v₀ \ A).card := by
      intro a ha
      obtain ⟨σ, hσ⟩ := hvt v₀ a
      have hσA : A.image σ = A := by
        have h1 := hatom_image_eq σ v₀
        have h2 := hatom_unique a A (hatomOf v₀).1 ha
        rw [hσ] at h1
        exact h1.trans h2.symm
      refine Finset.card_bij (fun w _ => σ.symm w) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_sdiff, mem_neighborFinset] at hw ⊢
        refine ⟨?_, ?_⟩
        · have := σ.symm.map_adj_iff.mpr hw.1
          have hv : σ.symm a = v₀ := by rw [← hσ]; exact σ.symm_apply_apply v₀
          rwa [hv] at this
        · intro hmem
          exact hw.2 (hσA ▸ Finset.mem_image.mpr ⟨σ.symm w, hmem, σ.apply_symm_apply w⟩)
      · intro w₁ _ w₂ _ h; exact σ.symm.injective h
      · intro u hu
        simp only [Finset.mem_sdiff, mem_neighborFinset] at hu
        refine ⟨σ u, ?_, σ.symm_apply_apply u⟩
        simp only [Finset.mem_sdiff, mem_neighborFinset]
        refine ⟨hσ ▸ σ.map_adj_iff.mpr hu.1, ?_⟩
        intro hmem
        rw [← hσA, Finset.mem_image] at hmem
        obtain ⟨z, hz, hzu⟩ := hmem
        exact hu.2 (σ.injective hzu ▸ hz)
    -- Also `d_ext ≥ 1`, because `extN G A` is nonempty (card 2)!
    have hsum_pos : 0 < ∑ a ∈ A, (G.neighborFinset a \ A).card := by
      have hs1_in : s₁ ∈ extN G A := by rw [hN_eq]; simp
      obtain ⟨hs1_out, a, haA, has1⟩ := mem_extN.mp hs1_in
      have ha_pos : 0 < (G.neighborFinset a \ A).card :=
        Finset.card_pos.mpr ⟨s₁, Finset.mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr has1, hs1_out⟩⟩
      exact lt_of_lt_of_le ha_pos
        (Finset.single_le_sum (f := fun x => (G.neighborFinset x \ A).card) (fun _ _ => Nat.zero_le _) haA)
    rw [Finset.sum_congr rfl hconst_ext, Finset.sum_const, smul_eq_mul] at hsum_ext_le2 hsum_pos
    set d_ext := (G.neighborFinset v₀ \ A).card
    have hd_ext_pos : 1 ≤ d_ext := by
      by_contra h0; have : d_ext = 0 := by omega
      simp [this] at hsum_pos
    have hA_ge2 : 2 ≤ A.card := hatom_ge2 A (hatomOf v₀).1
    have hA_eq2 : A.card = 2 := by nlinarith
    have hd_ext_eq1 : d_ext = 1 := by nlinarith
    -- Contradiction: `3 ≤ G.degree v₀ = |N(v₀) ∩ A| + |N(v₀) \ A| ≤ (|A| - 1) + 1 = 2`!
    have hsplit_deg : G.degree v₀ = (G.neighborFinset v₀ ∩ A).card + d_ext := by
      rw [SimpleGraph.degree]
      exact (Finset.card_inter_add_card_sdiff (G.neighborFinset v₀) A).symm
    have hinter_le1 : (G.neighborFinset v₀ ∩ A).card ≤ A.card - 1 := by
      have hsub : G.neighborFinset v₀ ∩ A ⊆ A.erase v₀ := by
        intro w hw
        rw [Finset.mem_inter, mem_neighborFinset] at hw
        exact Finset.mem_erase.mpr ⟨hw.1.ne.symm, hw.2⟩
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem (hatomOf v₀).2])
    have hdeg3 := hdeg v₀
    omega

/-! ## Section 3: Lemma 1.3 — Cycle Segment Decomposition & Two-Cycle Rerouting -/

section Lemma13

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
/-- Concatenating `L₁ ++ L₂` (both nonempty simple paths, pairwise disjoint, with boundary edges
`L₁.last ~ L₂.head` and `L₂.last ~ L₁.head`) of total length `≥ 3` produces a simple cycle. -/
theorem isSimpleCycle_append_two {L₁ L₂ : List V}
    (h₁ : IsSimplePath G L₁) (h₂ : IsSimplePath G L₂)
    (hdisj : List.Disjoint L₁ L₂)
    (hadj12 : G.Adj (L₁.getLast h₁.1) (L₂.head h₂.1))
    (hadj21 : G.Adj (L₂.getLast h₂.1) (L₁.head h₁.1))
    (hlen3 : 3 ≤ L₁.length + L₂.length) :
    IsSimpleCycle G (L₁ ++ L₂) := by
  have hnodup : (L₁ ++ L₂).Nodup :=
    List.nodup_append.mpr ⟨h₁.2.1, h₂.2.1, fun a ha b hb h => hdisj ha (h ▸ hb)⟩
  refine ⟨by simpa using hlen3, hnodup, ?_⟩
  intro ⟨i, hi⟩
  rw [List.length_append] at hi
  by_cases h1 : i + 1 < L₁.length
  · have hmod : (i + 1) % (L₁ ++ L₂).length = i + 1 := by
      rw [List.length_append]; exact Nat.mod_eq_of_lt (by omega)
    simp only [hmod]
    rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
    exact h₁.2.2 i h1
  · by_cases h1_last : i + 1 = L₁.length
    · have hmod : (i + 1) % (L₁ ++ L₂).length = L₁.length := by
        rw [List.length_append, h1_last]
        have hpos2 : 0 < L₂.length := List.length_pos_of_ne_nil h₂.1
        exact Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      rw [List.getElem_append_left (by omega), List.getElem_append_right (le_refl _)]
      have hsub : L₁.length - L₁.length = 0 := Nat.sub_self _
      have hi_eq : i = L₁.length - 1 := by omega
      simp only [hsub, ← List.head_eq_getElem_zero h₂.1]
      have hlast1 : L₁[i]'(by omega) = L₁.getLast h₁.1 := by simp [List.getLast_eq_getElem, hi_eq]
      rw [hlast1]
      exact hadj12
    · by_cases h2 : i + 1 < L₁.length + L₂.length
      · have hmod : (i + 1) % (L₁ ++ L₂).length = i + 1 := by
          rw [List.length_append]; exact Nat.mod_eq_of_lt h2
        simp only [hmod]
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hsub : i + 1 - L₁.length = (i - L₁.length) + 1 := by omega
        simp only [hsub]
        exact h₂.2.2 (i - L₁.length) (by omega)
      · have hi_eq : i + 1 = L₁.length + L₂.length := by omega
        have hmod : (i + 1) % (L₁ ++ L₂).length = 0 := by
          rw [List.length_append, hi_eq, Nat.mod_self]
        simp only [hmod]
        rw [List.getElem_append_right (by omega), List.getElem_append_left (List.length_pos_of_ne_nil h₁.1)]
        have hsub : i - L₁.length = L₂.length - 1 := by omega
        have hlast2 : L₂[i - L₁.length]'(by omega) = L₂.getLast h₂.1 := by
          simp [List.getLast_eq_getElem, hsub]
        rw [hlast2, ← List.head_eq_getElem_zero h₁.1]
        exact hadj21

omit [Fintype V] [DecidableEq V] in
/-- Internal helper: glue two simple paths `L₁, L₂` (second possibly empty!) when `L₁` is nonempty. -/
private theorem isSimplePath_append_maybe_nil {L₁ L₂ : List V}
    (h₁ : IsSimplePath G L₁)
    (h₂ : L₂ = [] ∨ (IsSimplePath G L₂ ∧ List.Disjoint L₁ L₂ ∧
      ∀ h₂ne : L₂ ≠ [], G.Adj (L₁.getLast h₁.1) (L₂.head h₂ne))) :
    IsSimplePath G (L₁ ++ L₂) := by
  rcases h₂ with rfl | ⟨h₂, hdisj, hadj⟩
  · simpa using h₁
  · refine ⟨by simp [h₁.1],
      List.nodup_append.mpr ⟨h₁.2.1, h₂.2.1, fun a ha b hb h => hdisj ha (h ▸ hb)⟩, ?_⟩
    intro i hi
    rw [List.length_append] at hi
    by_cases hlt : i + 1 < L₁.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
      exact h₁.2.2 i hlt
    · by_cases hgt : L₁.length ≤ i
      · rw [List.getElem_append_right hgt, List.getElem_append_right (by omega)]
        have hsub : i + 1 - L₁.length = (i - L₁.length) + 1 := by omega
        simp only [hsub]
        exact h₂.2.2 (i - L₁.length) (by omega)
      · have hi_eq : i = L₁.length - 1 := by omega
        have h1 : (L₁ ++ L₂)[i]'(by simp; omega) = L₁.getLast h₁.1 := by
          rw [List.getElem_append_left (by omega)]
          simp [List.getLast_eq_getElem, hi_eq]
        have h2 : (L₁ ++ L₂)[i + 1]'(by simp; omega) = L₂.head h₂.1 := by
          rw [List.getElem_append_right (by omega)]
          have hsub : i + 1 - L₁.length = 0 := by omega
          simp [List.head_eq_getElem_zero, hsub]
        rw [h1, h2]
        exact hadj h₂.1

omit [DecidableEq V] in
/-- **Same-Endpoint Rerouting Core (Oriented Form):**
Suppose `C₁, C₂` are longest cycles of length `t = circumference G`, aligned so that
`C₁[0] = C₂[0] = z_a` and `C₁[L₁] = C₂[L₂] = z_b` (`2 ≤ L₁ < t`, `2 ≤ L₂ < t`), with the open
interiors `C₁[1..L₁-1]` disjoint from `C₂` and `C₂[1..L₂-1]` disjoint from `C₁`.
Then there is NO simple path `P` from `C₁[p]` (`0 < p < L₁`) to `C₂[q]` (`0 < q < L₂`) whose
internal vertices lie outside `C₁.toFinset ∪ C₂.toFinset`. -/
theorem no_path_between_same_endpoint_segments_oriented
    {C₁ C₂ : List V} (hC₁ : IsSimpleCycle G C₁) (hC₂ : IsSimpleCycle G C₂)
    (ht₁ : C₁.length = circumference G) (ht₂ : C₂.length = circumference G)
    {L₁ L₂ p q : ℕ} (hL₁_lt : L₁ < C₁.length) (hL₂_lt : L₂ < C₂.length)
    (hp0 : 0 < p) (hpL : p < L₁) (hq0 : 0 < q) (hqL : q < L₂)
    (hstart : C₁[0]'(by omega) = C₂[0]'(by omega))
    (hend : C₁[L₁]'hL₁_lt = C₂[L₂]'hL₂_lt)
    (hdisj1 : ∀ i (hi : i < C₁.length), 0 < i → i < L₁ → C₁[i]'hi ∉ C₂)
    (hdisj2 : ∀ j (hj : j < C₂.length), 0 < j → j < L₂ → C₂[j]'hj ∉ C₁)
    {P : List V} (hP : IsSimplePath G P)
    (hPhead : P.head hP.1 = C₁[p]'(by omega))
    (hPlast : P.getLast hP.1 = C₂[q]'(by omega))
    (hPint : ∀ i (hi : i < P.length), 0 < i → i + 1 < P.length →
      P[i]'hi ∉ C₁ ∧ P[i]'hi ∉ C₂) : False := by
  set t := circumference G
  -- First prove `L₁ = L₂` by swapping the two segments directly!
  have hL_le : ∀ {D₁ D₂ : List V} (hD₁ : IsSimpleCycle G D₁) (hD₂ : IsSimpleCycle G D₂)
      (_ : D₁.length = t) (_ : D₂.length = t)
      {M₁ M₂ : ℕ} (hM₁ : 2 ≤ M₁) (hM₁_lt : M₁ < D₁.length)
      (hM₂ : 2 ≤ M₂) (hM₂_lt : M₂ < D₂.length)
      (_ : D₁[0]'(by omega) = D₂[0]'(by omega))
      (_ : D₁[M₁]'hM₁_lt = D₂[M₂]'hM₂_lt)
      (_ : ∀ j (hj : j < D₂.length), 0 < j → j < M₂ → D₂[j]'hj ∉ D₁),
      M₂ ≤ M₁ := by
    intro D₁ D₂ hD₁ hD₂ hDt₁ hDt₂ M₁ M₂ hM₁ hM₁_lt hM₂ hM₂_lt hst hed hd2
    let A := D₂.take M₂
    let B := D₁.drop M₁
    have hA : IsSimplePath G A := hD₂.toSimplePath.take (by omega)
    have hB : IsSimplePath G B := hD₁.toSimplePath.drop hM₁_lt
    have hAlen : A.length = M₂ := by simp [A, Nat.min_eq_left (by omega : M₂ ≤ D₂.length)]
    have hBlen : B.length = t - M₁ := by simp [B, hDt₁]
    have hAB_disj : List.Disjoint A B := by
      intro x hxA hxB
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxA
      have hjM : j < M₂ := by omega
      have hget : A[j]'hj = D₂[j]'(by omega) := by simp [A]
      rw [hget] at hxB
      by_cases hj0 : j = 0
      · subst hj0
        rw [← hst] at hxB
        obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hxB
        have hgetB : B[k]'hk = D₁[M₁ + k]'(by simp [B] at hk; omega) := by simp [B]
        rw [hgetB] at hkeq
        have := (List.Nodup.getElem_inj_iff hD₁.2.1).mp hkeq
        omega
      · exact hd2 j (by omega) (by omega) hjM (List.mem_of_mem_drop hxB)
    have hadjAB : G.Adj (A.getLast hA.1) (B.head hB.1) := by
      have h1 : A.getLast hA.1 = D₂[M₂ - 1]'(by omega) := by
        simp only [A, List.getLast_eq_getElem, List.getElem_take]
        congr 1; simp [Nat.min_eq_left (by omega : M₂ ≤ D₂.length)]
      have h2 : B.head hB.1 = D₂[M₂]'hM₂_lt := by
        rw [List.head_eq_getElem_zero]; simp only [B, List.getElem_drop, Nat.add_zero]; exact hed
      rw [h1, h2]
      have hstep := hD₂.toSimplePath.2.2 (M₂ - 1) (by omega)
      have hsub : M₂ - 1 + 1 = M₂ := by omega
      simpa [hsub] using hstep
    have hadjBA : G.Adj (B.getLast hB.1) (A.head hA.1) := by
      have h1 : B.getLast hB.1 = D₁[D₁.length - 1]'(by omega) := by
        simp only [B, List.getLast_eq_getElem, List.length_drop, List.getElem_drop]
        congr 1; omega
      have h2 : A.head hA.1 = D₁[0]'(by omega) := by
        rw [List.head_eq_getElem_zero]; simp only [A, List.getElem_take]; exact hst.symm
      rw [h1, h2]
      have hstep := hD₁.2.2 ⟨D₁.length - 1, by omega⟩
      have hmod : (D₁.length - 1 + 1) % D₁.length = 0 := by
        have : D₁.length - 1 + 1 = D₁.length := by omega
        simp [this]
      simpa [hmod] using hstep
    have hcyc := isSimpleCycle_append_two hA hB hAB_disj hadjAB hadjBA (by omega)
    have hle := hcyc.length_le_circumference
    rw [List.length_append, hAlen, hBlen] at hle
    omega
  have hL₂_le_L₁ : L₂ ≤ L₁ := hL_le hC₁ hC₂ ht₁ ht₂ (by omega) hL₁_lt (by omega) hL₂_lt hstart hend hdisj2
  have hL₁_le_L₂ : L₁ ≤ L₂ := hL_le hC₂ hC₁ ht₂ ht₁ (by omega) hL₂_lt (by omega) hL₁_lt hstart.symm hend.symm hdisj1
  have hLeq : L₁ = L₂ := le_antisymm hL₁_le_L₂ hL₂_le_L₁
  -- Note `P.length ≥ 2` since `P.head = C₁[p] ∉ C₂` while `P.last = C₂[q] ∈ C₂`!
  have hPge2 : 2 ≤ P.length := by
    by_contra hlt
    have h1 : P.length = 1 := by have := List.length_pos_of_ne_nil hP.1; omega
    obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp h1
    have heq : C₁[p]'(by omega) = C₂[q]'(by omega) := by
      rw [← hPhead, ← hPlast]; simp [hw]
    exact hdisj1 p (by omega) hp0 hpL (by rw [heq]; exact List.getElem_mem _)
  -- One-sided rerouting bound: build `Γ₁ = (C₁.take p ++ P) ++ ((C₂.drop (q + 1)).take (L₂ - (q + 1)) ++ C₁.drop L₁)`!
  have hreroute : ∀ {D₁ D₂ : List V} (hD₁ : IsSimpleCycle G D₁) (hD₂ : IsSimpleCycle G D₂)
      (_ : D₁.length = t) (_ : D₂.length = t)
      {M p' q' : ℕ} (hM₁ : M < D₁.length) (hM₂ : M < D₂.length)
      (_ : 0 < p') (_ : p' < M) (_ : 0 < q') (_ : q' < M)
      (_ : D₁[0]'(by omega) = D₂[0]'(by omega))
      (_ : D₁[M]'hM₁ = D₂[M]'hM₂)
      (_ : ∀ i (hi : i < D₁.length), 0 < i → i < M → D₁[i]'hi ∉ D₂)
      (_ : ∀ j (hj : j < D₂.length), 0 < j → j < M → D₂[j]'hj ∉ D₁)
      {Q : List V} (hQ : IsSimplePath G Q) (_ : 2 ≤ Q.length)
      (_ : Q.head hQ.1 = D₁[p']'(by omega))
      (_ : Q.getLast hQ.1 = D₂[q']'(by omega))
      (_ : ∀ i (hi : i < Q.length), 0 < i → i + 1 < Q.length → Q[i]'hi ∉ D₁ ∧ Q[i]'hi ∉ D₂),
      p' + Q.length + (M - (q' + 1)) + (t - M) ≤ t := by
    intro D₁ D₂ hD₁ hD₂ hDt₁ hDt₂ M p' q' hM₁ hM₂ hp'0 hp'M hq'0 hq'M
      hst hed hd1 hd2 Q hQ hQ2 hQhd hQlt hQint
    let A₁ := D₁.take p'
    let A₂ := Q
    let B₁ := (D₂.drop (q' + 1)).take (M - (q' + 1))
    let B₂ := D₁.drop M
    have hA₁ : IsSimplePath G A₁ := hD₁.toSimplePath.take (by omega)
    have hB₂ : IsSimplePath G B₂ := hD₁.toSimplePath.drop hM₁
    have hA₁len : A₁.length = p' := by simp [A₁, Nat.min_eq_left (by omega : p' ≤ D₁.length)]
    have hB₁len : B₁.length = M - (q' + 1) := by
      simp [B₁, Nat.min_eq_left (by omega : M - (q' + 1) ≤ D₂.length - (q' + 1))]
    have hB₂len : B₂.length = t - M := by simp [B₂, hDt₁]
    -- Helper: membership of `Q` inside `D₁` or `D₂`.
    have hQ_in_D₁ : ∀ x ∈ Q, x ∈ D₁ → x = D₁[p']'(by omega) := by
      intro x hxQ hxD₁
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxQ
      by_cases hi0 : i = 0
      · subst hi0; rw [← List.head_eq_getElem_zero hQ.1]; exact hQhd
      · by_cases hilast : i + 1 = Q.length
        · have : Q[i]'hi = Q.getLast hQ.1 := by simp [List.getLast_eq_getElem, (by omega : i = Q.length - 1)]
          rw [this, hQlt] at hxD₁
          exact absurd hxD₁ (hd2 q' (by omega) hq'0 hq'M)
        · exact absurd hxD₁ (hQint i hi (by omega) (by omega)).1
    have hQ_in_D₂ : ∀ x ∈ Q, x ∈ D₂ → x = D₂[q']'(by omega) := by
      intro x hxQ hxD₂
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxQ
      by_cases hi0 : i = 0
      · subst hi0
        have : Q[0]'hi = Q.head hQ.1 := (List.head_eq_getElem_zero hQ.1).symm
        rw [this, hQhd] at hxD₂
        exact absurd hxD₂ (hd1 p' (by omega) hp'0 hp'M)
      · by_cases hilast : i + 1 = Q.length
        · have : Q[i]'hi = Q.getLast hQ.1 := by simp [List.getLast_eq_getElem, (by omega : i = Q.length - 1)]
          rw [this]; exact hQlt
        · exact absurd hxD₂ (hQint i hi (by omega) (by omega)).2
    -- Build `L₁ := A₁ ++ A₂` (`IsSimplePath G L₁`).
    have hA₁A₂_disj : List.Disjoint A₁ A₂ := by
      intro x hx1 hx2
      have hxD₁ : x ∈ D₁ := List.mem_of_mem_take hx1
      have hxeq := hQ_in_D₁ x hx2 hxD₁
      obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx1
      have hget : A₁[i]'hi = D₁[i]'(by omega) := by simp [A₁]
      rw [hget] at hix
      have := (List.Nodup.getElem_inj_iff hD₁.2.1).mp (hix.trans hxeq)
      omega
    have hadj_A₁A₂ : G.Adj (A₁.getLast hA₁.1) (A₂.head hQ.1) := by
      have h1 : A₁.getLast hA₁.1 = D₁[p' - 1]'(by omega) := by
        simp only [A₁, List.getLast_eq_getElem, List.getElem_take]
        congr 1; simp [Nat.min_eq_left (by omega : p' ≤ D₁.length)]
      rw [h1, hQhd]
      have hstep := hD₁.toSimplePath.2.2 (p' - 1) (by omega)
      have hsub : p' - 1 + 1 = p' := by omega
      simpa [hsub] using hstep
    have hL₁_path : IsSimplePath G (A₁ ++ A₂) :=
      isSimplePath_append_maybe_nil hA₁ (Or.inr ⟨hQ, hA₁A₂_disj, fun _ => hadj_A₁A₂⟩)
    -- Build `L₂ := B₁ ++ B₂` (`IsSimplePath G L₂`).
    have hB₁_in_int2 : ∀ x ∈ B₁, ∃ j, 0 < j ∧ j < M ∧ ∃ hj : j < D₂.length, D₂[j]'hj = x := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      have hk_lt : k < M - (q' + 1) := by omega
      refine ⟨q' + 1 + k, by omega, by omega, by omega, ?_⟩
      simp [B₁]
    have hB₁_disj_D₁ : List.Disjoint B₁ D₁ := by
      intro x hx1 hxD₁
      obtain ⟨j, hj0, hjM, hj, rfl⟩ := hB₁_in_int2 x hx1
      exact hd2 j hj hj0 hjM hxD₁
    have hL₂_path : IsSimplePath G (B₁ ++ B₂) := by
      by_cases hB₁0 : B₁ = []
      · simpa [hB₁0] using hB₂
      · have hq1_lt : q' + 1 < M := by
          by_contra hge
          apply hB₁0; simp [B₁, (by omega : M - (q' + 1) = 0)]
        have hB₁_simp : IsSimplePath G B₁ := (hD₂.toSimplePath.drop (by omega)).take (by omega)
        have hB₁B₂_disj : List.Disjoint B₁ B₂ := fun x hx1 hx2 => hB₁_disj_D₁ hx1 (List.mem_of_mem_drop hx2)
        have hadj_B₁B₂ : G.Adj (B₁.getLast hB₁_simp.1) (B₂.head hB₂.1) := by
          have h1 : B₁.getLast hB₁_simp.1 = D₂[M - 1]'(by omega) := by
            simp only [B₁, List.getLast_eq_getElem, List.getElem_take, List.getElem_drop]
            congr 1; simp [Nat.min_eq_left (by omega : M - (q' + 1) ≤ D₂.length - (q' + 1))]; omega
          have h2 : B₂.head hB₂.1 = D₂[M]'hM₂ := by
            rw [List.head_eq_getElem_zero]; simp only [B₂, List.getElem_drop, Nat.add_zero]; exact hed
          rw [h1, h2]
          have hstep := hD₂.toSimplePath.2.2 (M - 1) (by omega)
          have hsub : M - 1 + 1 = M := by omega
          simpa [hsub] using hstep
        exact isSimplePath_append_maybe_nil hB₁_simp (Or.inr ⟨hB₂, hB₁B₂_disj, fun _ => hadj_B₁B₂⟩)
    -- Disjointness of `L₁ = A₁ ++ A₂` and `L₂ = B₁ ++ B₂`.
    have hL₁L₂_disj : List.Disjoint (A₁ ++ A₂) (B₁ ++ B₂) := by
      intro x hx1 hx2
      rw [List.mem_append] at hx1 hx2
      rcases hx1 with hxA₁ | hxA₂ <;> rcases hx2 with hxB₁ | hxB₂
      · exact hB₁_disj_D₁ hxB₁ (List.mem_of_mem_take hxA₁)
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxA₁
        obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hxB₂
        have h1 : A₁[i]'hi = D₁[i]'(by omega) := by simp [A₁]
        have h2 : B₂[k]'hk = D₁[M + k]'(by simp [B₂] at hk; omega) := by simp [B₂]
        rw [h1, h2] at hkeq
        have := (List.Nodup.getElem_inj_iff hD₁.2.1).mp hkeq
        omega
      · obtain ⟨j, _, _, hj, hjeq⟩ := hB₁_in_int2 x hxB₁
        have hxeq := hQ_in_D₂ x hxA₂ (hjeq ▸ List.getElem_mem hj)
        -- `x ∈ B₁` has index `≥ q' + 1` in `D₂`, contradicting `x = D₂[q']`!
        obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hxB₁
        have h1 : B₁[k]'hk = D₂[q' + 1 + k]'(by omega) := by simp [B₁]
        rw [h1] at hkx
        have := (List.Nodup.getElem_inj_iff hD₂.2.1).mp (hkx.trans hxeq)
        omega
      · have hxeq := hQ_in_D₁ x hxA₂ (List.mem_of_mem_drop hxB₂)
        obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hxB₂
        have h1 : B₂[k]'hk = D₁[M + k]'(by simp [B₂] at hk; omega) := by simp [B₂]
        rw [h1] at hkx
        have := (List.Nodup.getElem_inj_iff hD₁.2.1).mp (hkx.trans hxeq)
        omega
    -- Boundary adjacencies `L₁.last ~ L₂.head` and `L₂.last ~ L₁.head`.
    have hadj12 : G.Adj ((A₁ ++ A₂).getLast hL₁_path.1) ((B₁ ++ B₂).head hL₂_path.1) := by
      have h1 : (A₁ ++ A₂).getLast hL₁_path.1 = D₂[q']'(by omega) := by
        rw [List.getLast_append_of_ne_nil _ hQ.1]; exact hQlt
      rw [h1]
      by_cases hB₁0 : B₁ = []
      · have hqM : q' + 1 = M := by
          have : B₁.length = 0 := by simp [hB₁0]
          omega
        have h2 : (B₁ ++ B₂).head hL₂_path.1 = D₂[q' + 1]'(by omega) := by
          simp only [hB₁0, List.nil_append, List.head_eq_getElem_zero, B₂, List.getElem_drop,
            Nat.add_zero]
          simpa [hqM] using hed
        rw [h2]
        exact hD₂.toSimplePath.2.2 q' (by omega)
      · have h2 : (B₁ ++ B₂).head hL₂_path.1 = D₂[q' + 1]'(by omega) := by
          rw [List.head_append_of_ne_nil hB₁0, List.head_eq_getElem_zero]
          simp [B₁]
        rw [h2]
        exact hD₂.toSimplePath.2.2 q' (by omega)
    have hadj21 : G.Adj ((B₁ ++ B₂).getLast hL₂_path.1) ((A₁ ++ A₂).head hL₁_path.1) := by
      have h1 : (B₁ ++ B₂).getLast hL₂_path.1 = D₁[D₁.length - 1]'(by omega) := by
        rw [List.getLast_append_of_ne_nil _ hB₂.1]
        simp only [B₂, List.getLast_eq_getElem, List.length_drop, List.getElem_drop]
        congr 1; omega
      have h2 : (A₁ ++ A₂).head hL₁_path.1 = D₁[0]'(by omega) := by
        rw [List.head_append_of_ne_nil hA₁.1, List.head_eq_getElem_zero]
        simp [A₁]
      rw [h1, h2]
      have hstep := hD₁.2.2 ⟨D₁.length - 1, by omega⟩
      have hmod : (D₁.length - 1 + 1) % D₁.length = 0 := by
        have : D₁.length - 1 + 1 = D₁.length := by omega
        simp [this]
      simpa [hmod] using hstep
    have hcyc := isSimpleCycle_append_two hL₁_path hL₂_path hL₁L₂_disj hadj12 hadj21
      (by simp only [A₂, List.length_append, hA₁len, hB₁len, hB₂len]; omega)
    have hle := hcyc.length_le_circumference
    simp only [A₂, List.length_append, hA₁len, hB₁len, hB₂len] at hle
    omega
  -- Apply `hreroute` to `(C₁, C₂, P)` AND symmetrically to `(C₂, C₁, P.reverse)`!
  have h1 := hreroute hC₁ hC₂ ht₁ ht₂ hL₁_lt (hLeq ▸ hL₂_lt) hp0 hpL hq0 (hLeq ▸ hqL)
    hstart (by simpa [hLeq] using hend) hdisj1 (by simpa [hLeq] using hdisj2)
    hP hPge2 hPhead hPlast hPint
  have hPrev_int : ∀ i (hi : i < P.reverse.length), 0 < i → i + 1 < P.reverse.length →
      P.reverse[i]'hi ∉ C₂ ∧ P.reverse[i]'hi ∉ C₁ := by
    intro i hi hi0 hi1
    rw [List.length_reverse] at hi hi1
    rw [List.getElem_reverse]
    have h := hPint (P.length - 1 - i) (by omega) (by omega) (by omega)
    exact ⟨h.2, h.1⟩
  have h2 := hreroute hC₂ hC₁ ht₂ ht₁ (hLeq ▸ hL₂_lt) hL₁_lt hq0 (hLeq ▸ hqL) hp0 hpL
    hstart.symm (by simpa [hLeq] using hend.symm) (by simpa [hLeq] using hdisj2) hdisj1
    hP.reverse (by simpa using hPge2)
    (by simpa [List.head_reverse] using hPlast)
    (by simpa [List.getLast_reverse] using hPhead)
    hPrev_int
  rw [List.length_reverse] at h2
  omega

omit [DecidableEq V] in
/-- **Two-Path Same-Segment Rerouting Core (DeVos 2023, Lemma 3 — Oriented Form):**
Let `C₁, C₂` be longest simple cycles with `0 < p₁ < p₂ < C₁.length` and
`0 < q₁ < q₂ < C₂.length`. Suppose the subarcs `C₁[p₁..p₂]` and `C₂[q₁..q₂]`, including
both endpoints of each, avoid `C₂` and `C₁` respectively. No two vertex-disjoint simple paths
with interiors outside both cycles can join `C₁[pᵢ]` to `C₂[qᵢ]` for `i = 1, 2`. -/
theorem no_two_paths_same_segment_oriented
    {C₁ C₂ : List V} (hC₁ : IsSimpleCycle G C₁) (hC₂ : IsSimpleCycle G C₂)
    (ht₁ : C₁.length = circumference G) (ht₂ : C₂.length = circumference G)
    {p₁ p₂ q₁ q₂ : ℕ} (hp₁0 : 0 < p₁) (hp12 : p₁ < p₂) (hp₂ : p₂ < C₁.length)
    (hq₁0 : 0 < q₁) (hq12 : q₁ < q₂) (hq₂ : q₂ < C₂.length)
    (hdisj1 : ∀ i (hi : i < C₁.length), p₁ ≤ i → i ≤ p₂ → C₁[i]'hi ∉ C₂)
    (hdisj2 : ∀ j (hj : j < C₂.length), q₁ ≤ j → j ≤ q₂ → C₂[j]'hj ∉ C₁)
    {P P' : List V} (hP : IsSimplePath G P) (hP' : IsSimplePath G P')
    (hPP'_disj : List.Disjoint P P')
    (hPhd : P.head hP.1 = C₁[p₁]'(by omega)) (hPlt : P.getLast hP.1 = C₂[q₁]'(by omega))
    (hP'hd : P'.head hP'.1 = C₁[p₂]'hp₂) (hP'lt : P'.getLast hP'.1 = C₂[q₂]'hq₂)
    (hPint : ∀ i (hi : i < P.length), 0 < i → i + 1 < P.length → P[i]'hi ∉ C₁ ∧ P[i]'hi ∉ C₂)
    (hP'int : ∀ i (hi : i < P'.length), 0 < i → i + 1 < P'.length → P'[i]'hi ∉ C₁ ∧ P'[i]'hi ∉ C₂) :
    False := by
  set t := circumference G
  have hPge2 : 2 ≤ P.length := by
    by_contra hlt
    have h1 : P.length = 1 := by have := List.length_pos_of_ne_nil hP.1; omega
    obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp h1
    have heq : C₁[p₁]'(by omega) = C₂[q₁]'(by omega) := by rw [← hPhd, ← hPlt]; simp [hw]
    exact hdisj1 p₁ (by omega) le_rfl (by omega) (by rw [heq]; exact List.getElem_mem _)
  have hP'ge2 : 2 ≤ P'.length := by
    by_contra hlt
    have h1 : P'.length = 1 := by have := List.length_pos_of_ne_nil hP'.1; omega
    obtain ⟨w, hw⟩ := List.length_eq_one_iff.mp h1
    have heq : C₁[p₂]'hp₂ = C₂[q₂]'hq₂ := by rw [← hP'hd, ← hP'lt]; simp [hw]
    exact hdisj1 p₂ hp₂ (by omega) le_rfl (by rw [heq]; exact List.getElem_mem _)
  -- One-sided splice: replace `C₁[p₁..p₂]` by `P ++ C₂[q₁+1..q₂-1] ++ P'.reverse`.
  have hsplice : ∀ {D₁ D₂ : List V} (hD₁ : IsSimpleCycle G D₁) (hD₂ : IsSimpleCycle G D₂)
      (_ : D₁.length = t) (_ : D₂.length = t)
      {a₁ a₂ b₁ b₂ : ℕ} (_ : 0 < a₁) (_ : a₁ < a₂) (ha₂ : a₂ < D₁.length)
      (_ : 0 < b₁) (_ : b₁ < b₂) (hb₂ : b₂ < D₂.length)
      (_ : ∀ i (hi : i < D₁.length), a₁ ≤ i → i ≤ a₂ → D₁[i]'hi ∉ D₂)
      (_ : ∀ j (hj : j < D₂.length), b₁ ≤ j → j ≤ b₂ → D₂[j]'hj ∉ D₁)
      {Q Q' : List V} (hQ : IsSimplePath G Q) (hQ' : IsSimplePath G Q')
      (_ : 2 ≤ Q.length) (_ : 2 ≤ Q'.length) (_ : List.Disjoint Q Q')
      (_ : Q.head hQ.1 = D₁[a₁]'(by omega)) (_ : Q.getLast hQ.1 = D₂[b₁]'(by omega))
      (_ : Q'.head hQ'.1 = D₁[a₂]'ha₂) (_ : Q'.getLast hQ'.1 = D₂[b₂]'hb₂)
      (_ : ∀ i (hi : i < Q.length), 0 < i → i + 1 < Q.length → Q[i]'hi ∉ D₁ ∧ Q[i]'hi ∉ D₂)
      (_ : ∀ i (hi : i < Q'.length), 0 < i → i + 1 < Q'.length → Q'[i]'hi ∉ D₁ ∧ Q'[i]'hi ∉ D₂),
      a₁ + Q.length + (b₂ - (b₁ + 1)) + Q'.length + (t - (a₂ + 1)) ≤ t := by
    intro D₁ D₂ hD₁ hD₂ hDt₁ hDt₂ a₁ a₂ b₁ b₂ ha₁0 ha12 ha₂ hb₁0 hb12 hb₂ hd1 hd2
      Q Q' hQ hQ' hQ2 hQ'2 hQQ' hQhd hQlt hQ'hd hQ'lt hQint hQ'int
    -- Helper: unique intersections of `Q, Q'` with `D₁, D₂`.
    have hQ_D₁ : ∀ x ∈ Q, x ∈ D₁ → x = D₁[a₁]'(by omega) := by
      intro x hxQ hxD₁
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxQ
      by_cases hi0 : i = 0
      · subst hi0; rw [← List.head_eq_getElem_zero hQ.1]; exact hQhd
      · by_cases hilast : i + 1 = Q.length
        · have : Q[i]'hi = Q.getLast hQ.1 := by simp [List.getLast_eq_getElem, (by omega : i = Q.length - 1)]
          rw [this, hQlt] at hxD₁
          exact absurd hxD₁ (hd2 b₁ (by omega) le_rfl (by omega))
        · exact absurd hxD₁ (hQint i hi (by omega) (by omega)).1
    have hQ_D₂ : ∀ x ∈ Q, x ∈ D₂ → x = D₂[b₁]'(by omega) := by
      intro x hxQ hxD₂
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxQ
      by_cases hi0 : i = 0
      · subst hi0
        have : Q[0]'hi = Q.head hQ.1 := (List.head_eq_getElem_zero hQ.1).symm
        rw [this, hQhd] at hxD₂
        exact absurd hxD₂ (hd1 a₁ (by omega) le_rfl (by omega))
      · by_cases hilast : i + 1 = Q.length
        · have : Q[i]'hi = Q.getLast hQ.1 := by simp [List.getLast_eq_getElem, (by omega : i = Q.length - 1)]
          rw [this]; exact hQlt
        · exact absurd hxD₂ (hQint i hi (by omega) (by omega)).2
    have hQ'_D₁ : ∀ x ∈ Q', x ∈ D₁ → x = D₁[a₂]'ha₂ := by
      intro x hxQ hxD₁
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxQ
      by_cases hi0 : i = 0
      · subst hi0; rw [← List.head_eq_getElem_zero hQ'.1]; exact hQ'hd
      · by_cases hilast : i + 1 = Q'.length
        · have : Q'[i]'hi = Q'.getLast hQ'.1 := by simp [List.getLast_eq_getElem, (by omega : i = Q'.length - 1)]
          rw [this, hQ'lt] at hxD₁
          exact absurd hxD₁ (hd2 b₂ hb₂ (by omega) le_rfl)
        · exact absurd hxD₁ (hQ'int i hi (by omega) (by omega)).1
    have hQ'_D₂ : ∀ x ∈ Q', x ∈ D₂ → x = D₂[b₂]'hb₂ := by
      intro x hxQ hxD₂
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hxQ
      by_cases hi0 : i = 0
      · subst hi0
        have : Q'[0]'hi = Q'.head hQ'.1 := (List.head_eq_getElem_zero hQ'.1).symm
        rw [this, hQ'hd] at hxD₂
        exact absurd hxD₂ (hd1 a₂ ha₂ (by omega) le_rfl)
      · by_cases hilast : i + 1 = Q'.length
        · have : Q'[i]'hi = Q'.getLast hQ'.1 := by simp [List.getLast_eq_getElem, (by omega : i = Q'.length - 1)]
          rw [this]; exact hQ'lt
        · exact absurd hxD₂ (hQ'int i hi (by omega) (by omega)).2
    let A₁ := D₁.take a₁
    let M₂ := (D₂.drop (b₁ + 1)).take (b₂ - (b₁ + 1))
    let A₃ := D₁.drop (a₂ + 1)
    have hA₁ : IsSimplePath G A₁ := hD₁.toSimplePath.take (by omega)
    have hA₁len : A₁.length = a₁ := by simp [A₁, Nat.min_eq_left (by omega : a₁ ≤ D₁.length)]
    have hM₂len : M₂.length = b₂ - (b₁ + 1) := by
      simp [M₂, Nat.min_eq_left (by omega : b₂ - (b₁ + 1) ≤ D₂.length - (b₁ + 1))]
    have hA₃len : A₃.length = t - (a₂ + 1) := by simp [A₃, hDt₁]
    -- Piece 1: `L₁ := (A₁ ++ Q) ++ M₂`.
    have hA₁Q_disj : List.Disjoint A₁ Q := by
      intro x hx1 hx2
      have hxeq := hQ_D₁ x hx2 (List.mem_of_mem_take hx1)
      obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx1
      have h1 : A₁[i]'hi = D₁[i]'(by omega) := by simp [A₁]
      rw [h1] at hix
      have := (List.Nodup.getElem_inj_iff hD₁.2.1).mp (hix.trans hxeq)
      omega
    have hadj_A₁Q : G.Adj (A₁.getLast hA₁.1) (Q.head hQ.1) := by
      have h1 : A₁.getLast hA₁.1 = D₁[a₁ - 1]'(by omega) := by
        simp only [A₁, List.getLast_eq_getElem, List.getElem_take]
        congr 1; simp [Nat.min_eq_left (by omega : a₁ ≤ D₁.length)]
      rw [h1, hQhd]
      have hstep := hD₁.toSimplePath.2.2 (a₁ - 1) (by omega)
      have hsub : a₁ - 1 + 1 = a₁ := by omega
      simpa [hsub] using hstep
    have hA₁Q : IsSimplePath G (A₁ ++ Q) :=
      isSimplePath_append_maybe_nil hA₁ (Or.inr ⟨hQ, hA₁Q_disj, fun _ => hadj_A₁Q⟩)
    have hM₂_disj_D₁ : List.Disjoint M₂ D₁ := by
      intro x hxM hxD₁
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxM
      have h1 : M₂[k]'hk = D₂[b₁ + 1 + k]'(by omega) := by simp [M₂]
      rw [h1] at hxD₁
      exact hd2 (b₁ + 1 + k) (by omega) (by omega) (by omega) hxD₁
    have hM₂_disj_Q : List.Disjoint M₂ Q := by
      intro x hxM hxQ
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxM
      have h1 : M₂[k]'hk = D₂[b₁ + 1 + k]'(by omega) := by simp [M₂]
      rw [h1] at hxQ
      have hxeq := hQ_D₂ _ hxQ (List.getElem_mem _)
      have := (List.Nodup.getElem_inj_iff hD₂.2.1).mp hxeq
      omega
    have hM₂_disj_Q' : List.Disjoint M₂ Q' := by
      intro x hxM hxQ'
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxM
      have h1 : M₂[k]'hk = D₂[b₁ + 1 + k]'(by omega) := by simp [M₂]
      rw [h1] at hxQ'
      have hxeq := hQ'_D₂ _ hxQ' (List.getElem_mem _)
      have := (List.Nodup.getElem_inj_iff hD₂.2.1).mp hxeq
      omega
    have hL₁ : IsSimplePath G ((A₁ ++ Q) ++ M₂) := by
      by_cases hM₂0 : M₂ = []
      · simpa [hM₂0] using hA₁Q
      · have hb1_lt : b₁ + 1 < b₂ := by
          by_contra hge; apply hM₂0; simp [M₂, (by omega : b₂ - (b₁ + 1) = 0)]
        have hM₂_simp : IsSimplePath G M₂ := (hD₂.toSimplePath.drop (by omega)).take (by omega)
        refine isSimplePath_append_maybe_nil hA₁Q (Or.inr ⟨hM₂_simp, ?_, ?_⟩)
        · intro x hx1 hx2
          rw [List.mem_append] at hx1
          rcases hx1 with hxA₁ | hxQ
          · exact hM₂_disj_D₁ hx2 (List.mem_of_mem_take hxA₁)
          · exact hM₂_disj_Q hx2 hxQ
        · intro hne
          rw [List.getLast_append_of_ne_nil _ hQ.1, hQlt, List.head_eq_getElem_zero]
          have h1 : M₂[0]'(List.length_pos_of_ne_nil hne) = D₂[b₁ + 1]'(by omega) := by simp [M₂]
          rw [h1]
          exact hD₂.toSimplePath.2.2 b₁ (by omega)
    -- Piece 2: `L₂ := Q'.reverse ++ A₃`.
    have hL₂ : IsSimplePath G (Q'.reverse ++ A₃) := by
      by_cases hA₃0 : A₃ = []
      · simpa [hA₃0] using hQ'.reverse
      · have ha₂1_lt : a₂ + 1 < D₁.length := by
          by_contra hge
          apply hA₃0
          exact List.drop_eq_nil_iff.mpr (by omega)
        have hA₃_simp : IsSimplePath G A₃ := hD₁.toSimplePath.drop ha₂1_lt
        refine isSimplePath_append_maybe_nil hQ'.reverse (Or.inr ⟨hA₃_simp, ?_, ?_⟩)
        · intro x hx1 hx2
          rw [List.mem_reverse] at hx1
          have hxeq := hQ'_D₁ x hx1 (List.mem_of_mem_drop hx2)
          obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx2
          have h1 : A₃[k]'hk = D₁[a₂ + 1 + k]'(by simp [A₃] at hk; omega) := by simp [A₃]
          rw [h1] at hkx
          have := (List.Nodup.getElem_inj_iff hD₁.2.1).mp (hkx.trans hxeq)
          omega
        · intro hne
          rw [List.getLast_reverse, hQ'hd, List.head_eq_getElem_zero]
          have h1 : A₃[0]'(List.length_pos_of_ne_nil hne) = D₁[a₂ + 1]'ha₂1_lt := by simp [A₃]
          rw [h1]
          exact hD₁.toSimplePath.2.2 a₂ ha₂1_lt
    -- Disjointness of `L₁` and `L₂`.
    have hL₁L₂_disj : List.Disjoint ((A₁ ++ Q) ++ M₂) (Q'.reverse ++ A₃) := by
      intro x hx1 hx2
      simp only [List.mem_append, List.mem_reverse] at hx1 hx2
      rcases hx1 with (hxA₁ | hxQ) | hxM₂ <;> rcases hx2 with hxQ' | hxA₃
      · have hxeq := hQ'_D₁ x hxQ' (List.mem_of_mem_take hxA₁)
        obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hxA₁
        have h1 : A₁[i]'hi = D₁[i]'(by omega) := by simp [A₁]
        rw [h1] at hix
        have := (List.Nodup.getElem_inj_iff hD₁.2.1).mp (hix.trans hxeq)
        omega
      · obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hxA₁
        obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hxA₃
        have h1 : A₁[i]'hi = D₁[i]'(by omega) := by simp [A₁]
        have h2 : A₃[k]'hk = D₁[a₂ + 1 + k]'(by simp [A₃] at hk; omega) := by simp [A₃]
        rw [h1] at hix; rw [h2] at hkx
        have := (List.Nodup.getElem_inj_iff hD₁.2.1).mp (hix.trans hkx.symm)
        omega
      · exact hQQ' hxQ hxQ'
      · have hxeq := hQ_D₁ x hxQ (List.mem_of_mem_drop hxA₃)
        obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hxA₃
        have h1 : A₃[k]'hk = D₁[a₂ + 1 + k]'(by simp [A₃] at hk; omega) := by simp [A₃]
        rw [h1] at hkx
        have := (List.Nodup.getElem_inj_iff hD₁.2.1).mp (hkx.trans hxeq)
        omega
      · exact hM₂_disj_Q' hxM₂ hxQ'
      · exact hM₂_disj_D₁ hxM₂ (List.mem_of_mem_drop hxA₃)
    -- Boundary adjacencies `L₁.last ~ L₂.head` and `L₂.last ~ L₁.head`.
    have hadj12 : G.Adj (((A₁ ++ Q) ++ M₂).getLast hL₁.1) ((Q'.reverse ++ A₃).head hL₂.1) := by
      have h2 : (Q'.reverse ++ A₃).head hL₂.1 = D₂[b₂]'hb₂ := by
        rw [List.head_append_of_ne_nil (by simpa using hQ'.1), List.head_reverse]
        exact hQ'lt
      rw [h2]
      by_cases hM₂0 : M₂ = []
      · have hb12 : b₁ + 1 = b₂ := by
          have : M₂.length = 0 := by simp [hM₂0]
          omega
        have h1 : ((A₁ ++ Q) ++ M₂).getLast hL₁.1 = D₂[b₁]'(by omega) := by
          simp only [hM₂0, List.append_nil]
          rw [List.getLast_append_of_ne_nil _ hQ.1]; exact hQlt
        rw [h1]
        have hstep := hD₂.toSimplePath.2.2 b₁ (by omega)
        simpa [hb12] using hstep
      · have hb1_lt : b₁ + 1 < b₂ := by
          by_contra hge
          apply hM₂0
          simp [M₂, (by omega : b₂ - (b₁ + 1) = 0)]
        have h1 : ((A₁ ++ Q) ++ M₂).getLast hL₁.1 = D₂[b₂ - 1]'(by omega) := by
          rw [List.getLast_append_of_ne_nil _ hM₂0]
          simp only [M₂, List.getLast_eq_getElem, List.getElem_take, List.getElem_drop]
          congr 1
          rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega : b₂ - (b₁ + 1) ≤ D₂.length - (b₁ + 1))]
          omega
        rw [h1]
        have hstep := hD₂.toSimplePath.2.2 (b₂ - 1) (by omega)
        have hsub : b₂ - 1 + 1 = b₂ := by omega
        simpa [hsub] using hstep
    have hadj21 : G.Adj ((Q'.reverse ++ A₃).getLast hL₂.1) (((A₁ ++ Q) ++ M₂).head hL₁.1) := by
      have h2 : ((A₁ ++ Q) ++ M₂).head hL₁.1 = D₁[0]'(by omega) := by
        rw [List.head_append_of_ne_nil hA₁Q.1, List.head_append_of_ne_nil hA₁.1,
          List.head_eq_getElem_zero]
        simp [A₁]
      rw [h2]
      by_cases hA₃0 : A₃ = []
      · have ha₂_last : a₂ = D₁.length - 1 := by
          have : A₃.length = 0 := by simp [hA₃0]
          omega
        have h1 : (Q'.reverse ++ A₃).getLast hL₂.1 = D₁[D₁.length - 1]'(by omega) := by
          simp only [hA₃0, List.append_nil, List.getLast_reverse]
          simpa [ha₂_last] using hQ'hd
        rw [h1]
        have hstep := hD₁.2.2 ⟨D₁.length - 1, by omega⟩
        have hmod : (D₁.length - 1 + 1) % D₁.length = 0 := by
          have : D₁.length - 1 + 1 = D₁.length := by omega
          simp [this]
        simpa [hmod] using hstep
      · have ha₂1_lt : a₂ + 1 < D₁.length := by
          by_contra hge
          apply hA₃0
          exact List.drop_eq_nil_iff.mpr (by omega)
        have h1 : (Q'.reverse ++ A₃).getLast hL₂.1 = D₁[D₁.length - 1]'(by omega) := by
          rw [List.getLast_append_of_ne_nil _ hA₃0]
          simp only [A₃, List.getLast_eq_getElem, List.length_drop, List.getElem_drop]
          congr 1; omega
        rw [h1]
        have hstep := hD₁.2.2 ⟨D₁.length - 1, by omega⟩
        have hmod : (D₁.length - 1 + 1) % D₁.length = 0 := by
          have : D₁.length - 1 + 1 = D₁.length := by omega
          simp [this]
        simpa [hmod] using hstep
    have hcyc := isSimpleCycle_append_two hL₁ hL₂ hL₁L₂_disj hadj12 hadj21
      (by simp only [List.length_append, List.length_reverse, hA₁len, hM₂len, hA₃len]; omega)
    have hle := hcyc.length_le_circumference
    simp only [List.length_append, List.length_reverse, hA₁len, hM₂len, hA₃len] at hle
    omega
  -- Apply `hsplice` to `(C₁, C₂, P, P')` AND symmetrically to `(C₂, C₁, P.reverse, P'.reverse)`!
  have h1 := hsplice hC₁ hC₂ ht₁ ht₂ hp₁0 hp12 hp₂ hq₁0 hq12 hq₂ hdisj1 hdisj2
    hP hP' hPge2 hP'ge2 hPP'_disj hPhd hPlt hP'hd hP'lt hPint hP'int
  have hrev_int : ∀ {Q : List V},
      (∀ i (hi : i < Q.length), 0 < i → i + 1 < Q.length → Q[i]'hi ∉ C₁ ∧ Q[i]'hi ∉ C₂) →
      ∀ i (hi : i < Q.reverse.length), 0 < i → i + 1 < Q.reverse.length →
        Q.reverse[i]'hi ∉ C₂ ∧ Q.reverse[i]'hi ∉ C₁ := by
    intro Q hQ i hi hi0 hi1
    rw [List.length_reverse] at hi hi1
    rw [List.getElem_reverse]
    have h := hQ (Q.length - 1 - i) (by omega) (by omega) (by omega)
    exact ⟨h.2, h.1⟩
  have h2 := hsplice hC₂ hC₁ ht₂ ht₁ hq₁0 hq12 hq₂ hp₁0 hp12 hp₂ hdisj2 hdisj1
    hP.reverse hP'.reverse (by simpa using hPge2) (by simpa using hP'ge2)
    (fun x hx1 hx2 => hPP'_disj (List.mem_reverse.mp hx1) (List.mem_reverse.mp hx2))
    (by simpa [List.head_reverse] using hPlt) (by simpa [List.getLast_reverse] using hPhd)
    (by simpa [List.head_reverse] using hP'lt) (by simpa [List.getLast_reverse] using hP'hd)
    (hrev_int hPint) (hrev_int hP'int)
  rw [List.length_reverse, List.length_reverse] at h2
  omega

omit [Fintype V] in
/-- Segment descriptor for a vertex `u ∈ C \ I` along a simple cycle `C` relative to a nonempty
subset `I ⊆ C.toFinset`: gives a rotation `C_rot` starting at `z_a ∈ I`, with `C_rot[L] = z_b ∈ I`
(or `L = C.length` when `I.card = 1`), `u = C_rot[p]` (`0 < p < L`), and all `C_rot[1..L-1]`
lying in `C \ I`. -/
theorem exists_cycle_segment_of_mem_sdiff {C : List V} (hC : IsSimpleCycle G C)
    {I : Finset V} (hI_sub : I ⊆ C.toFinset) (hI_ne : I.Nonempty)
    {u : V} (huC : u ∈ C) (huI : u ∉ I) :
    ∃ (r L p : ℕ),
      let R := C.rotate r
      0 < p ∧ p < L ∧ L ≤ C.length ∧
      (R[0]'(by have := hC.1; simp [R]; omega)) ∈ I ∧
      (R[L % C.length]'(by have := hC.1; simp [R]; exact Nat.mod_lt _ (by omega))) ∈ I ∧
      (R[p % C.length]'(by have := hC.1; simp [R]; exact Nat.mod_lt _ (by omega))) = u ∧
      (∀ i (hi : i < R.length), 0 < i → i < L → R[i]'hi ∉ I) ∧
      (2 ≤ I.card → L < C.length ∧
        (R[0]'(by have := hC.1; simp [R]; omega)) ≠
          (R[L % C.length]'(by have := hC.1; simp [R]; exact Nat.mod_lt _ (by omega)))) := by
  have hCpos : 0 < C.length := by have := hC.1; omega
  obtain ⟨z₀, hz₀⟩ := hI_ne
  have hz₀C : z₀ ∈ C := List.mem_toFinset.mp (hI_sub hz₀)
  obtain ⟨r₀, hr₀_lt, hr₀_eq⟩ := List.getElem_of_mem hz₀C
  let C₀ := C.rotate r₀
  have hC₀ : IsSimpleCycle G C₀ := hC.rotate r₀
  have hC₀len : C₀.length = C.length := List.length_rotate C r₀
  have hC₀0 : C₀[0]'(by omega) ∈ I := by
    have h1 : C₀[0]'(by omega) = C[(0 + r₀) % C.length]'(Nat.mod_lt _ hCpos) :=
      List.getElem_rotate C r₀ 0 (by rw [List.length_rotate]; omega)
    have h2 : C[(0 + r₀) % C.length]'(Nat.mod_lt _ hCpos) = C[r₀]'hr₀_lt := by
      congr 1; rw [Nat.zero_add, Nat.mod_eq_of_lt hr₀_lt]
    rw [h1, h2, hr₀_eq]
    exact hz₀
  have huC₀ : u ∈ C₀ := List.mem_rotate.mpr huC
  obtain ⟨iu, hiu_lt, hiu_eq⟩ := List.getElem_of_mem huC₀
  have hiu_pos : 0 < iu := by
    by_contra h0
    have : iu = 0 := by omega
    subst this; exact huI (hiu_eq ▸ hC₀0)
  -- `a` = largest index `< iu` with `C₀[a] ∈ I`.
  let leftI := (Finset.range iu).filter (fun j => ∃ hj : j < C₀.length, C₀[j]'hj ∈ I)
  have h0_left : 0 ∈ leftI := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiu_pos, by omega, hC₀0⟩
  let a := leftI.max' ⟨0, h0_left⟩
  have ha_mem := Finset.max'_mem leftI ⟨0, h0_left⟩
  simp only [leftI, Finset.mem_filter, Finset.mem_range] at ha_mem
  obtain ⟨ha_lt_iu, ha_lt, ha_I⟩ := ha_mem
  change a < iu at ha_lt_iu
  change a < C₀.length at ha_lt
  change C₀[a]'ha_lt ∈ I at ha_I
  -- `b` = smallest index `> iu` (up to `C.length`) with `b = C.length ∨ C₀[b] ∈ I`.
  let rightI := (Finset.range (C.length + 1)).filter
    (fun j => iu < j ∧ (j = C.length ∨ ∃ hj : j < C₀.length, C₀[j]'hj ∈ I))
  have hlen_right : C.length ∈ rightI :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, Or.inl rfl⟩
  let b := rightI.min' ⟨C.length, hlen_right⟩
  have hb_mem := Finset.min'_mem rightI ⟨C.length, hlen_right⟩
  simp only [rightI, Finset.mem_filter, Finset.mem_range] at hb_mem
  obtain ⟨hb_le, hiu_lt_b, hb_or⟩ := hb_mem
  change b < C.length + 1 at hb_le
  change iu < b at hiu_lt_b
  change b = C.length ∨ ∃ hj : b < C₀.length, C₀[b]'hj ∈ I at hb_or
  have hrot : C.rotate (r₀ + a) = C₀.rotate a := (List.rotate_rotate C r₀ a).symm
  -- Rotate `C` by `r := r₀ + a`, so `R = C₀.rotate a`!
  refine ⟨r₀ + a, b - a, iu - a, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · have hget : (C.rotate (r₀ + a))[0]'(by simp; omega) = C₀[a]'ha_lt := by
      simp only [hrot, List.getElem_rotate, Nat.zero_add, Nat.mod_eq_of_lt ha_lt]
    rw [hget]; exact ha_I
  · have hget : (C.rotate (r₀ + a))[(b - a) % C.length]'(by simp; exact Nat.mod_lt _ hCpos) =
        C₀[b % C.length]'(by rw [hC₀len]; exact Nat.mod_lt _ hCpos) := by
      simp only [hrot, List.getElem_rotate]
      congr 1
      rw [hC₀len, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : b - a + a = b := by omega
      rw [this]
    rw [hget]
    rcases hb_or with hbeq | ⟨hb_lt, hb_I⟩
    · have h0 : C₀[b % C.length]'(by rw [hC₀len]; exact Nat.mod_lt _ hCpos) = C₀[0]'(by omega) := by
        congr 1; rw [hbeq, Nat.mod_self]
      rw [h0]; exact hC₀0
    · have hb_mod : C₀[b % C.length]'(by rw [hC₀len]; exact Nat.mod_lt _ hCpos) = C₀[b]'hb_lt := by
        congr 1; exact Nat.mod_eq_of_lt (by omega : b < C.length)
      rw [hb_mod]; exact hb_I
  · have hget : (C.rotate (r₀ + a))[(iu - a) % C.length]'(by simp; exact Nat.mod_lt _ hCpos) =
        C₀[iu]'hiu_lt := by
      simp only [hrot, List.getElem_rotate, Nat.mod_eq_of_lt (by omega : iu - a < C.length)]
      congr 1
      have : iu - a + a = iu := by omega
      rw [this, Nat.mod_eq_of_lt hiu_lt]
    rw [hget]; exact hiu_eq
  · intro i hi hi0 hiL hmem
    have hi_add_lt : a + i < C₀.length := by omega
    have hget : (C.rotate (r₀ + a))[i]'hi = C₀[a + i]'hi_add_lt := by
      simp only [hrot, List.getElem_rotate]
      congr 1
      rw [Nat.add_comm, Nat.mod_eq_of_lt hi_add_lt]
    rw [hget] at hmem
    by_cases hlt_iu : a + i < iu
    · have hin : a + i ∈ leftI := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_iu, hi_add_lt, hmem⟩
      have := Finset.le_max' leftI (a + i) hin
      change a + i ≤ a at this
      omega
    · by_cases heq_iu : a + i = iu
      · exact huI (by simpa [heq_iu, hiu_eq] using hmem)
      · have hin : a + i ∈ rightI := Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by omega, Or.inr ⟨hi_add_lt, hmem⟩⟩
        have := Finset.min'_le rightI (a + i) hin
        change b ≤ a + i at this
        omega
  · intro hI2
    have hLt : b - a < C.length := by
      by_contra hge
      have ha0 : a = 0 := by omega
      have hb_eq : b = C.length := by omega
      -- Then NO vertex in `C₀[1..C.length-1]` is in `I`, forcing `I ⊆ {C₀[0]}`, contradicting `|I| ≥ 2`!
      have hsub1 : I ⊆ {C₀[0]'(by omega)} := by
        intro w hwI
        have hwC₀ : w ∈ C₀ := List.mem_rotate.mpr (List.mem_toFinset.mp (hI_sub hwI))
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwC₀
        by_cases hj0 : j = 0
        · subst hj0; simp
        · exfalso
          by_cases hlt_iu : j < iu
          · have hin : j ∈ leftI := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_iu, hj, hwI⟩
            have := Finset.le_max' leftI j hin; change j ≤ a at this; omega
          · by_cases heq_iu : j = iu
            · exact huI (by simpa [heq_iu, hiu_eq] using hwI)
            · have hin : j ∈ rightI := Finset.mem_filter.mpr
                ⟨Finset.mem_range.mpr (by omega), by omega, Or.inr ⟨hj, hwI⟩⟩
              have := Finset.min'_le rightI j hin; change b ≤ j at this; omega
      have hcard1 := Finset.card_le_card hsub1
      simp at hcard1; omega
    refine ⟨hLt, ?_⟩
    intro heq
    have hRnodup : (C.rotate (r₀ + a)).Nodup := (hC.rotate (r₀ + a)).2.1
    have := (List.Nodup.getElem_inj_iff hRnodup).mp heq
    rw [Nat.mod_eq_of_lt hLt] at this
    omega

/-- Given a simple cycle `C` and a subset `I ⊆ C.toFinset` with `I.card ≥ 2`, assign to every
vertex `u ∈ C.toFinset \ I` the unordered endpoint pair `segPair C I u : Sym2 V` of its open
segment of `C - I`. -/
noncomputable def segPair (C : List V) (hC : IsSimpleCycle G C)
    (I : Finset V) (hI_sub : I ⊆ C.toFinset) (hI2 : 2 ≤ I.card)
    (u : V) (huC : u ∈ C) (huI : u ∉ I) : Sym2 V :=
  let h := exists_cycle_segment_of_mem_sdiff hC hI_sub (Finset.card_pos.mp (by omega)) huC huI
  let r := Classical.choose h
  let L := Classical.choose (Classical.choose_spec h)
  let hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
  have hLt : L < C.length := (hspec.2.2.2.2.2.2.2 hI2).1
  s((C.rotate r)[0]'(by have := hC.1; simp; omega), (C.rotate r)[L]'(by simp; omega))

end Lemma13

/-- **Lemma 1.3(1) (`two_longest_cycles_inter_ge_three`):**
In a `3`-connected finite graph `G`, any two longest cycles `C₁, C₂` with `C₁.toFinset ≠ C₂.toFinset`
intersect in at least `3` vertices: `3 ≤ (C₁.toFinset ∩ C₂.toFinset).card`. -/
theorem two_longest_cycles_inter_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h3 : IsKVertexConnected G 3)
    {C₁ C₂ : List V} (hC₁ : IsSimpleCycle G C₁) (hC₂ : IsSimpleCycle G C₂)
    (ht₁ : C₁.length = circumference G) (ht₂ : C₂.length = circumference G)
    (hne_set : C₁.toFinset ≠ C₂.toFinset) :
    3 ≤ (C₁.toFinset ∩ C₂.toFinset).card := by
  set I := C₁.toFinset ∩ C₂.toFinset
  set A₁ := C₁.toFinset \ I
  set A₂ := C₂.toFinset \ I
  -- Both `A₁` and `A₂` are nonempty (same cardinality `t - |I| > 0`).
  have hA₁_card : A₁.card = circumference G - I.card := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_left, List.toFinset_card_of_nodup hC₁.2.1, ht₁]
  have hA₂_card : A₂.card = circumference G - I.card := by
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, List.toFinset_card_of_nodup hC₂.2.1, ht₂]
  have hI_lt_t : I.card < circumference G := by
    by_contra hge
    have h1 : I.card = C₁.toFinset.card := le_antisymm (Finset.card_le_card Finset.inter_subset_left)
      (by rw [List.toFinset_card_of_nodup hC₁.2.1, ht₁]; omega)
    have h2 : I.card = C₂.toFinset.card := le_antisymm (Finset.card_le_card Finset.inter_subset_right)
      (by rw [List.toFinset_card_of_nodup hC₂.2.1, ht₂]; omega)
    have heq1 : I = C₁.toFinset := Finset.eq_of_subset_of_card_le Finset.inter_subset_left h1.ge
    have heq2 : I = C₂.toFinset := Finset.eq_of_subset_of_card_le Finset.inter_subset_right h2.ge
    exact hne_set (heq1.symm.trans heq2)
  have hA₁_ne : A₁.Nonempty := Finset.card_pos.mp (by omega)
  have hA₂_ne : A₂.Nonempty := Finset.card_pos.mp (by omega)
  by_contra hlt3
  have hcases : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · -- Case `|I| = 0`: `C₁` and `C₂` are vertex-disjoint; `κ(G) ≥ 3` gives `2` disjoint minimal
    -- `(C₁, C₂)`-paths via Menger!
    have hIempty : I = ∅ := Finset.card_eq_zero.mp h0
    have hsep2 : ∀ S : Finset V, IsABSeparator G C₁.toFinset C₂.toFinset S → 2 ≤ S.card := by
      intro S hS
      by_contra hSlt
      have hpre := h3.2 S (by omega)
      -- Since `C₁.length ≥ 3 > 1 ≥ S.card`, pick `u ∈ C₁ \ S` and `v ∈ C₂ \ S`.
      have h1 : ∃ u ∈ C₁.toFinset, u ∉ S := by
        have hlt : S.card < C₁.toFinset.card := by
          rw [List.toFinset_card_of_nodup hC₁.2.1]; have := hC₁.1; omega
        obtain ⟨u, hu, huS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨u, hu, huS⟩
      have h2 : ∃ v ∈ C₂.toFinset, v ∉ S := by
        have hlt : S.card < C₂.toFinset.card := by
          rw [List.toFinset_card_of_nodup hC₂.2.1]; have := hC₂.1; omega
        obtain ⟨v, hv, hvS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨v, hv, hvS⟩
      obtain ⟨u, huC₁, huS⟩ := h1
      obtain ⟨v, hvC₂, hvS⟩ := h2
      obtain ⟨p⟩ := hpre ⟨u, huS⟩ ⟨v, hvS⟩
      let fS : G.induce (Sᶜ : Set V) →g G := { toFun := Subtype.val, map_rel' := id }
      obtain ⟨z, hzw, hzS⟩ := hS.hits_walk huC₁ hvC₂ (p.map fS)
      have hzw' : z ∈ p.support.map Subtype.val := (Walk.support_map fS p) ▸ hzw
      rw [List.mem_map] at hzw'
      obtain ⟨⟨w, hwS⟩, _, hweq⟩ := hzw'
      exact hwS ((show w = z from hweq) ▸ hzS)
    obtain ⟨Ps, hPs_ab, hPs_disj⟩ := menger_vertex_transversal G C₁.toFinset C₂.toFinset 2 hsep2
    obtain ⟨P₀, hP₀_ab, hP₀_sub, hP₀_noA, hP₀_noB⟩ := (hPs_ab 0).exists_minimal_subpath
    obtain ⟨P₁, hP₁_ab, hP₁_sub, hP₁_noA, hP₁_noB⟩ := (hPs_ab 1).exists_minimal_subpath
    have hP₀P₁_disj : List.Disjoint P₀ P₁ :=
      fun x hx0 hx1 => hPs_disj 0 1 (by decide) (hP₀_sub x hx0) (hP₁_sub x hx1)
    -- Rotate `C₁` so `P₀.head` is at index `1` (`C₁[1]`) and `P₁.head` is at some `p₂ ≠ 1`,
    -- or simply rotate so `C₁[0]` is a third vertex distinct from `P₀.head, P₁.head` (exists since `t ≥ 3`)!
    have hdisjC : ∀ x ∈ C₁, x ∉ C₂ := fun x hx1 hx2 => by
      have : x ∈ I := Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hx1, List.mem_toFinset.mpr hx2⟩
      rw [hIempty] at this; exact Finset.notMem_empty _ this
    have hex_z1 : ∃ z ∈ C₁.toFinset, z ≠ P₀.head hP₀_ab.1.1 ∧ z ≠ P₁.head hP₁_ab.1.1 := by
      have hlt : ({P₀.head hP₀_ab.1.1, P₁.head hP₁_ab.1.1} : Finset V).card < C₁.toFinset.card := by
        have hle2 := Finset.card_le_two (a := P₀.head hP₀_ab.1.1) (b := P₁.head hP₁_ab.1.1)
        rw [List.toFinset_card_of_nodup hC₁.2.1]; have := hC₁.1; omega
      obtain ⟨z, hz, hznot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hznot
      exact ⟨z, hz, hznot.1, hznot.2⟩
    have hex_z2 : ∃ z ∈ C₂.toFinset, z ≠ P₀.getLast hP₀_ab.1.1 ∧ z ≠ P₁.getLast hP₁_ab.1.1 := by
      have hlt : ({P₀.getLast hP₀_ab.1.1, P₁.getLast hP₁_ab.1.1} : Finset V).card < C₂.toFinset.card := by
        have hle2 := Finset.card_le_two (a := P₀.getLast hP₀_ab.1.1) (b := P₁.getLast hP₁_ab.1.1)
        rw [List.toFinset_card_of_nodup hC₂.2.1]; have := hC₂.1; omega
      obtain ⟨z, hz, hznot⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hznot
      exact ⟨z, hz, hznot.1, hznot.2⟩
    obtain ⟨z₁, hz₁, hz₁0, hz₁1⟩ := hex_z1
    obtain ⟨z₂, hz₂, hz₂0, hz₂1⟩ := hex_z2
    obtain ⟨r₁, hr₁, hr₁_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hz₁)
    obtain ⟨r₂, hr₂, hr₂_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hz₂)
    set R₁ := C₁.rotate r₁
    set R₂ := C₂.rotate r₂
    have hR₁ : IsSimpleCycle G R₁ := hC₁.rotate r₁
    have hR₂ : IsSimpleCycle G R₂ := hC₂.rotate r₂
    have hR₁0 : R₁[0]'(by have := hR₁.1; omega) = z₁ := by
      have h1 : R₁[0]'(by have := hR₁.1; omega) = C₁[(0 + r₁) % C₁.length]'(Nat.mod_lt _ (by omega)) :=
        List.getElem_rotate C₁ r₁ 0 (by rw [List.length_rotate]; omega)
      simpa [Nat.mod_eq_of_lt hr₁, hr₁_eq] using h1
    have hR₂0 : R₂[0]'(by have := hR₂.1; omega) = z₂ := by
      have h1 : R₂[0]'(by have := hR₂.1; omega) = C₂[(0 + r₂) % C₂.length]'(Nat.mod_lt _ (by omega)) :=
        List.getElem_rotate C₂ r₂ 0 (by rw [List.length_rotate]; omega)
      simpa [Nat.mod_eq_of_lt hr₂, hr₂_eq] using h1
    obtain ⟨p₀, hp₀_lt, hp₀_eq⟩ := List.getElem_of_mem (List.mem_rotate.mpr (List.mem_toFinset.mp hP₀_ab.2.choose_spec.1))
    obtain ⟨p₁, hp₁_lt, hp₁_eq⟩ := List.getElem_of_mem (List.mem_rotate.mpr (List.mem_toFinset.mp hP₁_ab.2.choose_spec.1))
    obtain ⟨q₀, hq₀_lt, hq₀_eq⟩ := List.getElem_of_mem (List.mem_rotate.mpr (List.mem_toFinset.mp hP₀_ab.2.choose_spec.2))
    obtain ⟨q₁, hq₁_lt, hq₁_eq⟩ := List.getElem_of_mem (List.mem_rotate.mpr (List.mem_toFinset.mp hP₁_ab.2.choose_spec.2))
    have hp₀_pos : 0 < p₀ := by
      by_contra h
      have : p₀ = 0 := by omega
      subst this; exact hz₁0 (hR₁0.symm.trans hp₀_eq)
    have hp₁_pos : 0 < p₁ := by
      by_contra h
      have : p₁ = 0 := by omega
      subst this; exact hz₁1 (hR₁0.symm.trans hp₁_eq)
    have hq₀_pos : 0 < q₀ := by
      by_contra h
      have : q₀ = 0 := by omega
      subst this; exact hz₂0 (hR₂0.symm.trans hq₀_eq)
    have hq₁_pos : 0 < q₁ := by
      by_contra h
      have : q₁ = 0 := by omega
      subst this; exact hz₂1 (hR₂0.symm.trans hq₁_eq)
    have hp_ne : p₀ ≠ p₁ := by
      intro heq; subst heq
      exact hP₀P₁_disj (List.head_mem _) (by rw [← hp₀_eq, hp₁_eq]; exact List.head_mem _)
    have hq_ne : q₀ ≠ q₁ := by
      intro heq; subst heq
      exact hP₀P₁_disj (List.getLast_mem _) (by rw [← hq₀_eq, hq₁_eq]; exact List.getLast_mem _)
    have hP₀int : ∀ i (hi : i < P₀.length), 0 < i → i + 1 < P₀.length → P₀[i]'hi ∉ R₁ ∧ P₀[i]'hi ∉ R₂ :=
      fun i hi hi0 hi1 => ⟨fun h => hP₀_noA i hi hi0 (List.mem_toFinset.mpr (List.mem_rotate.mp h)),
                           fun h => hP₀_noB i hi hi1 (List.mem_toFinset.mpr (List.mem_rotate.mp h))⟩
    have hP₁int : ∀ i (hi : i < P₁.length), 0 < i → i + 1 < P₁.length → P₁[i]'hi ∉ R₁ ∧ P₁[i]'hi ∉ R₂ :=
      fun i hi hi0 hi1 => ⟨fun h => hP₁_noA i hi hi0 (List.mem_toFinset.mpr (List.mem_rotate.mp h)),
                           fun h => hP₁_noB i hi hi1 (List.mem_toFinset.mpr (List.mem_rotate.mp h))⟩
    -- Helper: if `p_a < p_b` and `q_a < q_b`, `no_two_paths_same_segment_oriented` finishes directly;
    -- if `q_b < q_a`, use `R₂.reverse.rotate (R₂.length - 1)` to keep `z₂` at index 0.
    have hfinish : ∀ {Q₁ Q₂ : List V} (hQ₁ : IsSimplePath G Q₁) (hQ₂ : IsSimplePath G Q₂)
        (_ : List.Disjoint Q₁ Q₂)
        {a₁ a₂ b₁ b₂ : ℕ} (_ : 0 < a₁) (_ : a₁ < a₂) (ha₂ : a₂ < R₁.length)
        (_ : 0 < b₁) (_ : 0 < b₂) (_ : b₁ ≠ b₂) (hb₁ : b₁ < R₂.length) (hb₂ : b₂ < R₂.length)
        (_ : Q₁.head hQ₁.1 = R₁[a₁]'(by omega)) (_ : Q₁.getLast hQ₁.1 = R₂[b₁]'hb₁)
        (_ : Q₂.head hQ₂.1 = R₁[a₂]'ha₂) (_ : Q₂.getLast hQ₂.1 = R₂[b₂]'hb₂)
        (_ : ∀ i (hi : i < Q₁.length), 0 < i → i + 1 < Q₁.length → Q₁[i]'hi ∉ R₁ ∧ Q₁[i]'hi ∉ R₂)
        (_ : ∀ i (hi : i < Q₂.length), 0 < i → i + 1 < Q₂.length → Q₂[i]'hi ∉ R₁ ∧ Q₂[i]'hi ∉ R₂),
        False := by
      intro Q₁ Q₂ hQ₁ hQ₂ hQ12 a₁ a₂ b₁ b₂ ha₁0 ha12 ha₂ hb₁0 hb₂0 hbne hb₁ hb₂ h1h h1l h2h h2l h1i h2i
      by_cases hblt : b₁ < b₂
      · exact no_two_paths_same_segment_oriented hR₁ hR₂ (by simpa [R₁] using ht₁) (by simpa [R₂] using ht₂)
          ha₁0 ha12 ha₂ hb₁0 hblt hb₂
          (fun i hi _ _ h => hdisjC _ (List.mem_rotate.mp (List.getElem_mem hi)) (List.mem_rotate.mp h))
          (fun j hj _ _ h => hdisjC _ (List.mem_rotate.mp h) (List.mem_rotate.mp (List.getElem_mem hj)))
          hQ₁ hQ₂ hQ12 h1h h1l h2h h2l h1i h2i
      · -- Reverse `R₂` and rotate by `R₂.length - 1` so index `j` maps to `(R₂.length - j) % R₂.length`!
        let R₂' := R₂.reverse.rotate (R₂.length - 1)
        have hR₂' : IsSimpleCycle G R₂' := hR₂.reverse.rotate (R₂.length - 1)
        have hR₂'len : R₂'.length = R₂.length := by simp [R₂']
        have hmem_R₂' : ∀ x, x ∈ R₂' ↔ x ∈ R₂ := fun x => by simp [R₂']
        have hget_R₂' : ∀ j (hj : j < R₂.length) (hj0 : 0 < j),
            R₂'[R₂.length - j]'(by rw [hR₂'len]; omega) = R₂[j]'hj := by
          intro j hj hj0
          simp only [R₂', List.getElem_rotate, List.length_reverse]
          have hmod : (R₂.length - j + (R₂.length - 1)) % R₂.length = R₂.length - 1 - j := by
            have : R₂.length - j + (R₂.length - 1) = (R₂.length - 1 - j) + R₂.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp only [hmod, List.getElem_reverse]
          congr 1; omega
        exact no_two_paths_same_segment_oriented hR₁ hR₂' (by simpa [R₁] using ht₁) (by simpa [R₂', R₂] using ht₂)
          ha₁0 ha12 ha₂ (by omega : 0 < R₂.length - b₁) (by omega : R₂.length - b₁ < R₂.length - b₂)
          (by rw [hR₂'len]; omega)
          (fun i hi _ _ h => hdisjC _ (List.mem_rotate.mp (List.getElem_mem hi)) (List.mem_rotate.mp ((hmem_R₂' _).mp h)))
          (fun j hj _ _ h => hdisjC _ (List.mem_rotate.mp h) (List.mem_rotate.mp ((hmem_R₂' _).mp (List.getElem_mem hj))))
          hQ₁ hQ₂ hQ12 h1h (by rw [h1l, hget_R₂' b₁ hb₁ hb₁0]) h2h (by rw [h2l, hget_R₂' b₂ hb₂ hb₂0])
          (fun i hi h0 h1 => ⟨(h1i i hi h0 h1).1, fun h => (h1i i hi h0 h1).2 ((hmem_R₂' _).mp h)⟩)
          (fun i hi h0 h1 => ⟨(h2i i hi h0 h1).1, fun h => (h2i i hi h0 h1).2 ((hmem_R₂' _).mp h)⟩)
    rcases (by omega : p₀ < p₁ ∨ p₁ < p₀) with hlt | hlt
    · exact hfinish hP₀_ab.1 hP₁_ab.1 hP₀P₁_disj hp₀_pos hlt hp₁_lt hq₀_pos hq₁_pos hq_ne hq₀_lt hq₁_lt
        hp₀_eq.symm hq₀_eq.symm hp₁_eq.symm hq₁_eq.symm hP₀int hP₁int
    · exact hfinish hP₁_ab.1 hP₀_ab.1 (fun x h1 h2 => hP₀P₁_disj h2 h1) hp₁_pos hlt hp₀_lt hq₁_pos hq₀_pos hq_ne.symm hq₁_lt hq₀_lt
        hp₁_eq.symm hq₁_eq.symm hp₀_eq.symm hq₀_eq.symm hP₁int hP₀int
  · -- Case `|I| = 1`, say `I = {z}`: `G - {z}` is `2`-connected, so Menger gives `2` disjoint
    -- minimal `(A₁, A₂)`-paths in `G - {z}`!
    obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp h1
    have hzC₁ : z ∈ C₁ := List.mem_toFinset.mp (Finset.inter_subset_left (hz_eq ▸ Finset.mem_singleton_self z))
    have hzC₂ : z ∈ C₂ := List.mem_toFinset.mp (Finset.inter_subset_right (hz_eq ▸ Finset.mem_singleton_self z))
    let Gz := G.induce (({z} : Finset V)ᶜ : Set V)
    let A₁' : Finset {x : V // x ∉ ({z} : Finset V)} := Finset.univ.filter (fun x => x.1 ∈ A₁)
    let A₂' : Finset {x : V // x ∉ ({z} : Finset V)} := Finset.univ.filter (fun x => x.1 ∈ A₂)
    have hA₁'_card : 2 ≤ A₁'.card := by
      have heq : A₁'.card = A₁.card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx; exact (Finset.mem_filter.mp hx).2
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro a ha
          have haz : a ∉ ({z} : Finset V) := by
            rw [← hz_eq]; exact (Finset.mem_sdiff.mp ha).2
          exact ⟨⟨a, haz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
      rw [heq, hA₁_card, h1]; have := hC₁.1; omega
    have hA₂'_card : 2 ≤ A₂'.card := by
      have heq : A₂'.card = A₂.card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx; exact (Finset.mem_filter.mp hx).2
        · intro x₁ _ x₂ _ h; exact Subtype.ext h
        · intro a ha
          have haz : a ∉ ({z} : Finset V) := by
            rw [← hz_eq]; exact (Finset.mem_sdiff.mp ha).2
          exact ⟨⟨a, haz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
      rw [heq, hA₂_card, h1]; have := hC₂.1; omega
    have hsep2 : ∀ S' : Finset {x : V // x ∉ ({z} : Finset V)}, IsABSeparator Gz A₁' A₂' S' → 2 ≤ S'.card := by
      intro S' hS'
      by_contra hlt
      let S : Finset V := insert z (S'.image Subtype.val)
      have hScard : S.card < 3 := by
        have h1' : S.card ≤ (S'.image Subtype.val).card + 1 := Finset.card_insert_le _ _
        have h2' : (S'.image Subtype.val).card = S'.card := Finset.card_image_of_injective _ Subtype.val_injective
        omega
      have hpre := h3.2 S hScard
      obtain ⟨u, huA₁, huS'⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : S'.card < A₁'.card)
      obtain ⟨v, hvA₂, hvS'⟩ := Finset.exists_mem_notMem_of_card_lt_card (by omega : S'.card < A₂'.card)
      have huS : u.1 ∉ S := by
        simp only [S, Finset.mem_insert, Finset.mem_image, not_or]
        exact ⟨by simpa using u.2, fun ⟨w, hw, hwu⟩ => huS' (Subtype.ext hwu ▸ hw)⟩
      have hvS : v.1 ∉ S := by
        simp only [S, Finset.mem_insert, Finset.mem_image, not_or]
        exact ⟨by simpa using v.2, fun ⟨w, hw, hwv⟩ => hvS' (Subtype.ext hwv ▸ hw)⟩
      obtain ⟨p⟩ := hpre ⟨u.1, huS⟩ ⟨v.1, hvS⟩
      let f : G.induce (Sᶜ : Set V) →g Gz :=
        { toFun := fun x => ⟨x.1, fun hz => x.2 (by simp [S, Finset.mem_singleton.mp hz])⟩
          map_rel' := id }
      let hwalk : Gz.Walk u v := (p.map f).copy (Subtype.ext rfl) (Subtype.ext rfl)
      obtain ⟨w, hww, hwS'⟩ := hS'.hits_walk huA₁ hvA₂ hwalk
      simp only [hwalk, Walk.support_copy, Walk.support_map, List.mem_map] at hww
      obtain ⟨⟨y, hyS⟩, _, hyw⟩ := hww
      have : y = w.1 := congrArg Subtype.val hyw
      exact hyS (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨w, hwS', this.symm⟩))
    obtain ⟨Ps', hPs'_ab, hPs'_disj⟩ := menger_vertex_transversal Gz A₁' A₂' 2 hsep2
    obtain ⟨Q₀', hQ₀'_ab, hQ₀'_sub, hQ₀'_noA, hQ₀'_noB⟩ := (hPs'_ab 0).exists_minimal_subpath
    obtain ⟨Q₁', hQ₁'_ab, hQ₁'_sub, hQ₁'_noA, hQ₁'_noB⟩ := (hPs'_ab 1).exists_minimal_subpath
    let P₀ := Q₀'.map Subtype.val
    let P₁ := Q₁'.map Subtype.val
    have hP₀ : IsSimplePath G P₀ :=
      ⟨fun h => hQ₀'_ab.1.1 (List.map_eq_nil_iff.mp h), hQ₀'_ab.1.2.1.map Subtype.val_injective,
        fun i hi => by simp only [P₀, List.getElem_map]; exact hQ₀'_ab.1.2.2 i (by simpa [P₀] using hi)⟩
    have hP₁ : IsSimplePath G P₁ :=
      ⟨fun h => hQ₁'_ab.1.1 (List.map_eq_nil_iff.mp h), hQ₁'_ab.1.2.1.map Subtype.val_injective,
        fun i hi => by simp only [P₁, List.getElem_map]; exact hQ₁'_ab.1.2.2 i (by simpa [P₁] using hi)⟩
    have hP₀P₁_disj : List.Disjoint P₀ P₁ := by
      intro x hx0 hx1
      rw [List.mem_map] at hx0 hx1
      obtain ⟨a, ha, rfl⟩ := hx0; obtain ⟨b, hb, hab⟩ := hx1
      have hba : b = a := Subtype.ext hab
      subst hba
      exact hPs'_disj 0 1 (by decide) (hQ₀'_sub b ha) (hQ₁'_sub b hb)
    -- Rotate `C₁` and `C₂` so `z` sits at index `0` in both `R₁` and `R₂`!
    obtain ⟨r₁, hr₁, hr₁_eq⟩ := List.getElem_of_mem hzC₁
    obtain ⟨r₂, hr₂, hr₂_eq⟩ := List.getElem_of_mem hzC₂
    set R₁ := C₁.rotate r₁
    set R₂ := C₂.rotate r₂
    have hR₁ : IsSimpleCycle G R₁ := hC₁.rotate r₁
    have hR₂ : IsSimpleCycle G R₂ := hC₂.rotate r₂
    have hR₁0 : R₁[0]'(by have := hR₁.1; omega) = z := by
      have h1 : R₁[0]'(by have := hR₁.1; omega) = C₁[(0 + r₁) % C₁.length]'(Nat.mod_lt _ (by omega)) :=
        List.getElem_rotate C₁ r₁ 0 (by rw [List.length_rotate]; omega)
      simpa [Nat.mod_eq_of_lt hr₁, hr₁_eq] using h1
    have hR₂0 : R₂[0]'(by have := hR₂.1; omega) = z := by
      have h1 : R₂[0]'(by have := hR₂.1; omega) = C₂[(0 + r₂) % C₂.length]'(Nat.mod_lt _ (by omega)) :=
        List.getElem_rotate C₂ r₂ 0 (by rw [List.length_rotate]; omega)
      simpa [Nat.mod_eq_of_lt hr₂, hr₂_eq] using h1
    have hP₀_hdA : P₀.head hP₀.1 ∈ A₁ := by
      simp only [P₀, List.head_map]
      exact (Finset.mem_filter.mp hQ₀'_ab.2.choose_spec.1).2
    have hP₀_ltB : P₀.getLast hP₀.1 ∈ A₂ := by
      simp only [P₀, List.getLast_map]
      exact (Finset.mem_filter.mp hQ₀'_ab.2.choose_spec.2).2
    have hP₁_hdA : P₁.head hP₁.1 ∈ A₁ := by
      simp only [P₁, List.head_map]
      exact (Finset.mem_filter.mp hQ₁'_ab.2.choose_spec.1).2
    have hP₁_ltB : P₁.getLast hP₁.1 ∈ A₂ := by
      simp only [P₁, List.getLast_map]
      exact (Finset.mem_filter.mp hQ₁'_ab.2.choose_spec.2).2
    obtain ⟨p₀, hp₀_lt, hp₀_eq⟩ := List.getElem_of_mem (List.mem_rotate.mpr (List.mem_toFinset.mp (Finset.mem_sdiff.mp hP₀_hdA).1))
    obtain ⟨p₁, hp₁_lt, hp₁_eq⟩ := List.getElem_of_mem (List.mem_rotate.mpr (List.mem_toFinset.mp (Finset.mem_sdiff.mp hP₁_hdA).1))
    obtain ⟨q₀, hq₀_lt, hq₀_eq⟩ := List.getElem_of_mem (List.mem_rotate.mpr (List.mem_toFinset.mp (Finset.mem_sdiff.mp hP₀_ltB).1))
    obtain ⟨q₁, hq₁_lt, hq₁_eq⟩ := List.getElem_of_mem (List.mem_rotate.mpr (List.mem_toFinset.mp (Finset.mem_sdiff.mp hP₁_ltB).1))
    have hp₀_pos : 0 < p₀ := by
      by_contra h
      have : p₀ = 0 := by omega
      subst this
      exact (Finset.mem_sdiff.mp hP₀_hdA).2 (by rw [← hp₀_eq, hR₁0, hz_eq]; simp)
    have hp₁_pos : 0 < p₁ := by
      by_contra h
      have : p₁ = 0 := by omega
      subst this
      exact (Finset.mem_sdiff.mp hP₁_hdA).2 (by rw [← hp₁_eq, hR₁0, hz_eq]; simp)
    have hq₀_pos : 0 < q₀ := by
      by_contra h
      have : q₀ = 0 := by omega
      subst this
      exact (Finset.mem_sdiff.mp hP₀_ltB).2 (by rw [← hq₀_eq, hR₂0, hz_eq]; simp)
    have hq₁_pos : 0 < q₁ := by
      by_contra h
      have : q₁ = 0 := by omega
      subst this
      exact (Finset.mem_sdiff.mp hP₁_ltB).2 (by rw [← hq₁_eq, hR₂0, hz_eq]; simp)
    have hp_ne : p₀ ≠ p₁ := by
      intro heq; subst heq
      exact hP₀P₁_disj (List.head_mem _) (by rw [← hp₀_eq, hp₁_eq]; exact List.head_mem _)
    have hq_ne : q₀ ≠ q₁ := by
      intro heq; subst heq
      exact hP₀P₁_disj (List.getLast_mem _) (by rw [← hq₀_eq, hq₁_eq]; exact List.getLast_mem _)
    have hdisjR1 : ∀ i (hi : i < R₁.length), 0 < i → R₁[i]'hi ∉ R₂ := by
      intro i hi hi0 hmem
      have hinI : R₁[i]'hi ∈ I := Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (List.mem_rotate.mp (List.getElem_mem hi)),
         List.mem_toFinset.mpr (List.mem_rotate.mp hmem)⟩
      rw [hz_eq, Finset.mem_singleton] at hinI
      have := (List.Nodup.getElem_inj_iff hR₁.2.1).mp (hinI.trans hR₁0.symm)
      omega
    have hdisjR2 : ∀ j (hj : j < R₂.length), 0 < j → R₂[j]'hj ∉ R₁ := by
      intro j hj hj0 hmem
      have hinI : R₂[j]'hj ∈ I := Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (List.mem_rotate.mp hmem),
         List.mem_toFinset.mpr (List.mem_rotate.mp (List.getElem_mem hj))⟩
      rw [hz_eq, Finset.mem_singleton] at hinI
      have := (List.Nodup.getElem_inj_iff hR₂.2.1).mp (hinI.trans hR₂0.symm)
      omega
    have hP₀int : ∀ i (hi : i < P₀.length), 0 < i → i + 1 < P₀.length → P₀[i]'hi ∉ R₁ ∧ P₀[i]'hi ∉ R₂ := by
      intro i hi hi0 hi1
      have hi' : i < Q₀'.length := by simpa [P₀] using hi
      have hget : P₀[i]'hi = (Q₀'[i]'hi').1 := by simp [P₀]
      rw [hget]
      have hne_z : (Q₀'[i]'hi').1 ∉ I := by rw [hz_eq]; exact (Q₀'[i]'hi').2
      constructor
      · intro h
        exact hQ₀'_noA i hi' hi0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_rotate.mp h), hne_z⟩⟩)
      · intro h
        exact hQ₀'_noB i hi' (by simpa [P₀] using hi1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_rotate.mp h), hne_z⟩⟩)
    have hP₁int : ∀ i (hi : i < P₁.length), 0 < i → i + 1 < P₁.length → P₁[i]'hi ∉ R₁ ∧ P₁[i]'hi ∉ R₂ := by
      intro i hi hi0 hi1
      have hi' : i < Q₁'.length := by simpa [P₁] using hi
      have hget : P₁[i]'hi = (Q₁'[i]'hi').1 := by simp [P₁]
      rw [hget]
      have hne_z : (Q₁'[i]'hi').1 ∉ I := by rw [hz_eq]; exact (Q₁'[i]'hi').2
      constructor
      · intro h
        exact hQ₁'_noA i hi' hi0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_rotate.mp h), hne_z⟩⟩)
      · intro h
        exact hQ₁'_noB i hi' (by simpa [P₁] using hi1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_rotate.mp h), hne_z⟩⟩)
    have hfinish : ∀ {Q₁ Q₂ : List V} (hQ₁ : IsSimplePath G Q₁) (hQ₂ : IsSimplePath G Q₂)
        (_ : List.Disjoint Q₁ Q₂)
        {a₁ a₂ b₁ b₂ : ℕ} (_ : 0 < a₁) (_ : a₁ < a₂) (ha₂ : a₂ < R₁.length)
        (_ : 0 < b₁) (_ : 0 < b₂) (_ : b₁ ≠ b₂) (hb₁ : b₁ < R₂.length) (hb₂ : b₂ < R₂.length)
        (_ : Q₁.head hQ₁.1 = R₁[a₁]'(by omega)) (_ : Q₁.getLast hQ₁.1 = R₂[b₁]'hb₁)
        (_ : Q₂.head hQ₂.1 = R₁[a₂]'ha₂) (_ : Q₂.getLast hQ₂.1 = R₂[b₂]'hb₂)
        (_ : ∀ i (hi : i < Q₁.length), 0 < i → i + 1 < Q₁.length → Q₁[i]'hi ∉ R₁ ∧ Q₁[i]'hi ∉ R₂)
        (_ : ∀ i (hi : i < Q₂.length), 0 < i → i + 1 < Q₂.length → Q₂[i]'hi ∉ R₁ ∧ Q₂[i]'hi ∉ R₂),
        False := by
      intro Q₁ Q₂ hQ₁ hQ₂ hQ12 a₁ a₂ b₁ b₂ ha₁0 ha12 ha₂ hb₁0 hb₂0 hbne hb₁ hb₂ h1h h1l h2h h2l h1i h2i
      by_cases hblt : b₁ < b₂
      · exact no_two_paths_same_segment_oriented hR₁ hR₂ (by simpa [R₁] using ht₁) (by simpa [R₂] using ht₂)
          ha₁0 ha12 ha₂ hb₁0 hblt hb₂
          (fun i hi hlo _ => hdisjR1 i hi (by omega))
          (fun j hj hlo _ => hdisjR2 j hj (by omega))
          hQ₁ hQ₂ hQ12 h1h h1l h2h h2l h1i h2i
      · let R₂' := R₂.reverse.rotate (R₂.length - 1)
        have hR₂' : IsSimpleCycle G R₂' := hR₂.reverse.rotate (R₂.length - 1)
        have hR₂'len : R₂'.length = R₂.length := by simp [R₂']
        have hmem_R₂' : ∀ x, x ∈ R₂' ↔ x ∈ R₂ := fun x => by simp [R₂']
        have hget_R₂' : ∀ j (hj : j < R₂.length) (hj0 : 0 < j),
            R₂'[R₂.length - j]'(by rw [hR₂'len]; omega) = R₂[j]'hj := by
          intro j hj hj0
          simp only [R₂', List.getElem_rotate, List.length_reverse]
          have hmod : (R₂.length - j + (R₂.length - 1)) % R₂.length = R₂.length - 1 - j := by
            have : R₂.length - j + (R₂.length - 1) = (R₂.length - 1 - j) + R₂.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp only [hmod, List.getElem_reverse]
          congr 1; omega
        exact no_two_paths_same_segment_oriented hR₁ hR₂' (by simpa [R₁] using ht₁) (by simpa [R₂', R₂] using ht₂)
          ha₁0 ha12 ha₂ (by omega : 0 < R₂.length - b₁) (by omega : R₂.length - b₁ < R₂.length - b₂)
          (by rw [hR₂'len]; omega)
          (fun i hi hlo _ h => hdisjR1 i hi (by omega) ((hmem_R₂' _).mp h))
          (fun j hj hlo hhi h => by
            have hidx_pos : 0 < R₂.length - j := by rw [hR₂'len] at hj; omega
            have hidx_lt : R₂.length - j < R₂.length := by omega
            have h1 := hget_R₂' (R₂.length - j) hidx_lt hidx_pos
            have hsub : R₂.length - (R₂.length - j) = j := by rw [hR₂'len] at hj; omega
            simp only [hsub] at h1
            exact hdisjR2 (R₂.length - j) hidx_lt hidx_pos (h1 ▸ h))
          hQ₁ hQ₂ hQ12 h1h (by rw [h1l, hget_R₂' b₁ hb₁ hb₁0]) h2h (by rw [h2l, hget_R₂' b₂ hb₂ hb₂0])
          (fun i hi h0 h1 => ⟨(h1i i hi h0 h1).1, fun h => (h1i i hi h0 h1).2 ((hmem_R₂' _).mp h)⟩)
          (fun i hi h0 h1 => ⟨(h2i i hi h0 h1).1, fun h => (h2i i hi h0 h1).2 ((hmem_R₂' _).mp h)⟩)
    rcases (by omega : p₀ < p₁ ∨ p₁ < p₀) with hlt | hlt
    · exact hfinish hP₀ hP₁ hP₀P₁_disj hp₀_pos hlt hp₁_lt hq₀_pos hq₁_pos hq_ne hq₀_lt hq₁_lt
        hp₀_eq.symm hq₀_eq.symm hp₁_eq.symm hq₁_eq.symm hP₀int hP₁int
    · exact hfinish hP₁ hP₀ (fun x h1 h2 => hP₀P₁_disj h2 h1) hp₁_pos hlt hp₀_lt hq₁_pos hq₀_pos hq_ne.symm hq₁_lt hq₀_lt
        hp₁_eq.symm hq₁_eq.symm hp₀_eq.symm hq₀_eq.symm hP₁int hP₀int
  · -- Case `|I| = 2`: `G - I` is connected, giving a minimal `(A₁, A₂)`-path `P` in `G - I`,
    -- whose endpoints MUST lie in segments sharing the unique pair `I = {z₁, z₂}`!
    have hpre := h3.2 I (by omega)
    obtain ⟨u₀, hu₀⟩ := hA₁_ne
    obtain ⟨v₀, hv₀⟩ := hA₂_ne
    obtain ⟨p_walk⟩ := hpre ⟨u₀, (Finset.mem_sdiff.mp hu₀).2⟩ ⟨v₀, (Finset.mem_sdiff.mp hv₀).2⟩
    let GI := G.induce (Iᶜ : Set V)
    let A₁' : Finset {x : V // x ∉ (I : Set V)} := Finset.univ.filter (fun x => x.1 ∈ A₁)
    let A₂' : Finset {x : V // x ∉ (I : Set V)} := Finset.univ.filter (fun x => x.1 ∈ A₂)
    obtain ⟨Q', hQ'_ab, _⟩ := exists_isABPath_of_walk (G := GI) (A := A₁') (B := A₂') (S := ∅)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩) p_walk (by simp)
    obtain ⟨M', hM'_ab, _, hM'_noA, hM'_noB⟩ := hQ'_ab.exists_minimal_subpath
    let P := M'.map Subtype.val
    have hP : IsSimplePath G P :=
      ⟨fun h => hM'_ab.1.1 (List.map_eq_nil_iff.mp h), hM'_ab.1.2.1.map Subtype.val_injective,
        fun i hi => by simp only [P, List.getElem_map]; exact hM'_ab.1.2.2 i (by simpa [P] using hi)⟩
    set u := P.head hP.1
    set v := P.getLast hP.1
    have huA₁ : u ∈ A₁ := by
      simp only [u, P, List.head_map]; exact (Finset.mem_filter.mp hM'_ab.2.choose_spec.1).2
    have hvA₂ : v ∈ A₂ := by
      simp only [v, P, List.getLast_map]; exact (Finset.mem_filter.mp hM'_ab.2.choose_spec.2).2
    have hI_sub1 : I ⊆ C₁.toFinset := Finset.inter_subset_left
    have hI_sub2 : I ⊆ C₂.toFinset := Finset.inter_subset_right
    have hseg1 := exists_cycle_segment_of_mem_sdiff hC₁ hI_sub1
      (Finset.card_pos.mp (by omega)) (List.mem_toFinset.mp (Finset.mem_sdiff.mp huA₁).1) (Finset.mem_sdiff.mp huA₁).2
    have hseg2 := exists_cycle_segment_of_mem_sdiff hC₂ hI_sub2
      (Finset.card_pos.mp (by omega)) (List.mem_toFinset.mp (Finset.mem_sdiff.mp hvA₂).1) (Finset.mem_sdiff.mp hvA₂).2
    obtain ⟨r₁, L₁, p, hp0, hpL, _, h10I, h1LI, h1p_mod, h1int, h1ge2⟩ := hseg1
    obtain ⟨r₂, L₂, q, hq0, hqL, _, h20I, h2LI, h2q_mod, h2int, h2ge2⟩ := hseg2
    obtain ⟨hL₁_lt, h1_ne_mod⟩ := h1ge2 (by omega)
    obtain ⟨hL₂_lt, h2_ne_mod⟩ := h2ge2 (by omega)
    set R₁ := C₁.rotate r₁
    set R₂ := C₂.rotate r₂
    have hR₁ : IsSimpleCycle G R₁ := hC₁.rotate r₁
    have hR₂ : IsSimpleCycle G R₂ := hC₂.rotate r₂
    have hR₁len : R₁.length = C₁.length := List.length_rotate C₁ r₁
    have hR₂len : R₂.length = C₂.length := List.length_rotate C₂ r₂
    have h1L_I : R₁[L₁]'(by omega) ∈ I := by
      have h1 : R₁[L₁]'(by omega) = R₁[L₁ % C₁.length]'(by rw [hR₁len]; exact Nat.mod_lt _ (by omega)) := by
        congr 1; exact (Nat.mod_eq_of_lt hL₁_lt).symm
      rw [h1]; exact h1LI
    have h2L_I : R₂[L₂]'(by omega) ∈ I := by
      have h1 : R₂[L₂]'(by omega) = R₂[L₂ % C₂.length]'(by rw [hR₂len]; exact Nat.mod_lt _ (by omega)) := by
        congr 1; exact (Nat.mod_eq_of_lt hL₂_lt).symm
      rw [h1]; exact h2LI
    have h1_ne : R₁[0]'(by have := hR₁.1; omega) ≠ R₁[L₁]'(by omega) := by
      have h1 : R₁[L₁]'(by omega) = R₁[L₁ % C₁.length]'(by rw [hR₁len]; exact Nat.mod_lt _ (by omega)) := by
        congr 1; exact (Nat.mod_eq_of_lt hL₁_lt).symm
      rw [h1]; exact h1_ne_mod
    have h2_ne : R₂[0]'(by have := hR₂.1; omega) ≠ R₂[L₂]'(by omega) := by
      have h1 : R₂[L₂]'(by omega) = R₂[L₂ % C₂.length]'(by rw [hR₂len]; exact Nat.mod_lt _ (by omega)) := by
        congr 1; exact (Nat.mod_eq_of_lt hL₂_lt).symm
      rw [h1]; exact h2_ne_mod
    have h1p : R₁[p]'(by omega) = u := by
      have h1 : R₁[p]'(by omega) = R₁[p % C₁.length]'(by rw [hR₁len]; exact Nat.mod_lt _ (by omega)) := by
        congr 1; exact (Nat.mod_eq_of_lt (by omega : p < C₁.length)).symm
      rw [h1]; exact h1p_mod
    have h2q : R₂[q]'(by omega) = v := by
      have h1 : R₂[q]'(by omega) = R₂[q % C₂.length]'(by rw [hR₂len]; exact Nat.mod_lt _ (by omega)) := by
        congr 1; exact (Nat.mod_eq_of_lt (by omega : q < C₂.length)).symm
      rw [h1]; exact h2q_mod
    -- Since `|I| = 2`, `{R₁[0], R₁[L₁]} = I = {R₂[0], R₂[L₂]}`!
    have hI_eq1 : ({R₁[0]'(by have := hR₁.1; omega), R₁[L₁]'(by simp [R₁]; omega)} : Finset V) = I :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact h10I; exact h1L_I)
        (by rw [Finset.card_pair h1_ne, h2])
    have hI_eq2 : ({R₂[0]'(by have := hR₂.1; omega), R₂[L₂]'(by simp [R₂]; omega)} : Finset V) = I :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact h20I; exact h2L_I)
        (by rw [Finset.card_pair h2_ne, h2])
    have hmem20 : R₂[0]'(by have := hR₂.1; omega) ∈ ({R₁[0]'(by have := hR₁.1; omega), R₁[L₁]'(by simp [R₁]; omega)} : Finset V) := by
      rw [hI_eq1]; exact h20I
    have hPint : ∀ i (hi : i < P.length), 0 < i → i + 1 < P.length → P[i]'hi ∉ R₁ ∧ P[i]'hi ∉ R₂ := by
      intro i hi hi0 hi1
      have hi' : i < M'.length := by simpa [P] using hi
      have hget : P[i]'hi = (M'[i]'hi').1 := by simp [P]
      rw [hget]
      have hnotI : (M'[i]'hi').1 ∉ I := (M'[i]'hi').2
      constructor
      · intro h
        exact hM'_noA i hi' hi0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_rotate.mp h), hnotI⟩⟩)
      · intro h
        exact hM'_noB i hi' (by simpa [P] using hi1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_rotate.mp h), hnotI⟩⟩)
    have hdisj1 : ∀ i (hi : i < R₁.length), 0 < i → i < L₁ → R₁[i]'hi ∉ R₂ := fun i hi hi0 hiL hmem =>
      h1int i hi hi0 hiL (Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (List.mem_rotate.mp (List.getElem_mem hi)),
         List.mem_toFinset.mpr (List.mem_rotate.mp hmem)⟩)
    have hdisj2 : ∀ j (hj : j < R₂.length), 0 < j → j < L₂ → R₂[j]'hj ∉ R₁ := fun j hj hj0 hjL hmem =>
      h2int j hj hj0 hjL (Finset.mem_inter.mpr
        ⟨List.mem_toFinset.mpr (List.mem_rotate.mp hmem),
         List.mem_toFinset.mpr (List.mem_rotate.mp (List.getElem_mem hj))⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem20
    rcases hmem20 with hsame0 | hswap0
    · -- Same orientation: `R₁[0] = R₂[0]` and `R₁[L₁] = R₂[L₂]`.
      have hsameL : R₁[L₁]'(by simp [R₁]; omega) = R₂[L₂]'(by simp [R₂]; omega) := by
        have hmem2L : R₂[L₂]'(by simp [R₂]; omega) ∈ ({R₁[0]'(by have := hR₁.1; omega), R₁[L₁]'(by simp [R₁]; omega)} : Finset V) := by
          rw [hI_eq1]; exact h2L_I
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2L
        rcases hmem2L with h | h
        · exact absurd (hsame0.trans h.symm) h2_ne
        · exact h.symm
      exact no_path_between_same_endpoint_segments_oriented hR₁ hR₂
        (by simpa [R₁] using ht₁) (by simpa [R₂] using ht₂)
        (by simpa [R₁] using hL₁_lt) (by simpa [R₂] using hL₂_lt)
        hp0 hpL hq0 hqL hsame0.symm hsameL hdisj1 hdisj2 hP h1p.symm h2q.symm hPint
    · -- Opposite orientation: reverse `R₂` and rotate by `R₂.length - 1 - L₂` so `R₂[L₂]` moves to `0` and `R₂[0]` moves to `L₂`!
      have hswapL : R₂[L₂]'(by simp [R₂]; omega) = R₁[0]'(by have := hR₁.1; omega) := by
        have hmem2L : R₂[L₂]'(by simp [R₂]; omega) ∈ ({R₁[0]'(by have := hR₁.1; omega), R₁[L₁]'(by simp [R₁]; omega)} : Finset V) := by
          rw [hI_eq1]; exact h2L_I
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2L
        rcases hmem2L with h | h
        · exact h
        · exact absurd (hswap0.trans h.symm) h2_ne
      let R₂' := R₂.reverse.rotate (R₂.length - 1 - L₂)
      have hR₂' : IsSimpleCycle G R₂' := hR₂.reverse.rotate (R₂.length - 1 - L₂)
      have hR₂'len : R₂'.length = R₂.length := by simp [R₂']
      have hmem_R₂' : ∀ x, x ∈ R₂' ↔ x ∈ R₂ := fun x => by simp [R₂']
      have hget_R₂' : ∀ j (hj : j ≤ L₂),
          R₂'[j]'(by omega) = R₂[L₂ - j]'(by omega) := by
        intro j hj
        simp only [R₂', List.getElem_rotate, List.length_reverse]
        have hmod : (j + (R₂.length - 1 - L₂)) % R₂.length = R₂.length - 1 - (L₂ - j) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp only [hmod, List.getElem_reverse]
        congr 1; omega
      have h0' : R₁[0]'(by have := hR₁.1; omega) = R₂'[0]'(by have := hR₂'.1; omega) := by
        rw [hget_R₂' 0 (Nat.zero_le _)]; simpa using hswapL.symm
      have hL' : R₁[L₁]'(by simp [R₁]; omega) = R₂'[L₂]'(by rw [hR₂'len]; simpa [R₂] using hL₂_lt) := by
        rw [hget_R₂' L₂ le_rfl]; simpa using hswap0.symm
      have hq' : v = R₂'[L₂ - q]'(by rw [hR₂'len]; simp [R₂] at hL₂_lt ⊢; omega) := by
        rw [hget_R₂' (L₂ - q) (Nat.sub_le _ _)]
        have : L₂ - (L₂ - q) = q := by omega
        simpa [this] using h2q.symm
      exact no_path_between_same_endpoint_segments_oriented hR₁ hR₂'
        (by simpa [R₁] using ht₁) (by simpa [R₂', R₂] using ht₂)
        (by simpa [R₁] using hL₁_lt) (by rw [hR₂'len]; simpa [R₂] using hL₂_lt)
        hp0 hpL (by omega : 0 < L₂ - q) (by omega : L₂ - q < L₂)
        h0' hL'
        (fun i hi hi0 hiL h => hdisj1 i hi hi0 hiL ((hmem_R₂' _).mp h))
        (fun j hj hj0 hjL h => by
          rw [hget_R₂' j (by omega)] at h
          exact hdisj2 (L₂ - j) (by simp [R₂] at hL₂_lt ⊢; omega) (by omega) (by omega) h)
        hP h1p.symm hq'
        (fun i hi h0 h1 => ⟨(hPint i hi h0 h1).1, fun h => (hPint i hi h0 h1).2 ((hmem_R₂' _).mp h)⟩)

/-! ## Section 4: Lemma 1.4 — Elementary Separator Bound `s_elem(k)` & Multiplicity-2 Hitting -/

section Lemma14

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

theorem sElem_three : sElem 3 = 9 := rfl
theorem sElem_four : sElem 4 = 18 := rfl
theorem sElem_ge_five {k : ℕ} (hk : 5 ≤ k) : sElem k = k * (k + 1) := by
  unfold sElem
  split_ifs <;> omega

/-- Helper: the finset of unordered distinct pairs `{a, b}` (`a ≠ b`) inside a finset `I`. -/
def offDiagPairs (I : Finset V) : Finset (Sym2 V) :=
  I.offDiag.image (fun p => s(p.1, p.2))

omit [Fintype V] in
theorem card_offDiagPairs (I : Finset V) : (offDiagPairs I).card = I.card.choose 2 := by
  have h2 : 2 * (offDiagPairs I).card = I.offDiag.card := by
    have hfiber : ∀ e ∈ offDiagPairs I,
        (I.offDiag.filter (fun p : V × V => s(p.1, p.2) = e)).card = 2 := by
      intro e he
      rw [offDiagPairs, Finset.mem_image] at he
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := he
      rw [Finset.mem_offDiag] at hab
      have hset : I.offDiag.filter (fun p : V × V => s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨hab.2.1, hab.1, hab.2.2.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [hset, Finset.card_pair (fun h => hab.2.2 (congrArg Prod.fst h))]
    have hsum := Finset.card_eq_sum_card_fiberwise (f := fun p : V × V => s(p.1, p.2))
      (s := I.offDiag) (t := offDiagPairs I) (fun p hp => Finset.mem_image_of_mem _ hp)
    rw [Finset.sum_congr rfl hfiber] at hsum
    simpa [mul_comm] using hsum.symm
  rw [Finset.offDiag_card] at h2
  rw [Nat.choose_two_right]
  have hmul : I.card * (I.card - 1) = I.card * I.card - I.card := by
    rw [Nat.mul_sub_one]
  rw [← hmul] at h2
  have heven : Even (I.card * (I.card - 1)) := by
    rcases Nat.even_or_odd I.card with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m * (I.card - 1), by rw [hm]; ring⟩
    · have : I.card - 1 = 2 * m := by omega
      exact ⟨I.card * m, by rw [this]; ring⟩
  obtain ⟨q, hq⟩ := heven
  omega

omit [Fintype V] in
/-- Pure combinatorial bound on `|U₁| * |U₂| - |U₁ ∩ U₂|` when `U₁ ⊆ E₁`, `U₂ ⊆ E₂`,
`|E₁| ≤ k`, `|E₂| ≤ k`, and `E₁, E₂ ⊆ offDiagPairs I` (`|I| = k ≥ 3`):
bounded by `6` for `k = 3`, `14` for `k = 4`, and `k^2` for `k ≥ 5` (i.e., `sElem k - k`). -/
theorem forbidden_diag_product_bound {I : Finset V} {E₁ E₂ U₁ U₂ : Finset (Sym2 V)}
    (hk : 3 ≤ I.card)
    (hE₁_sub : E₁ ⊆ offDiagPairs I) (hE₂_sub : E₂ ⊆ offDiagPairs I)
    (hE₁_card : E₁.card ≤ I.card) (hE₂_card : E₂.card ≤ I.card)
    (hU₁ : U₁ ⊆ E₁) (hU₂ : U₂ ⊆ E₂) :
    U₁.card * U₂.card - (U₁ ∩ U₂).card ≤ sElem I.card - I.card := by
  have hU₁_le : U₁.card ≤ I.card := (Finset.card_le_card hU₁).trans hE₁_card
  have hU₂_le : U₂.card ≤ I.card := (Finset.card_le_card hU₂).trans hE₂_card
  by_cases h3 : I.card = 3
  · have hs : sElem I.card - I.card = 6 := by simp [h3, sElem]
    rw [hs]
    have hoff : (offDiagPairs I).card = 3 := by rw [card_offDiagPairs, h3]; decide
    by_cases hfull : U₁.card = 3 ∧ U₂.card = 3
    · have h1 : U₁ = offDiagPairs I := Finset.eq_of_subset_of_card_le (hU₁.trans hE₁_sub) (by omega)
      have h2 : U₂ = offDiagPairs I := Finset.eq_of_subset_of_card_le (hU₂.trans hE₂_sub) (by omega)
      rw [h1, h2, Finset.inter_self, hoff]
    · have hsub_le := Nat.sub_le (U₁.card * U₂.card) (U₁ ∩ U₂).card
      have : U₁.card ≤ 2 ∨ U₂.card ≤ 2 := by omega
      rcases this with h | h <;> nlinarith
  · by_cases h4 : I.card = 4
    · have hs : sElem I.card - I.card = 14 := by simp [h4, sElem]
      rw [hs]
      have hoff : (offDiagPairs I).card = 6 := by rw [card_offDiagPairs, h4]; decide
      by_cases hfull : U₁.card = 4 ∧ U₂.card = 4
      · have hunion_le : (U₁ ∪ U₂).card ≤ 6 :=
          (Finset.card_le_card (Finset.union_subset (hU₁.trans hE₁_sub) (hU₂.trans hE₂_sub))).trans hoff.le
        have hie := Finset.card_union_add_card_inter U₁ U₂
        rw [hfull.1, hfull.2] at hie ⊢
        omega
      · have hsub_le := Nat.sub_le (U₁.card * U₂.card) (U₁ ∩ U₂).card
        have : U₁.card ≤ 3 ∨ U₂.card ≤ 3 := by omega
        rcases this with h | h <;> nlinarith
    · have hge5 : 5 ≤ I.card := by omega
      rw [sElem_ge_five hge5]
      have hsub : I.card * (I.card + 1) - I.card = I.card * I.card := by
        have : I.card * (I.card + 1) = I.card * I.card + I.card := by ring
        omega
      rw [hsub]
      calc U₁.card * U₂.card - (U₁ ∩ U₂).card ≤ U₁.card * U₂.card := Nat.sub_le _ _
        _ ≤ I.card * I.card := Nat.mul_le_mul hU₁_le hU₂_le

omit [Fintype V] in
/-- The set of segment endpoint pairs of a simple cycle `C` cut by a subset `I ⊆ C.toFinset`
(`|I| ≥ 3`) has cardinality at most `|I|` (and every pair lies in `offDiagPairs I`). -/
theorem cycle_segment_endpoints_card_le {C : List V} (hC : IsSimpleCycle G C)
    {I : Finset V} (hI_sub : I ⊆ C.toFinset) (hI3 : 3 ≤ I.card) :
    let E : Finset (Sym2 V) :=
      (C.toFinset \ I).attach.image (fun ⟨u, hu⟩ =>
        segPair C hC I hI_sub (by omega) u (List.mem_toFinset.mp (Finset.mem_sdiff.mp hu).1)
          (Finset.mem_sdiff.mp hu).2)
    E ⊆ offDiagPairs I ∧ E.card ≤ I.card := by
  classical
  -- Map each element `e ∈ E` back to its starting vertex `z_a ∈ I` along `C`!
  -- Wait: for `z_a ∈ I`, walking forward along `C` from `z_a` hits a UNIQUE next vertex `nextI(z_a) ∈ I`,
  -- so EVERY segment pair `s(z_a, z_b)` equals `s(z_a, nextI(z_a))` for some `z_a ∈ I`!
  have hCpos : 0 < C.length := by have := hC.1; omega
  let nextI : V → V := fun z =>
    if hz : z ∈ C then
      let idx := C.idxOf z
      let R := C.rotate idx
      let posI := (Finset.range R.length).filter (fun j => 0 < j ∧ ∃ hj : j < R.length, R[j]'hj ∈ I)
      if hne : posI.Nonempty then
        let j := posI.min' hne
        have hj : j < R.length := (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem posI hne)).1)
        R[j]'hj
      else z
    else z
  set E : Finset (Sym2 V) :=
    (C.toFinset \ I).attach.image (fun ⟨u, hu⟩ =>
      segPair C hC I hI_sub (by omega) u (List.mem_toFinset.mp (Finset.mem_sdiff.mp hu).1)
        (Finset.mem_sdiff.mp hu).2)
  have hE_sub_img : E ⊆ I.image (fun z => s(z, nextI z)) := by
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨⟨u, hu⟩, _, rfl⟩ := he
    unfold segPair
    set h := exists_cycle_segment_of_mem_sdiff hC hI_sub (Finset.card_pos.mp (by omega))
      (List.mem_toFinset.mp (Finset.mem_sdiff.mp hu).1) (Finset.mem_sdiff.mp hu).2
    set r := Classical.choose h
    set L := Classical.choose (Classical.choose_spec h)
    set p := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
    obtain ⟨hp0, hpL, hLle, h0I, hLI, hpu, hint, hge2⟩ := hspec
    obtain ⟨hLlt, h0L_ne⟩ := hge2 (by omega)
    set R := C.rotate r
    set z₀ := R[0]'(by have := hC.1; simp [R]; omega)
    have hz₀C : z₀ ∈ C := List.mem_rotate.mp (List.getElem_mem _)
    have hidx_rot : C.rotate (C.idxOf z₀) = R := by
      -- Since `C.Nodup` and `R = C.rotate r` has `R[0] = z₀ = C[r % C.length]`, `C.idxOf z₀ = r % C.length`!
      have hget0 : R[0]'(by have := hC.1; simp [R]; omega) = C[r % C.length]'(Nat.mod_lt _ hCpos) := by
        simp [R]
      have hidx_eq : C.idxOf z₀ = r % C.length := by
        change C.idxOf (R[0]'(by have := hC.1; simp [R]; omega)) = r % C.length
        rw [hget0]
        exact List.Nodup.idxOf_getElem hC.2.1 (r % C.length) (Nat.mod_lt _ hCpos)
      rw [hidx_eq, List.rotate_mod]
    have hnext_eq : nextI z₀ = R[L]'(by simp [R]; omega) := by
      simp only [nextI, hz₀C, ↓reduceDIte, hidx_rot]
      let posI := (Finset.range R.length).filter (fun j => 0 < j ∧ ∃ hj : j < R.length, R[j]'hj ∈ I)
      have hL_in : L ∈ posI := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by simp [R]; omega), by omega,
          by simp [R]; omega, ?_⟩
        have h1 : R[L]'(by simp [R]; omega) = (C.rotate r)[L % C.length]'(by simp; exact Nat.mod_lt _ hCpos) := by
          congr 1; exact (Nat.mod_eq_of_lt hLlt).symm
        rw [h1]; exact hLI
      have hne : posI.Nonempty := ⟨L, hL_in⟩
      change (if h : posI.Nonempty then R[posI.min' h]'_ else z₀) = R[L]'(by simp [R]; omega)
      simp only [hne, ↓reduceDIte]
      have hmin_eq : posI.min' hne = L := by
        apply le_antisymm (Finset.min'_le posI L hL_in)
        by_contra hlt
        have hm := Finset.mem_filter.mp (Finset.min'_mem posI hne)
        exact hint (posI.min' hne) (Finset.mem_range.mp hm.1) hm.2.1 (by omega) hm.2.2.choose_spec
      simp only [hmin_eq]
    exact Finset.mem_image.mpr ⟨z₀, h0I, by rw [hnext_eq]⟩
  refine ⟨?_, (Finset.card_le_card hE_sub_img).trans Finset.card_image_le⟩
  intro e he
  rw [Finset.mem_image] at he
  obtain ⟨⟨u, hu⟩, _, rfl⟩ := he
  unfold segPair
  set h := exists_cycle_segment_of_mem_sdiff hC hI_sub (Finset.card_pos.mp (by omega))
    (List.mem_toFinset.mp (Finset.mem_sdiff.mp hu).1) (Finset.mem_sdiff.mp hu).2
  set r := Classical.choose h
  set L := Classical.choose (Classical.choose_spec h)
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))
  obtain ⟨_, _, _, h0I, hLI, _, _, hge2⟩ := hspec
  obtain ⟨hLlt, h0L_ne_mod⟩ := hge2 (by omega)
  have hLI' : (C.rotate r)[L]'(by simp; omega) ∈ I := by
    have h1 : (C.rotate r)[L]'(by simp; omega) = (C.rotate r)[L % C.length]'(by simp; exact Nat.mod_lt _ hCpos) := by
      congr 1; exact (Nat.mod_eq_of_lt hLlt).symm
    rw [h1]; exact hLI
  have h0L_ne : (C.rotate r)[0]'(by have := hC.1; simp; omega) ≠ (C.rotate r)[L]'(by simp; omega) := by
    have h1 : (C.rotate r)[L]'(by simp; omega) = (C.rotate r)[L % C.length]'(by simp; exact Nat.mod_lt _ hCpos) := by
      congr 1; exact (Nat.mod_eq_of_lt hLlt).symm
    rw [h1]; exact h0L_ne_mod
  exact Finset.mem_image.mpr ⟨((C.rotate r)[0]'(by have := hC.1; simp; omega), (C.rotate r)[L]'(by simp; omega)),
    Finset.mem_offDiag.mpr ⟨h0I, hLI', h0L_ne⟩, rfl⟩

omit [Fintype V] in
/-- Two vertices `u₁, u₂ ∈ C \ I` with the same `segPair` (for `|I| ≥ 3`) belong to the EXACT SAME
open segment of `C - I`! -/
theorem same_segment_of_segPair_eq {C : List V} (hC : IsSimpleCycle G C)
    {I : Finset V} (hI_sub : I ⊆ C.toFinset) (hI3 : 3 ≤ I.card)
    {u₁ u₂ : V} (hu₁C : u₁ ∈ C) (hu₁I : u₁ ∉ I) (hu₂C : u₂ ∈ C) (hu₂I : u₂ ∉ I)
    (heq : segPair C hC I hI_sub (by omega) u₁ hu₁C hu₁I =
           segPair C hC I hI_sub (by omega) u₂ hu₂C hu₂I) :
    let h₁ := exists_cycle_segment_of_mem_sdiff hC hI_sub (Finset.card_pos.mp (by omega)) hu₁C hu₁I
    let r₁ := Classical.choose h₁
    let L₁ := Classical.choose (Classical.choose_spec h₁)
    ∃ p₂ : ℕ, 0 < p₂ ∧ p₂ < L₁ ∧ ∃ hp₂ : p₂ < (C.rotate r₁).length, (C.rotate r₁)[p₂]'hp₂ = u₂ := by
  have hCpos : 0 < C.length := by have := hC.1; omega
  set h₁ := exists_cycle_segment_of_mem_sdiff hC hI_sub (Finset.card_pos.mp (by omega)) hu₁C hu₁I
  set r₁ := Classical.choose h₁
  set L₁ := Classical.choose (Classical.choose_spec h₁)
  set p₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec h₁))
  have hs₁ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h₁))
  obtain ⟨hp₁0, hp₁L, _, h10I, h1LI, h1p, h1int, h1ge2⟩ := hs₁
  obtain ⟨hL₁lt, h1_ne⟩ := h1ge2 (by omega)
  set h₂ := exists_cycle_segment_of_mem_sdiff hC hI_sub (Finset.card_pos.mp (by omega)) hu₂C hu₂I
  set r₂ := Classical.choose h₂
  set L₂ := Classical.choose (Classical.choose_spec h₂)
  set p₂ := Classical.choose (Classical.choose_spec (Classical.choose_spec h₂))
  have hs₂ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h₂))
  obtain ⟨hp₂0, hp₂L, _, h20I, h2LI, h2p, h2int, h2ge2⟩ := hs₂
  obtain ⟨hL₂lt, h2_ne⟩ := h2ge2 (by omega)
  set R₁ := C.rotate r₁
  set R₂ := C.rotate r₂
  have hR₁ : IsSimpleCycle G R₁ := hC.rotate r₁
  have hR₂ : IsSimpleCycle G R₂ := hC.rotate r₂
  have hR₁len : R₁.length = C.length := List.length_rotate C r₁
  have hR₂len : R₂.length = C.length := List.length_rotate C r₂
  change 0 < p₂ at hp₂0
  change p₂ < L₂ at hp₂L
  change L₁ < C.length at hL₁lt
  change L₂ < C.length at hL₂lt
  change ∀ i (hi : i < R₁.length), 0 < i → i < L₁ → R₁[i]'hi ∉ I at h1int
  change ∀ i (hi : i < R₂.length), 0 < i → i < L₂ → R₂[i]'hi ∉ I at h2int
  change ∃ p₂' : ℕ, 0 < p₂' ∧ p₂' < L₁ ∧ ∃ hp₂ : p₂' < R₁.length, R₁[p₂']'hp₂ = u₂
  have h1LI' : R₁[L₁]'(by omega) ∈ I := by
    have h1 : R₁[L₁]'(by omega) = (C.rotate r₁)[L₁ % C.length]'(by simp; exact Nat.mod_lt _ hCpos) := by
      congr 1; exact (Nat.mod_eq_of_lt hL₁lt).symm
    rw [h1]; exact h1LI
  have h2LI' : R₂[L₂]'(by omega) ∈ I := by
    have h1 : R₂[L₂]'(by omega) = (C.rotate r₂)[L₂ % C.length]'(by simp; exact Nat.mod_lt _ hCpos) := by
      congr 1; exact (Nat.mod_eq_of_lt hL₂lt).symm
    rw [h1]; exact h2LI
  -- From `segPair u₁ = segPair u₂`, either `(R₁[0], R₁[L₁]) = (R₂[0], R₂[L₂])` OR swapped!
  have hpair : s(R₁[0]'(by have := hR₁.1; omega), R₁[L₁]'(by omega)) =
      s(R₂[0]'(by have := hR₂.1; omega), R₂[L₂]'(by omega)) := heq
  rw [Sym2.eq_iff] at hpair
  rcases hpair with ⟨h00, hLL⟩ | ⟨h0L, hL0⟩
  · -- Same start vertex `R₁[0] = R₂[0]`, so `R₁ = R₂`!
    have hReq : R₁ = R₂ := by
      have g1 : R₁[0]'(by omega) = C[r₁ % C.length]'(Nat.mod_lt _ hCpos) := by simp [R₁]
      have g2 : R₂[0]'(by omega) = C[r₂ % C.length]'(Nat.mod_lt _ hCpos) := by simp [R₂]
      have hmod_eq : r₁ % C.length = r₂ % C.length :=
        (List.Nodup.getElem_inj_iff hC.2.1).mp (g1.symm.trans (h00.trans g2))
      rw [show R₁ = C.rotate (r₁ % C.length) from (List.rotate_mod C r₁).symm, hmod_eq, List.rotate_mod]
    have hLeq : L₁ = L₂ := by
      have hLL' : R₁[L₁]'(by omega) = R₁[L₂]'(by rw [hReq]; omega) := by simpa [hReq] using hLL
      exact (List.Nodup.getElem_inj_iff hR₁.2.1).mp hLL'
    refine ⟨p₂, hp₂0, hLeq ▸ hp₂L, by omega, ?_⟩
    have h2p' : R₂[p₂]'(by omega) = u₂ := by
      have h1 : R₂[p₂]'(by omega) = (C.rotate r₂)[p₂ % C.length]'(by simp; exact Nat.mod_lt _ hCpos) := by
        congr 1; exact (Nat.mod_eq_of_lt (by omega : p₂ < C.length)).symm
      rw [h1]; exact h2p
    simpa only [hReq] using h2p'
  · -- Swapped: `R₁[0] = R₂[L₂]` and `R₁[L₁] = R₂[0]`. This forces `L₁ + L₂ = C.length` and `I = {R₁[0], R₁[L₁]}`,
    -- contradicting `3 ≤ I.card`!
    exfalso
    have hR₂_eq : R₂ = R₁.rotate L₁ := by
      have h1 : (R₁.rotate L₁)[0]'(by simp [R₁]; omega) = R₁[L₁]'(by omega) := by
        rw [List.getElem_rotate]; congr 1; simp [Nat.mod_eq_of_lt (by omega : L₁ < R₁.length)]
      have h2 : (R₁.rotate L₁) = C.rotate (r₁ + L₁) := List.rotate_rotate C r₁ L₁
      have h12 : (R₁.rotate L₁)[0]'(by simp [R₁]; omega) = (C.rotate (r₁ + L₁))[0]'(by simp; omega) := by
        simp only [h2]
      have g1 : (C.rotate (r₁ + L₁))[0]'(by simp; omega) = C[(r₁ + L₁) % C.length]'(Nat.mod_lt _ hCpos) := by simp
      have g2 : R₂[0]'(by omega) = C[r₂ % C.length]'(Nat.mod_lt _ hCpos) := by simp [R₂]
      have hmod_eq : r₂ % C.length = (r₁ + L₁) % C.length :=
        (List.Nodup.getElem_inj_iff hC.2.1).mp (g2.symm.trans (hL0.symm.trans (h1.symm.trans (h12.trans g1))))
      rw [h2, show R₂ = C.rotate (r₂ % C.length) from (List.rotate_mod C r₂).symm, hmod_eq, List.rotate_mod]
    have hsum_eq : L₁ + L₂ = C.length := by
      have hget : R₂[L₂]'(by omega) = R₁[(L₂ + L₁) % R₁.length]'(Nat.mod_lt _ (by omega)) := by
        simp [hR₂_eq]
      have h0 : 0 = (L₂ + L₁) % R₁.length :=
        (List.Nodup.getElem_inj_iff hR₁.2.1).mp (h0L.trans hget)
      rw [hR₁len] at h0
      have hgt0 : 0 < L₂ + L₁ := by omega
      have hlt2 : L₂ + L₁ < 2 * C.length := by omega
      have hdvd : C.length ∣ L₂ + L₁ := Nat.dvd_of_mod_eq_zero h0.symm
      obtain ⟨m, hm⟩ := hdvd
      have hm1 : m = 1 := by nlinarith
      rw [hm1, mul_one] at hm
      omega
    have hI_sub2 : I ⊆ {R₁[0]'(by have := hR₁.1; omega), R₁[L₁]'(by omega)} := by
      intro w hwI
      have hwR₁ : w ∈ R₁ := List.mem_rotate.mpr (List.mem_toFinset.mp (hI_sub hwI))
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hwR₁
      by_cases hj0 : j = 0
      · subst hj0; simp
      · by_cases hjL : j = L₁
        · subst hjL; simp
        · exfalso
          by_cases hlt : j < L₁
          · exact h1int j hj (by omega) hlt hwI
          · have hget : R₂[j - L₁]'(by omega) = R₁[j]'hj := by
              simp only [hR₂_eq, List.getElem_rotate]
              congr 1
              have : j - L₁ + L₁ = j := by omega
              rw [this, Nat.mod_eq_of_lt hj]
            exact h2int (j - L₁) (by omega) (by omega) (by omega) (hget.symm ▸ hwI)
    have hcard2 := (Finset.card_le_card hI_sub2).trans (Finset.card_le_two)
    omega

/-- Internal helper (Lemma 1.3(b)): no internally-disjoint path between `C₁ \ I` and `C₂ \ I`
joins two segments with the same endpoint pair `segPair`. -/
private theorem no_path_same_segPair
    {C₁ C₂ : List V} (hC₁ : IsSimpleCycle G C₁) (hC₂ : IsSimpleCycle G C₂)
    (ht₁ : C₁.length = circumference G) (ht₂ : C₂.length = circumference G)
    (hk3 : 3 ≤ (C₁.toFinset ∩ C₂.toFinset).card)
    {P : List V} (hP : IsSimplePath G P)
    (hhead : P.head hP.1 ∈ C₁.toFinset \ (C₁.toFinset ∩ C₂.toFinset))
    (hlast : P.getLast hP.1 ∈ C₂.toFinset \ (C₁.toFinset ∩ C₂.toFinset))
    (hPint : ∀ j (hj : j < P.length), 0 < j → j + 1 < P.length → P[j]'hj ∉ C₁ ∧ P[j]'hj ∉ C₂) :
    segPair C₁ hC₁ (C₁.toFinset ∩ C₂.toFinset) Finset.inter_subset_left (by omega)
      (P.head hP.1) (List.mem_toFinset.mp (Finset.mem_sdiff.mp hhead).1) (Finset.mem_sdiff.mp hhead).2 ≠
    segPair C₂ hC₂ (C₁.toFinset ∩ C₂.toFinset) Finset.inter_subset_right (by omega)
      (P.getLast hP.1) (List.mem_toFinset.mp (Finset.mem_sdiff.mp hlast).1) (Finset.mem_sdiff.mp hlast).2 := by
  intro heq
  set I := C₁.toFinset ∩ C₂.toFinset
  have hI_sub1 : I ⊆ C₁.toFinset := Finset.inter_subset_left
  have hI_sub2 : I ⊆ C₂.toFinset := Finset.inter_subset_right
  set u := P.head hP.1
  set v := P.getLast hP.1
  set h1 := exists_cycle_segment_of_mem_sdiff hC₁ hI_sub1 (Finset.card_pos.mp (by omega))
    (List.mem_toFinset.mp (Finset.mem_sdiff.mp hhead).1) (Finset.mem_sdiff.mp hhead).2
  set r₁ := Classical.choose h1
  set L₁ := Classical.choose (Classical.choose_spec h1)
  set p := Classical.choose (Classical.choose_spec (Classical.choose_spec h1))
  have hs1 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h1))
  obtain ⟨hp0, hpL, _, _, _, h1p_mod, h1int, h1ge2⟩ := hs1
  obtain ⟨hL₁lt, _⟩ := h1ge2 (by omega)
  set h2 := exists_cycle_segment_of_mem_sdiff hC₂ hI_sub2 (Finset.card_pos.mp (by omega))
    (List.mem_toFinset.mp (Finset.mem_sdiff.mp hlast).1) (Finset.mem_sdiff.mp hlast).2
  set r₂ := Classical.choose h2
  set L₂ := Classical.choose (Classical.choose_spec h2)
  set q := Classical.choose (Classical.choose_spec (Classical.choose_spec h2))
  have hs2 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h2))
  obtain ⟨hq0, hqL, _, _, _, h2q_mod, h2int, h2ge2⟩ := hs2
  obtain ⟨hL₂lt, _⟩ := h2ge2 (by omega)
  set R₁ := C₁.rotate r₁
  set R₂ := C₂.rotate r₂
  have hR₁ : IsSimpleCycle G R₁ := hC₁.rotate r₁
  have hR₂ : IsSimpleCycle G R₂ := hC₂.rotate r₂
  have hR₁len : R₁.length = C₁.length := List.length_rotate C₁ r₁
  have hR₂len : R₂.length = C₂.length := List.length_rotate C₂ r₂
  change 0 < p at hp0; change p < L₁ at hpL; change L₁ < C₁.length at hL₁lt
  change 0 < q at hq0; change q < L₂ at hqL; change L₂ < C₂.length at hL₂lt
  change ∀ j (hj : j < R₁.length), 0 < j → j < L₁ → R₁[j]'hj ∉ I at h1int
  change ∀ j (hj : j < R₂.length), 0 < j → j < L₂ → R₂[j]'hj ∉ I at h2int
  have h1p : R₁[p]'(by omega) = u := by
    have h1' : R₁[p]'(by omega) = (C₁.rotate r₁)[p % C₁.length]'(by simp; exact Nat.mod_lt _ (by omega)) := by
      congr 1; exact (Nat.mod_eq_of_lt (by omega : p < C₁.length)).symm
    rw [h1']; exact h1p_mod
  have h2q : R₂[q]'(by omega) = v := by
    have h2' : R₂[q]'(by omega) = (C₂.rotate r₂)[q % C₂.length]'(by simp; exact Nat.mod_lt _ (by omega)) := by
      congr 1; exact (Nat.mod_eq_of_lt (by omega : q < C₂.length)).symm
    rw [h2']; exact h2q_mod
  have hdisj1 : ∀ j (hj : j < R₁.length), 0 < j → j < L₁ → R₁[j]'hj ∉ R₂ := fun j hj hj0 hjL hm =>
    h1int j hj hj0 hjL (Finset.mem_inter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_rotate.mp (List.getElem_mem hj)),
       List.mem_toFinset.mpr (List.mem_rotate.mp hm)⟩)
  have hdisj2 : ∀ j (hj : j < R₂.length), 0 < j → j < L₂ → R₂[j]'hj ∉ R₁ := fun j hj hj0 hjL hm =>
    h2int j hj hj0 hjL (Finset.mem_inter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_rotate.mp hm),
       List.mem_toFinset.mpr (List.mem_rotate.mp (List.getElem_mem hj))⟩)
  have hPintR : ∀ j (hj : j < P.length), 0 < j → j + 1 < P.length →
      P[j]'hj ∉ R₁ ∧ P[j]'hj ∉ R₂ := fun j hj h0 h1 =>
    ⟨fun h => (hPint j hj h0 h1).1 (List.mem_rotate.mp h),
     fun h => (hPint j hj h0 h1).2 (List.mem_rotate.mp h)⟩
  have hpair : s(R₁[0]'(by have := hR₁.1; omega), R₁[L₁]'(by omega)) =
      s(R₂[0]'(by have := hR₂.1; omega), R₂[L₂]'(by omega)) := heq
  rw [Sym2.eq_iff] at hpair
  rcases hpair with ⟨h00, hLL⟩ | ⟨h0L, hL0⟩
  · exact no_path_between_same_endpoint_segments_oriented hR₁ hR₂
      (by omega) (by omega) (by omega) (by omega)
      hp0 hpL hq0 hqL h00 hLL hdisj1 hdisj2 hP h1p.symm h2q.symm hPintR
  · let R₂' := R₂.reverse.rotate (R₂.length - 1 - L₂)
    have hR₂' : IsSimpleCycle G R₂' := hR₂.reverse.rotate (R₂.length - 1 - L₂)
    have hR₂'len : R₂'.length = R₂.length := by simp [R₂']
    have hmem_R₂' : ∀ x, x ∈ R₂' ↔ x ∈ R₂ := fun x => by simp [R₂']
    have hget_R₂' : ∀ j (hj : j ≤ L₂),
        R₂'[j]'(by omega) = R₂[L₂ - j]'(by omega) := by
      intro j hj
      simp only [R₂', List.getElem_rotate, List.length_reverse]
      have hmod : (j + (R₂.length - 1 - L₂)) % R₂.length = R₂.length - 1 - (L₂ - j) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      simp only [hmod, List.getElem_reverse]
      congr 1; omega
    have h0' : R₁[0]'(by have := hR₁.1; omega) = R₂'[0]'(by have := hR₂'.1; omega) := by
      rw [hget_R₂' 0 (Nat.zero_le _)]; simpa using h0L
    have hL' : R₁[L₁]'(by omega) = R₂'[L₂]'(by omega) := by
      rw [hget_R₂' L₂ le_rfl]; simpa using hL0
    have hq' : v = R₂'[L₂ - q]'(by omega) := by
      rw [hget_R₂' (L₂ - q) (Nat.sub_le _ _)]
      have : L₂ - (L₂ - q) = q := by omega
      simpa [this] using h2q.symm
    exact no_path_between_same_endpoint_segments_oriented hR₁ hR₂'
      (by omega) (by omega) (by omega) (by omega)
      hp0 hpL (by omega : 0 < L₂ - q) (by omega : L₂ - q < L₂)
      h0' hL'
      (fun j hj hj0 hjL h => hdisj1 j hj hj0 hjL ((hmem_R₂' _).mp h))
      (fun j hj hj0 hjL h => by
        rw [hget_R₂' j (by omega)] at h
        exact hdisj2 (L₂ - j) (by omega) (by omega) (by omega) h)
      hP h1p.symm hq'
      (fun j hj h0 h1 => ⟨(hPintR j hj h0 h1).1, fun h => (hPintR j hj h0 h1).2 ((hmem_R₂' _).mp h)⟩)

/-- Internal helper (Lemma 1.3(a)): two vertex-disjoint internally-disjoint paths between `C₁ \ I`
and `C₂ \ I` cannot have both the same `C₁`-segment pair AND the same `C₂`-segment pair. -/
private theorem no_two_paths_same_segPairs
    {C₁ C₂ : List V} (hC₁ : IsSimpleCycle G C₁) (hC₂ : IsSimpleCycle G C₂)
    (ht₁ : C₁.length = circumference G) (ht₂ : C₂.length = circumference G)
    (hk3 : 3 ≤ (C₁.toFinset ∩ C₂.toFinset).card)
    {P₁ P₂ : List V} (hP₁ : IsSimplePath G P₁) (hP₂ : IsSimplePath G P₂)
    (hdisj : List.Disjoint P₁ P₂)
    (hhead1 : P₁.head hP₁.1 ∈ C₁.toFinset \ (C₁.toFinset ∩ C₂.toFinset))
    (hhead2 : P₂.head hP₂.1 ∈ C₁.toFinset \ (C₁.toFinset ∩ C₂.toFinset))
    (hlast1 : P₁.getLast hP₁.1 ∈ C₂.toFinset \ (C₁.toFinset ∩ C₂.toFinset))
    (hlast2 : P₂.getLast hP₂.1 ∈ C₂.toFinset \ (C₁.toFinset ∩ C₂.toFinset))
    (hPint1 : ∀ j (hj : j < P₁.length), 0 < j → j + 1 < P₁.length → P₁[j]'hj ∉ C₁ ∧ P₁[j]'hj ∉ C₂)
    (hPint2 : ∀ j (hj : j < P₂.length), 0 < j → j + 1 < P₂.length → P₂[j]'hj ∉ C₁ ∧ P₂[j]'hj ∉ C₂)
    (he1 : segPair C₁ hC₁ (C₁.toFinset ∩ C₂.toFinset) Finset.inter_subset_left (by omega)
      (P₁.head hP₁.1) (List.mem_toFinset.mp (Finset.mem_sdiff.mp hhead1).1) (Finset.mem_sdiff.mp hhead1).2 =
      segPair C₁ hC₁ (C₁.toFinset ∩ C₂.toFinset) Finset.inter_subset_left (by omega)
      (P₂.head hP₂.1) (List.mem_toFinset.mp (Finset.mem_sdiff.mp hhead2).1) (Finset.mem_sdiff.mp hhead2).2)
    (he2 : segPair C₂ hC₂ (C₁.toFinset ∩ C₂.toFinset) Finset.inter_subset_right (by omega)
      (P₁.getLast hP₁.1) (List.mem_toFinset.mp (Finset.mem_sdiff.mp hlast1).1) (Finset.mem_sdiff.mp hlast1).2 =
      segPair C₂ hC₂ (C₁.toFinset ∩ C₂.toFinset) Finset.inter_subset_right (by omega)
      (P₂.getLast hP₂.1) (List.mem_toFinset.mp (Finset.mem_sdiff.mp hlast2).1) (Finset.mem_sdiff.mp hlast2).2) :
    False := by
  set I := C₁.toFinset ∩ C₂.toFinset
  have hI_sub1 : I ⊆ C₁.toFinset := Finset.inter_subset_left
  have hI_sub2 : I ⊆ C₂.toFinset := Finset.inter_subset_right
  set h1 := exists_cycle_segment_of_mem_sdiff hC₁ hI_sub1 (Finset.card_pos.mp (by omega))
    (List.mem_toFinset.mp (Finset.mem_sdiff.mp hhead1).1) (Finset.mem_sdiff.mp hhead1).2
  set r₁ := Classical.choose h1
  set L₁ := Classical.choose (Classical.choose_spec h1)
  set p₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec h1))
  have hs1 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h1))
  obtain ⟨hp₁0, hp₁L, _, _, _, h1p_mod, h1int, h1ge2⟩ := hs1
  obtain ⟨hL₁lt, _⟩ := h1ge2 (by omega)
  obtain ⟨p₂, hp₂0, hp₂L, hp₂_lt, h1p₂⟩ := same_segment_of_segPair_eq hC₁ hI_sub1 hk3
    (List.mem_toFinset.mp (Finset.mem_sdiff.mp hhead1).1) (Finset.mem_sdiff.mp hhead1).2
    (List.mem_toFinset.mp (Finset.mem_sdiff.mp hhead2).1) (Finset.mem_sdiff.mp hhead2).2 he1
  set h2 := exists_cycle_segment_of_mem_sdiff hC₂ hI_sub2 (Finset.card_pos.mp (by omega))
    (List.mem_toFinset.mp (Finset.mem_sdiff.mp hlast1).1) (Finset.mem_sdiff.mp hlast1).2
  set r₂ := Classical.choose h2
  set L₂ := Classical.choose (Classical.choose_spec h2)
  set q₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec h2))
  have hs2 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h2))
  obtain ⟨hq₁0, hq₁L, _, _, _, h2q_mod, h2int, h2ge2⟩ := hs2
  obtain ⟨hL₂lt, _⟩ := h2ge2 (by omega)
  obtain ⟨q₂, hq₂0, hq₂L, hq₂_lt, h2q₂⟩ := same_segment_of_segPair_eq hC₂ hI_sub2 hk3
    (List.mem_toFinset.mp (Finset.mem_sdiff.mp hlast1).1) (Finset.mem_sdiff.mp hlast1).2
    (List.mem_toFinset.mp (Finset.mem_sdiff.mp hlast2).1) (Finset.mem_sdiff.mp hlast2).2 he2
  set R₁ := C₁.rotate r₁
  set R₂ := C₂.rotate r₂
  have hR₁ : IsSimpleCycle G R₁ := hC₁.rotate r₁
  have hR₂ : IsSimpleCycle G R₂ := hC₂.rotate r₂
  have hR₁len : R₁.length = C₁.length := List.length_rotate C₁ r₁
  have hR₂len : R₂.length = C₂.length := List.length_rotate C₂ r₂
  change 0 < p₁ at hp₁0; change p₁ < L₁ at hp₁L; change L₁ < C₁.length at hL₁lt
  change 0 < q₁ at hq₁0; change q₁ < L₂ at hq₁L; change L₂ < C₂.length at hL₂lt
  change p₂ < L₁ at hp₂L; change q₂ < L₂ at hq₂L
  change ∀ j (hj : j < R₁.length), 0 < j → j < L₁ → R₁[j]'hj ∉ I at h1int
  change ∀ j (hj : j < R₂.length), 0 < j → j < L₂ → R₂[j]'hj ∉ I at h2int
  have h1p : R₁[p₁]'(by omega) = P₁.head hP₁.1 := by
    have h1' : R₁[p₁]'(by omega) = (C₁.rotate r₁)[p₁ % C₁.length]'(by simp; exact Nat.mod_lt _ (by omega)) := by
      congr 1; exact (Nat.mod_eq_of_lt (by omega : p₁ < C₁.length)).symm
    rw [h1']; exact h1p_mod
  have h2q : R₂[q₁]'(by omega) = P₁.getLast hP₁.1 := by
    have h2' : R₂[q₁]'(by omega) = (C₂.rotate r₂)[q₁ % C₂.length]'(by simp; exact Nat.mod_lt _ (by omega)) := by
      congr 1; exact (Nat.mod_eq_of_lt (by omega : q₁ < C₂.length)).symm
    rw [h2']; exact h2q_mod
  have hp_ne : p₁ ≠ p₂ := by
    intro h; subst h
    exact hdisj (List.head_mem _) (by rw [← h1p, h1p₂]; exact List.head_mem _)
  have hq_ne : q₁ ≠ q₂ := by
    intro h; subst h
    exact hdisj (List.getLast_mem _) (by rw [← h2q, h2q₂]; exact List.getLast_mem _)
  have hdisj1 : ∀ j (hj : j < R₁.length), 0 < j → j < L₁ → R₁[j]'hj ∉ R₂ := fun j hj hj0 hjL hm =>
    h1int j hj hj0 hjL (Finset.mem_inter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_rotate.mp (List.getElem_mem hj)),
       List.mem_toFinset.mpr (List.mem_rotate.mp hm)⟩)
  have hdisj2 : ∀ j (hj : j < R₂.length), 0 < j → j < L₂ → R₂[j]'hj ∉ R₁ := fun j hj hj0 hjL hm =>
    h2int j hj hj0 hjL (Finset.mem_inter.mpr
      ⟨List.mem_toFinset.mpr (List.mem_rotate.mp hm),
       List.mem_toFinset.mpr (List.mem_rotate.mp (List.getElem_mem hj))⟩)
  have hPintR1 : ∀ j (hj : j < P₁.length), 0 < j → j + 1 < P₁.length → P₁[j]'hj ∉ R₁ ∧ P₁[j]'hj ∉ R₂ :=
    fun j hj h0 h1 => ⟨fun h => (hPint1 j hj h0 h1).1 (List.mem_rotate.mp h),
      fun h => (hPint1 j hj h0 h1).2 (List.mem_rotate.mp h)⟩
  have hPintR2 : ∀ j (hj : j < P₂.length), 0 < j → j + 1 < P₂.length → P₂[j]'hj ∉ R₁ ∧ P₂[j]'hj ∉ R₂ :=
    fun j hj h0 h1 => ⟨fun h => (hPint2 j hj h0 h1).1 (List.mem_rotate.mp h),
      fun h => (hPint2 j hj h0 h1).2 (List.mem_rotate.mp h)⟩
  have hfinish : ∀ {Q₁ Q₂ : List V} (hQ₁ : IsSimplePath G Q₁) (hQ₂ : IsSimplePath G Q₂)
      (_ : List.Disjoint Q₁ Q₂)
      {a₁ a₂ b₁ b₂ : ℕ} (_ : 0 < a₁) (_ : a₁ < a₂) (_ : a₂ < L₁)
      (_ : 0 < b₁) (_ : b₁ < L₂) (_ : 0 < b₂) (_ : b₂ < L₂) (_ : b₁ ≠ b₂)
      (_ : Q₁.head hQ₁.1 = R₁[a₁]'(by omega))
      (_ : Q₁.getLast hQ₁.1 = R₂[b₁]'(by omega))
      (_ : Q₂.head hQ₂.1 = R₁[a₂]'(by omega))
      (_ : Q₂.getLast hQ₂.1 = R₂[b₂]'(by omega))
      (_ : ∀ j (hj : j < Q₁.length), 0 < j → j + 1 < Q₁.length → Q₁[j]'hj ∉ R₁ ∧ Q₁[j]'hj ∉ R₂)
      (_ : ∀ j (hj : j < Q₂.length), 0 < j → j + 1 < Q₂.length → Q₂[j]'hj ∉ R₁ ∧ Q₂[j]'hj ∉ R₂),
      False := by
    intro Q₁ Q₂ hQ₁ hQ₂ hQ12 a₁ a₂ b₁ b₂ ha₁0 ha12 ha₂ hb₁0 hb₁L hb₂0 hb₂L hbne h1h h1l h2h h2l h1i h2i
    by_cases hblt : b₁ < b₂
    · exact no_two_paths_same_segment_oriented hR₁ hR₂
        (by omega) (by omega) ha₁0 ha12 (by omega) hb₁0 hblt (by omega)
        (fun j hj hlo hhi => hdisj1 j hj (by omega) (by omega))
        (fun j hj hlo hhi => hdisj2 j hj (by omega) (by omega))
        hQ₁ hQ₂ hQ12 h1h h1l h2h h2l h1i h2i
    · let R₂' := R₂.reverse.rotate (R₂.length - 1 - L₂)
      have hR₂' : IsSimpleCycle G R₂' := hR₂.reverse.rotate (R₂.length - 1 - L₂)
      have hR₂'len : R₂'.length = R₂.length := by simp [R₂']
      have hmem_R₂' : ∀ x, x ∈ R₂' ↔ x ∈ R₂ := fun x => by simp [R₂']
      have hget_R₂' : ∀ j (hj : j ≤ L₂),
          R₂'[j]'(by omega) = R₂[L₂ - j]'(by omega) := by
        intro j hj
        simp only [R₂', List.getElem_rotate, List.length_reverse]
        have hmod : (j + (R₂.length - 1 - L₂)) % R₂.length = R₂.length - 1 - (L₂ - j) := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp only [hmod, List.getElem_reverse]
        congr 1; omega
      have h1l' : Q₁.getLast hQ₁.1 = R₂'[L₂ - b₁]'(by omega) := by
        rw [hget_R₂' (L₂ - b₁) (Nat.sub_le _ _)]
        have : L₂ - (L₂ - b₁) = b₁ := by omega
        simpa [this] using h1l
      have h2l' : Q₂.getLast hQ₂.1 = R₂'[L₂ - b₂]'(by omega) := by
        rw [hget_R₂' (L₂ - b₂) (Nat.sub_le _ _)]
        have : L₂ - (L₂ - b₂) = b₂ := by omega
        simpa [this] using h2l
      exact no_two_paths_same_segment_oriented hR₁ hR₂'
        (by omega) (by omega) ha₁0 ha12 (by omega)
        (by omega : 0 < L₂ - b₁) (by omega : L₂ - b₁ < L₂ - b₂) (by omega)
        (fun j hj hlo hhi h => hdisj1 j hj (by omega) (by omega) ((hmem_R₂' _).mp h))
        (fun j hj hlo hhi h => by
          rw [hget_R₂' j (by omega)] at h
          exact hdisj2 (L₂ - j) (by omega) (by omega) (by omega) h)
        hQ₁ hQ₂ hQ12 h1h h1l' h2h h2l'
        (fun j hj h0 h1 => ⟨(h1i j hj h0 h1).1, fun h => (h1i j hj h0 h1).2 ((hmem_R₂' _).mp h)⟩)
        (fun j hj h0 h1 => ⟨(h2i j hj h0 h1).1, fun h => (h2i j hj h0 h1).2 ((hmem_R₂' _).mp h)⟩)
  rcases (by omega : p₁ < p₂ ∨ p₂ < p₁) with hlt | hlt
  · exact hfinish hP₁ hP₂ hdisj hp₁0 hlt hp₂L hq₁0 hq₁L hq₂0 hq₂L hq_ne
      h1p.symm h2q.symm h1p₂.symm h2q₂.symm hPintR1 hPintR2
  · exact hfinish hP₂ hP₁ (fun x h1 h2 => hdisj h2 h1) hp₂0 hlt hp₁L hq₂0 hq₂L hq₁0 hq₁L hq_ne.symm
      h1p₂.symm h2q₂.symm h1p.symm h2q.symm hPintR2 hPintR1

end Lemma14

/-- **Lemma 1.4 (`exists_refined_separator_hit_ge_two`, bounded two-hit hitting-set guarantee):**
In a `3`-connected finite graph `G`, let `C₁, C₂` be two longest cycles with
`C₁.toFinset ≠ C₂.toFinset` minimizing `k = |V(C₁) ∩ V(C₂)|` over all pairs of longest cycles
with distinct vertex sets. Then `k ≥ 3` and there exists a hitting set `B : Finset V` (constructed
internally from a Menger separator in the common-vertex-deleted graph) such that:
1. `B.card ≤ sElem k`, AND
2. `2 ≤ (B ∩ C₃.toFinset).card` for EVERY longest cycle `C₃` of `G`. -/
theorem exists_refined_separator_hit_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h3 : IsKVertexConnected G 3)
    {C₁ C₂ : List V} (hC₁ : IsSimpleCycle G C₁) (hC₂ : IsSimpleCycle G C₂)
    (ht₁ : C₁.length = circumference G) (ht₂ : C₂.length = circumference G)
    (hne_set : C₁.toFinset ≠ C₂.toFinset)
    (hmin_k : ∀ D₁ D₂ : List V, IsSimpleCycle G D₁ → IsSimpleCycle G D₂ →
      D₁.length = circumference G → D₂.length = circumference G →
      D₁.toFinset ≠ D₂.toFinset →
      (C₁.toFinset ∩ C₂.toFinset).card ≤ (D₁.toFinset ∩ D₂.toFinset).card) :
    let k := (C₁.toFinset ∩ C₂.toFinset).card
    3 ≤ k ∧ ∃ B : Finset V, B.card ≤ sElem k ∧
      ∀ C₃ : List V, IsSimpleCycle G C₃ → C₃.length = circumference G →
        2 ≤ (B ∩ C₃.toFinset).card := by
  classical
  set I := C₁.toFinset ∩ C₂.toFinset
  set k := I.card
  have hk3 : 3 ≤ k := two_longest_cycles_inter_ge_three h3 hC₁ hC₂ ht₁ ht₂ hne_set
  refine ⟨hk3, ?_⟩
  set A₁ := C₁.toFinset \ I
  set A₂ := C₂.toFinset \ I
  let GI := G.induce (Iᶜ : Set V)
  let A₁' : Finset {x : V // x ∉ (I : Set V)} := Finset.univ.filter (fun x => x.1 ∈ A₁)
  let A₂' : Finset {x : V // x ∉ (I : Set V)} := Finset.univ.filter (fun x => x.1 ∈ A₂)
  -- Show there exists an `(A₁', A₂')`-separator `B₀'` in `G - I` of cardinality `≤ sElem k - k`!
  have hex_B₀ : ∃ B₀' : Finset {x : V // x ∉ (I : Set V)},
      IsABSeparator GI A₁' A₂' B₀' ∧ B₀'.card ≤ sElem k - k := by
    by_contra hno
    push Not at hno
    have hsep_ge : ∀ S' : Finset {x : V // x ∉ (I : Set V)},
        IsABSeparator GI A₁' A₂' S' → sElem k - k + 1 ≤ S'.card := by
      intro S' hS'; have := hno S' hS'; omega
    -- By Menger's theorem, `G - I` contains `m := sElem k - k + 1` pairwise vertex-disjoint
    -- `(A₁', A₂')`-paths!
    set m := sElem k - k + 1
    obtain ⟨Ps', hPs'_ab, hPs'_disj⟩ := menger_vertex_transversal GI A₁' A₂' m hsep_ge
    -- Trim each path to its minimal `(A₁', A₂')`-subpath and lift to `G`.
    let Qs' : Fin m → List {x : V // x ∉ (I : Set V)} :=
      fun i => Classical.choose (hPs'_ab i).exists_minimal_subpath
    have hQs'_spec : ∀ i, IsABPath GI A₁' A₂' (Qs' i) ∧ (∀ x ∈ Qs' i, x ∈ Ps' i) ∧
        (∀ (j : ℕ) (hj : j < (Qs' i).length), 0 < j → (Qs' i)[j]'hj ∉ A₁') ∧
        (∀ (j : ℕ) (hj : j < (Qs' i).length), j + 1 < (Qs' i).length → (Qs' i)[j]'hj ∉ A₂') :=
      fun i => Classical.choose_spec (hPs'_ab i).exists_minimal_subpath
    let Ps : Fin m → List V := fun i => (Qs' i).map Subtype.val
    have hPs_simp : ∀ i, IsSimplePath G (Ps i) := fun i =>
      ⟨fun h => (hQs'_spec i).1.1.1 (List.map_eq_nil_iff.mp h),
       (hQs'_spec i).1.1.2.1.map Subtype.val_injective,
       fun j hj => by simp only [Ps, List.getElem_map]; exact (hQs'_spec i).1.1.2.2 j (by simpa [Ps] using hj)⟩
    have hPs_disj : ∀ i j, i ≠ j → List.Disjoint (Ps i) (Ps j) := by
      intro i j hij x hxi hxj
      rw [List.mem_map] at hxi hxj
      obtain ⟨a, ha, rfl⟩ := hxi; obtain ⟨b, hb, hab⟩ := hxj
      have hba : b = a := Subtype.ext hab
      subst hba
      exact hPs'_disj i j hij ((hQs'_spec i).2.1 b ha) ((hQs'_spec j).2.1 b hb)
    have hPs_headA₁ : ∀ i, (Ps i).head (hPs_simp i).1 ∈ A₁ := fun i => by
      simp only [Ps, List.head_map]; exact (Finset.mem_filter.mp (hQs'_spec i).1.2.choose_spec.1).2
    have hPs_lastA₂ : ∀ i, (Ps i).getLast (hPs_simp i).1 ∈ A₂ := fun i => by
      simp only [Ps, List.getLast_map]; exact (Finset.mem_filter.mp (hQs'_spec i).1.2.choose_spec.2).2
    have hPs_int : ∀ i (j : ℕ) (hj : j < (Ps i).length), 0 < j → j + 1 < (Ps i).length →
        (Ps i)[j]'hj ∉ C₁ ∧ (Ps i)[j]'hj ∉ C₂ := by
      intro i j hj hj0 hj1
      have hj' : j < (Qs' i).length := by simpa [Ps] using hj
      have hget : (Ps i)[j]'hj = ((Qs' i)[j]'hj').1 := by simp [Ps]
      rw [hget]
      have hnotI : ((Qs' i)[j]'hj').1 ∉ I := ((Qs' i)[j]'hj').2
      constructor
      · intro h
        exact (hQs'_spec i).2.2.1 j hj' hj0 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr h, hnotI⟩⟩)
      · intro h
        exact (hQs'_spec i).2.2.2 j hj' (by simpa [Ps] using hj1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr h, hnotI⟩⟩)
    -- Map each `i : Fin m` to the pair of segment endpoints `(e₁ i, e₂ i) ∈ E₁ ×ˢ E₂`!
    let e₁ : Fin m → Sym2 V := fun i =>
      segPair C₁ hC₁ I Finset.inter_subset_left (by omega)
        ((Ps i).head (hPs_simp i).1)
        (List.mem_toFinset.mp (Finset.mem_sdiff.mp (hPs_headA₁ i)).1)
        (Finset.mem_sdiff.mp (hPs_headA₁ i)).2
    let e₂ : Fin m → Sym2 V := fun i =>
      segPair C₂ hC₂ I Finset.inter_subset_right (by omega)
        ((Ps i).getLast (hPs_simp i).1)
        (List.mem_toFinset.mp (Finset.mem_sdiff.mp (hPs_lastA₂ i)).1)
        (Finset.mem_sdiff.mp (hPs_lastA₂ i)).2
    -- Lemma 1.3(b): `e₁ i ≠ e₂ i` for every `i : Fin m`!
    have hne_diag : ∀ i : Fin m, e₁ i ≠ e₂ i := fun i =>
      no_path_same_segPair hC₁ hC₂ ht₁ ht₂ hk3 (hPs_simp i) (hPs_headA₁ i) (hPs_lastA₂ i) (hPs_int i)
    -- Lemma 1.3(a): `i ↦ (e₁ i, e₂ i)` is INJECTIVE on `Fin m`!
    have hinj : Function.Injective (fun i : Fin m => (e₁ i, e₂ i)) := by
      intro i₁ i₂ heq
      by_contra hne
      exact no_two_paths_same_segPairs hC₁ hC₂ ht₁ ht₂ hk3 (hPs_simp i₁) (hPs_simp i₂)
        (hPs_disj i₁ i₂ hne) (hPs_headA₁ i₁) (hPs_headA₁ i₂) (hPs_lastA₂ i₁) (hPs_lastA₂ i₂)
        (hPs_int i₁) (hPs_int i₂) (congrArg Prod.fst heq) (congrArg Prod.snd heq)
    -- Count the image of `i ↦ (e₁ i, e₂ i)` inside `(U₁ ×ˢ U₂) \ diag`!
    let U₁ : Finset (Sym2 V) := Finset.univ.image e₁
    let U₂ : Finset (Sym2 V) := Finset.univ.image e₂
    let img : Finset (Sym2 V × Sym2 V) := Finset.univ.image (fun i : Fin m => (e₁ i, e₂ i))
    let diag : Finset (Sym2 V × Sym2 V) := (U₁ ∩ U₂).image (fun e => (e, e))
    have himg_sub : img ⊆ (U₁ ×ˢ U₂) \ diag := by
      intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨i, _, rfl⟩ := hp
      rw [Finset.mem_sdiff, Finset.mem_product]
      refine ⟨⟨Finset.mem_image_of_mem e₁ (Finset.mem_univ i),
               Finset.mem_image_of_mem e₂ (Finset.mem_univ i)⟩, ?_⟩
      intro hdiag
      rw [Finset.mem_image] at hdiag
      obtain ⟨e, _, he⟩ := hdiag
      exact hne_diag i ((congrArg Prod.fst he).symm.trans (congrArg Prod.snd he))
    have hdiag_sub : diag ⊆ U₁ ×ˢ U₂ := by
      intro p hp
      rw [Finset.mem_image] at hp
      obtain ⟨e, he, rfl⟩ := hp
      rw [Finset.mem_inter] at he
      exact Finset.mem_product.mpr he
    have hm_le : m ≤ U₁.card * U₂.card - (U₁ ∩ U₂).card := by
      have h1 : img.card = m := by
        rw [Finset.card_image_of_injective _ hinj]; simp
      have h2 : diag.card = (U₁ ∩ U₂).card :=
        Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)
      have h3 := Finset.card_le_card himg_sub
      rw [Finset.card_sdiff_of_subset hdiag_sub, Finset.card_product, h1, h2] at h3
      exact h3
    -- `U₁ ⊆ E₁` and `U₂ ⊆ E₂` from `cycle_segment_endpoints_card_le`!
    obtain ⟨hE₁_sub, hE₁_card⟩ := cycle_segment_endpoints_card_le hC₁ Finset.inter_subset_left hk3
    obtain ⟨hE₂_sub, hE₂_card⟩ := cycle_segment_endpoints_card_le hC₂ Finset.inter_subset_right hk3
    have hU₁_sub : U₁ ⊆ (C₁.toFinset \ I).attach.image (fun ⟨u, hu⟩ =>
        segPair C₁ hC₁ I Finset.inter_subset_left (by omega) u
          (List.mem_toFinset.mp (Finset.mem_sdiff.mp hu).1) (Finset.mem_sdiff.mp hu).2) := by
      intro e he
      rw [Finset.mem_image] at he
      obtain ⟨i, _, rfl⟩ := he
      exact Finset.mem_image.mpr ⟨⟨(Ps i).head (hPs_simp i).1, hPs_headA₁ i⟩, Finset.mem_attach _ _, rfl⟩
    have hU₂_sub : U₂ ⊆ (C₂.toFinset \ I).attach.image (fun ⟨u, hu⟩ =>
        segPair C₂ hC₂ I Finset.inter_subset_right (by omega) u
          (List.mem_toFinset.mp (Finset.mem_sdiff.mp hu).1) (Finset.mem_sdiff.mp hu).2) := by
      intro e he
      rw [Finset.mem_image] at he
      obtain ⟨i, _, rfl⟩ := he
      exact Finset.mem_image.mpr ⟨⟨(Ps i).getLast (hPs_simp i).1, hPs_lastA₂ i⟩, Finset.mem_attach _ _, rfl⟩
    have hbound := forbidden_diag_product_bound hk3 hE₁_sub hE₂_sub hE₁_card hE₂_card hU₁_sub hU₂_sub
    change U₁.card * U₂.card - (U₁ ∩ U₂).card ≤ sElem k - k at hbound
    omega
  -- Now set `B := B₀'.image Subtype.val ∪ I`!
  obtain ⟨B₀', hB₀'_sep, hB₀'_card⟩ := hex_B₀
  let B : Finset V := B₀'.image Subtype.val ∪ I
  have hB_card : B.card ≤ sElem k := by
    have h1 : B.card ≤ (B₀'.image Subtype.val).card + I.card := Finset.card_union_le _ _
    have h2 : (B₀'.image Subtype.val).card = B₀'.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hk_le_sElem : k ≤ sElem k := by
      unfold sElem
      split_ifs <;> nlinarith
    omega
  refine ⟨B, hB_card, ?_⟩
  -- Prove `2 ≤ (B ∩ C₃.toFinset).card` for EVERY longest cycle `C₃`!
  intro C₃ hC₃ ht₃
  by_cases hsame1 : C₃.toFinset = C₁.toFinset
  · have hI_sub : I ⊆ B ∩ C₃.toFinset := by
      intro x hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hx, hsame1 ▸ Finset.inter_subset_left hx⟩
    have := Finset.card_le_card hI_sub
    omega
  · by_cases hsame2 : C₃.toFinset = C₂.toFinset
    · have hI_sub : I ⊆ B ∩ C₃.toFinset := by
        intro x hx
        exact Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hx, hsame2 ▸ Finset.inter_subset_right hx⟩
      have := Finset.card_le_card hI_sub
      omega
    · -- `C₃.toFinset` differs from both `C₁.toFinset` and `C₂.toFinset`, so both intersections
      -- have size `≥ k ≥ 3`!
      have hge1 : k ≤ (C₃.toFinset ∩ C₁.toFinset).card := hmin_k C₃ C₁ hC₃ hC₁ ht₃ ht₁ hsame1
      have hge2 : k ≤ (C₃.toFinset ∩ C₂.toFinset).card := hmin_k C₃ C₂ hC₃ hC₂ ht₃ ht₂ hsame2
      by_contra hlt2
      have hle1 : (B ∩ C₃.toFinset).card ≤ 1 := by omega
      -- Since `|C₃ ∩ C₁| ≥ 3 > 1 ≥ |B ∩ C₃|`, there exists `u ∈ (C₃ ∩ C₁) \ B` (so `u ∈ A₁ \ B`).
      have hex_u : ∃ u ∈ C₃.toFinset ∩ C₁.toFinset, u ∉ B := by
        have hlt : (B ∩ C₃.toFinset).card < (C₃.toFinset ∩ C₁.toFinset).card := by omega
        obtain ⟨u, hu, huB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨u, hu, fun h => huB (Finset.mem_inter.mpr ⟨h, (Finset.mem_inter.mp hu).1⟩)⟩
      -- Symmetrically, there exists `v ∈ (C₃ ∩ C₂) \ B` (so `v ∈ A₂ \ B`).
      have hex_v : ∃ v ∈ C₃.toFinset ∩ C₂.toFinset, v ∉ B := by
        have hlt : (B ∩ C₃.toFinset).card < (C₃.toFinset ∩ C₂.toFinset).card := by omega
        obtain ⟨v, hv, hvB⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨v, hv, fun h => hvB (Finset.mem_inter.mpr ⟨h, (Finset.mem_inter.mp hv).1⟩)⟩
      obtain ⟨u, hu13, huB⟩ := hex_u
      obtain ⟨v, hv23, hvB⟩ := hex_v
      -- Since `|B ∩ C₃| ≤ 1`, `u` and `v` are reachable in `G - B` along `C₃`!
      have hreach := hC₃.reachable_compl_of_inter_le_one hle1
        (List.mem_toFinset.mp (Finset.mem_inter.mp hu13).1)
        (List.mem_toFinset.mp (Finset.mem_inter.mp hv23).1) huB hvB
      obtain ⟨p⟩ := hreach
      -- Map `p` into `GI = G - I` (since `I ⊆ B`, every vertex of `p` avoids `I` AND avoids `B₀'`)!
      have huI : u ∉ I := fun h => huB (Finset.mem_union_right _ h)
      have hvI : v ∉ I := fun h => hvB (Finset.mem_union_right _ h)
      let f : G.induce (Bᶜ : Set V) →g GI :=
        { toFun := fun x => ⟨x.1, fun h => x.2 (Finset.mem_union_right _ h)⟩
          map_rel' := id }
      let hwalk : GI.Walk ⟨u, huI⟩ ⟨v, hvI⟩ := p.map f
      have huA₁' : ⟨u, huI⟩ ∈ A₁' := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hu13).2, huI⟩⟩
      have hvA₂' : ⟨v, hvI⟩ ∈ A₂' := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hv23).2, hvI⟩⟩
      obtain ⟨w, hww, hwB₀'⟩ := hB₀'_sep.hits_walk huA₁' hvA₂' hwalk
      rw [Walk.support_map, List.mem_map] at hww
      obtain ⟨⟨y, hyB⟩, _, hyw⟩ := hww
      have hyeq : y = w.1 := congrArg Subtype.val hyw
      exact hyB (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, hwB₀', hyeq.symm⟩))

/-! ## Section 5: Theorem 1A — Universal `3 · c(X)^5 ≥ 5 · n^3`, Unique Tightness, & Crossover `n = 64` -/

section Theorem1A

theorem le_ceilSqrt_iff {m t : ℕ} : ceilSqrt m ≤ t ↔ m ≤ t * t := by
  unfold ceilSqrt
  by_cases hm : m = 0
  · subst hm; simp
  · simp only [hm, ↓reduceIte]
    have h1 : Nat.sqrt (m - 1) * Nat.sqrt (m - 1) ≤ m - 1 := Nat.sqrt_le (m - 1)
    have h2 : m - 1 < (Nat.sqrt (m - 1) + 1) * (Nat.sqrt (m - 1) + 1) := Nat.lt_succ_sqrt (m - 1)
    constructor
    · intro hle
      have hsq : (Nat.sqrt (m - 1) + 1) * (Nat.sqrt (m - 1) + 1) ≤ t * t := Nat.mul_le_mul hle hle
      omega
    · intro hle
      by_contra hlt
      have ht_le : t ≤ Nat.sqrt (m - 1) := by omega
      have hsq : t * t ≤ Nat.sqrt (m - 1) * Nat.sqrt (m - 1) := Nat.mul_le_mul ht_le ht_le
      omega

theorem le_ceilDiv_iff {a b t : ℕ} (hb : 0 < b) : ceilDiv a b ≤ t ↔ a ≤ b * t := by
  unfold ceilDiv
  have hmul : (t + 1) * b = b * t + b := by ring
  constructor
  · intro h
    have h1 : a + b - 1 < (t + 1) * b :=
      (Nat.div_lt_iff_lt_mul hb).mp (by omega : (a + b - 1) / b < t + 1)
    omega
  · intro h
    have h1 : a + b - 1 < (t + 1) * b := by omega
    have h2 := (Nat.div_lt_iff_lt_mul hb).mpr h1
    omega

private theorem ceilSqrt_eq_of_bounds {m c : ℕ} (hlo : (c - 1) * (c - 1) < m) (hhi : m ≤ c * c) :
    ceilSqrt m = c := by
  apply le_antisymm (le_ceilSqrt_iff.mpr hhi)
  by_contra hlt
  have hle : ceilSqrt m ≤ c - 1 := by omega
  have := le_ceilSqrt_iff.mp hle
  omega

/-- Core integer fifth-power algebra of Theorem 1A:
for ANY `k ≥ 3, n ≥ 1, t ≥ 1` satisfying `k * n ≤ t^2` and `2 * n ≤ sElem k * t`,
we have `5 * n^3 ≤ 3 * t^5`! -/
theorem five_n3_le_three_t5_of_k_bounds {k n t : ℕ} (hk : 3 ≤ k)
    (h1 : k * n ≤ t ^ 2) (h2 : 2 * n ≤ sElem k * t) :
    5 * n ^ 3 ≤ 3 * t ^ 5 := by
  have h1sq : (k * n) ^ 2 ≤ (t ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
  have hcomb : 2 * k ^ 2 * n ^ 3 ≤ sElem k * t ^ 5 := by
    have hmul := Nat.mul_le_mul h1sq h2
    calc 2 * k ^ 2 * n ^ 3 = (k * n) ^ 2 * (2 * n) := by ring
      _ ≤ (t ^ 2) ^ 2 * (sElem k * t) := hmul
      _ = sElem k * t ^ 5 := by ring
  by_cases hk3 : k = 3
  · subst hk3; rw [sElem_three] at hcomb; omega
  · by_cases hk4 : k = 4
    · subst hk4; rw [sElem_four] at hcomb; omega
    · have hk5 : 5 ≤ k := by omega
      rw [sElem_ge_five hk5] at hcomb
      -- `2 * k^2 * n^3 ≤ k * (k + 1) * t^5`, cancel `k > 0` -> `2 * k * n^3 ≤ (k + 1) * t^5`,
      -- multiply by 3 -> `5 * (k + 1) * n^3 ≤ 6 * k * n^3 ≤ 3 * (k + 1) * t^5`!
      have hkpos : 0 < k := by omega
      have hcancel : 2 * k * n ^ 3 ≤ (k + 1) * t ^ 5 := by
        apply Nat.le_of_mul_le_mul_left _ hkpos
        calc k * (2 * k * n ^ 3) = 2 * k ^ 2 * n ^ 3 := by ring
          _ ≤ k * (k + 1) * t ^ 5 := hcomb
          _ = k * ((k + 1) * t ^ 5) := by ring
      have h56 : 5 * (k + 1) * n ^ 3 ≤ 3 * ((k + 1) * t ^ 5) := by
        calc 5 * (k + 1) * n ^ 3 = (5 * k + 5) * n ^ 3 := by ring
          _ ≤ (6 * k) * n ^ 3 := Nat.mul_le_mul_right _ (by omega)
          _ = 3 * (2 * k * n ^ 3) := by ring
          _ ≤ 3 * ((k + 1) * t ^ 5) := Nat.mul_le_mul_left 3 hcancel
      have hkp1 : 0 < k + 1 := by omega
      apply Nat.le_of_mul_le_mul_left _ hkp1
      calc (k + 1) * (5 * n ^ 3) = 5 * (k + 1) * n ^ 3 := by ring
        _ ≤ 3 * ((k + 1) * t ^ 5) := h56
        _ = (k + 1) * (3 * t ^ 5) := by ring

/-- **Theorem 1A — Unique Boundary Equality (`theorem1A_unique_equality_1125`):**
Over ALL positive integers `k ≥ 3, n ≥ 1, t ≥ 1` satisfying `k * n ≤ t^2` and `2 * n ≤ sElem k * t`,
equality `3 * t^5 = 5 * n^3` holds **if and only if** `k = 5 ∧ n = 1125 ∧ t = 75`! -/
theorem theorem1A_unique_equality_1125 {k n t : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) (ht : 1 ≤ t)
    (h1 : k * n ≤ t ^ 2) (h2 : 2 * n ≤ sElem k * t) :
    3 * t ^ 5 = 5 * n ^ 3 ↔ k = 5 ∧ n = 1125 ∧ t = 75 := by
  constructor
  · intro heq
    have h1sq : (k * n) ^ 2 ≤ (t ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
    have hcomb : 2 * k ^ 2 * n ^ 3 ≤ sElem k * t ^ 5 := by
      have hmul := Nat.mul_le_mul h1sq h2
      calc 2 * k ^ 2 * n ^ 3 = (k * n) ^ 2 * (2 * n) := by ring
        _ ≤ (t ^ 2) ^ 2 * (sElem k * t) := hmul
        _ = sElem k * t ^ 5 := by ring
    have hn3_pos : 0 < n ^ 3 := by positivity
    have ht5_pos : 0 < t ^ 5 := by positivity
    by_cases hk3 : k = 3
    · subst hk3; rw [sElem_three] at hcomb; omega
    · by_cases hk4 : k = 4
      · subst hk4; rw [sElem_four] at hcomb; omega
      · by_cases hk5 : k = 5
        · subst hk5
          rw [sElem_ge_five (by omega)] at hcomb h2
          -- `3 * t^5 = 5 * n^3` together with `5 * n ≤ t^2` and `2 * n ≤ 30 * t` (i.e. `n ≤ 15 * t`)
          -- forces BOTH inequalities to be exact equalities!
          have hn_le : n ≤ 15 * t := by omega
          have h1eq : 5 * n = t ^ 2 := by
            by_contra hne
            have hstrict : 5 * n + 1 ≤ t ^ 2 := by omega
            have hmul1 : (5 * n) ^ 2 < (t ^ 2) ^ 2 := by nlinarith
            have hmul2 : (5 * n) ^ 2 * n < (t ^ 2) ^ 2 * (15 * t) := by nlinarith
            have hlhs : (5 * n) ^ 2 * n = 25 * n ^ 3 := by ring
            have hrhs : (t ^ 2) ^ 2 * (15 * t) = 15 * t ^ 5 := by ring
            omega
          have h2eq : n = 15 * t := by
            by_contra hne
            have hstrict : n + 1 ≤ 15 * t := by omega
            have hmul2 : (5 * n) ^ 2 * n < (t ^ 2) ^ 2 * (15 * t) := by
              rw [h1eq]; nlinarith
            have hlhs : (5 * n) ^ 2 * n = 25 * n ^ 3 := by ring
            have hrhs : (t ^ 2) ^ 2 * (15 * t) = 15 * t ^ 5 := by ring
            omega
          have ht75 : t = 75 := by
            have : t * t = 75 * t := by
              calc t * t = t ^ 2 := by ring
                _ = 5 * n := h1eq.symm
                _ = 5 * (15 * t) := by rw [h2eq]
                _ = 75 * t := by ring
            exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < t) this
          have hn1125 : n = 1125 := by omega
          exact ⟨rfl, hn1125, ht75⟩
        · -- `k ≥ 6`: strict inequality `5 * n^3 < 3 * t^5`!
          have hk6 : 6 ≤ k := by omega
          rw [sElem_ge_five (by omega)] at hcomb
          have hcancel : 2 * k * n ^ 3 ≤ (k + 1) * t ^ 5 := by
            apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < k)
            calc k * (2 * k * n ^ 3) = 2 * k ^ 2 * n ^ 3 := by ring
              _ ≤ k * (k + 1) * t ^ 5 := hcomb
              _ = k * ((k + 1) * t ^ 5) := by ring
          have hstrict : (k + 1) * (5 * n ^ 3) < (k + 1) * (3 * t ^ 5) := by
            calc (k + 1) * (5 * n ^ 3) = (5 * k + 5) * n ^ 3 := by ring
              _ < (6 * k) * n ^ 3 := Nat.mul_lt_mul_of_pos_right (by omega) hn3_pos
              _ = 3 * (2 * k * n ^ 3) := by ring
              _ ≤ 3 * ((k + 1) * t ^ 5) := Nat.mul_le_mul_left 3 hcancel
              _ = (k + 1) * (3 * t ^ 5) := by ring
          have : 5 * n ^ 3 < 3 * t ^ 5 := Nat.lt_of_mul_lt_mul_left hstrict
          omega
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-- The initial value of the minimum gives `bNew n ≤ n`. The next lemma, `bNew_le_newCand`,
handles the individual candidates for `3 ≤ k ≤ n + 3`. -/
theorem bNew_le_self (n : ℕ) : bNew n ≤ n := by
  unfold bNew
  have h : ∀ (S : Finset ℕ) (init : ℕ), S.fold min init id ≤ init := by
    intro S init
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact min_le_of_right_le ih
  exact h _ n

theorem bNew_le_newCand {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ n + 3) :
    bNew n ≤ newCand n k := by
  unfold bNew
  have hmem : newCand n k ∈ (Finset.Icc 3 (n + 3)).image (newCand n) :=
    Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk3, hkn⟩, rfl⟩
  have h : ∀ (S : Finset ℕ) (init x : ℕ), x ∈ S → S.fold min init id ≤ x := by
    intro S init x hx
    induction S using Finset.induction_on with
    | empty => exact absurd hx (Finset.notMem_empty _)
    | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hxs
      · exact min_le_left _ _
      · exact min_le_of_right_le (ih hxs)
  exact h _ n _ hmem

/-- **Theorem 1A (Primary General Theorem — Universal Constant-Free Longest-Cycle Inequality):**
Every finite connected vertex-transitive simple graph `G` on `n = Fintype.card V ≥ 3` vertices
satisfies BOTH the universal polynomial law
$$3 \cdot c(G)^5 \ge 5 \cdot n^3$$
AND the sharpened finite-`n` envelope bound `c(G) ≥ B_new(n)`, unconditionally! -/
theorem theorem1A_universal_3c5_ge_5n3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hvt : IsVertexTransitive G) (hn : 3 ≤ Fintype.card V) :
    5 * Fintype.card V ^ 3 ≤ 3 * circumference G ^ 5 ∧ bNew (Fintype.card V) ≤ circumference G := by
  classical
  have : Nonempty V := hconn.nonempty
  set n := Fintype.card V
  set t := circumference G
  -- Case 1: `t = n` (Hamiltonian!).
  by_cases hham : t = n
  · refine ⟨?_, ?_⟩
    · rw [hham]
      have h9 : 9 ≤ n ^ 2 := by nlinarith
      have h1 : 5 * n ^ 3 ≤ 27 * n ^ 3 := by omega
      have h2 : 27 * n ^ 3 ≤ 3 * n ^ 5 := by
        calc 27 * n ^ 3 = 3 * (9 * n ^ 3) := by ring
          _ ≤ 3 * (n ^ 2 * n ^ 3) := Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ h9)
          _ = 3 * n ^ 5 := by ring
      omega
    · rw [hham]; exact bNew_le_self n
  · -- Case 2: `t < n`. Since connected VT on `n ≥ 3` has `d ≥ 2` and `d = 2` is Hamiltonian,
    -- we must have `d ≥ 3`!
    have hlt_n : t < n := lt_of_le_of_ne (circumference_le_card G) hham
    obtain ⟨d, hreg⟩ := hvt.exists_isKRegular
    have hd2 : ∀ v : V, 2 ≤ G.degree v := hvt.two_le_degree_of_connected hconn hn
    have hd3 : ∀ v : V, 3 ≤ G.degree v := by
      intro v
      have hv2 := hd2 v
      by_contra hlt
      have hd_eq2 : d = 2 := by have := hreg v; omega
      have hreg2 : IsKRegular G 2 := fun u => (hreg u).trans hd_eq2
      have hH := isHamiltonian_of_connected_two_regular hconn hreg2 hn
      exact hham ((isHamiltonian_iff_circumference_eq_card hn).mp hH)
    -- By Lemma 1.2 (Watkins 1970), `G` is `3`-vertex-connected!
    have h3 : IsKVertexConnected G 3 := vt_three_connected hconn hvt hd3
    -- `G` contains at least one longest cycle `C₀` (since `d ≥ 3 ≥ 2`).
    have ht3 : 3 ≤ t := three_le_circumference_of_min_degree_ge_two hd2
    obtain ⟨C₀, hC₀, hC₀len⟩ := hasCycleOfLength_circumference (by omega : 0 < t)
    -- Show there exists another longest cycle with a DIFFERENT vertex set (otherwise `C₀.toFinset = univ`
    -- by VT, contradicting `t < n`!).
    have hex_diff : ∃ D₁ D₂ : List V, IsSimpleCycle G D₁ ∧ IsSimpleCycle G D₂ ∧
        D₁.length = t ∧ D₂.length = t ∧ D₁.toFinset ≠ D₂.toFinset := by
      -- Since `C₀.toFinset.card = t < n = univ.card`, pick `w ∉ C₀.toFinset` and `u ∈ C₀.toFinset`,
      -- and map `C₀` by `σ : G ≃g G` with `σ u = w`!
      have hlt_card : C₀.toFinset.card < (Finset.univ : Finset V).card := by
        rw [List.toFinset_card_of_nodup hC₀.2.1, hC₀len, Finset.card_univ]; exact hlt_n
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_card
      have hu : C₀.head hC₀.toSimplePath.1 ∈ C₀.toFinset :=
        List.mem_toFinset.mpr (List.head_mem _)
      obtain ⟨σ, hσ⟩ := hvt (C₀.head hC₀.toSimplePath.1) w
      refine ⟨C₀, C₀.map σ, hC₀, hC₀.map_iso σ, hC₀len, by simpa using hC₀len, ?_⟩
      intro heq
      apply hw
      rw [heq, List.mem_toFinset, List.mem_map]
      exact ⟨C₀.head hC₀.toSimplePath.1, List.head_mem _, hσ⟩
    -- Minimize `k = |V(D₁) ∩ V(D₂)|` over all pairs of longest cycles with `V(D₁) ≠ V(D₂)`!
    let kSet : Finset ℕ := (Finset.range (n + 1)).filter (fun m =>
      ∃ D₁ D₂ : List V, IsSimpleCycle G D₁ ∧ IsSimpleCycle G D₂ ∧
        D₁.length = t ∧ D₂.length = t ∧ D₁.toFinset ≠ D₂.toFinset ∧
        (D₁.toFinset ∩ D₂.toFinset).card = m)
    have hkSet_ne : kSet.Nonempty := by
      obtain ⟨D₁, D₂, hD₁, hD₂, hl₁, hl₂, hne⟩ := hex_diff
      refine ⟨(D₁.toFinset ∩ D₂.toFinset).card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
        D₁, D₂, hD₁, hD₂, hl₁, hl₂, hne, rfl⟩⟩
      have := Finset.card_le_univ (D₁.toFinset ∩ D₂.toFinset)
      omega
    let k := kSet.min' hkSet_ne
    have hk_mem := Finset.mem_filter.mp (Finset.min'_mem kSet hkSet_ne)
    obtain ⟨C₁, C₂, hC₁, hC₂, ht₁, ht₂, hne_set, hk_eq⟩ := hk_mem.2
    change (C₁.toFinset ∩ C₂.toFinset).card = k at hk_eq
    have hmin_k : ∀ D₁ D₂ : List V, IsSimpleCycle G D₁ → IsSimpleCycle G D₂ →
        D₁.length = t → D₂.length = t → D₁.toFinset ≠ D₂.toFinset →
        (C₁.toFinset ∩ C₂.toFinset).card ≤ (D₁.toFinset ∩ D₂.toFinset).card := by
      intro D₁ D₂ hD₁ hD₂ hl₁ hl₂ hne
      rw [hk_eq]
      refine Finset.min'_le kSet (D₁.toFinset ∩ D₂.toFinset).card ?_
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, D₁, D₂, hD₁, hD₂, hl₁, hl₂, hne, rfl⟩
      have := Finset.card_le_univ (D₁.toFinset ∩ D₂.toFinset)
      omega
    -- Apply Lemma 1.4!
    obtain ⟨hk3, B, hB_card, hB_hit⟩ :=
      exists_refined_separator_hit_ge_two h3 hC₁ hC₂ ht₁ ht₂ hne_set hmin_k
    rw [hk_eq] at hk3 hB_card
    -- Bound 1 via Lemma 1.1 on `(C₁.toFinset, C₁.toFinset)` with `r = k`: `k * n ≤ t^2`!
    have hhit_k : ∀ σ : G ≃g G, k ≤ (C₁.toFinset ∩ C₁.toFinset.image σ).card := by
      intro σ
      have hmap_finset : C₁.toFinset.image σ = (C₁.map σ).toFinset := by
        ext x; simp
      rw [hmap_finset]
      by_cases hsame : C₁.toFinset = (C₁.map σ).toFinset
      · rw [← hsame, Finset.inter_self, List.toFinset_card_of_nodup hC₁.2.1, ht₁]
        rw [← hk_eq]
        have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := C₁.toFinset) (s₂ := C₂.toFinset))
        rwa [List.toFinset_card_of_nodup hC₁.2.1, ht₁] at hle
      · rw [← hk_eq]
        exact hmin_k C₁ (C₁.map σ) hC₁ (hC₁.map_iso σ) ht₁ (by simpa using ht₁) hsame
    have hkn_le_t2 : k * n ≤ t ^ 2 := by
      have h := transitive_hitting_card_mul_ge hvt C₁.toFinset C₁.toFinset k hhit_k
      rw [List.toFinset_card_of_nodup hC₁.2.1, ht₁] at h
      simpa [sq] using h
    -- Bound 2 via Lemma 1.1 on `(B, C₁.toFinset)` with `r = 2`: `2 * n ≤ sElem k * t`!
    have hhit_2 : ∀ σ : G ≃g G, 2 ≤ (B ∩ C₁.toFinset.image σ).card := by
      intro σ
      have hmap_finset : C₁.toFinset.image σ = (C₁.map σ).toFinset := by
        ext x; simp
      rw [hmap_finset]
      exact hB_hit (C₁.map σ) (hC₁.map_iso σ) (by simpa using ht₁)
    have h2n_le_st : 2 * n ≤ sElem k * t := by
      have h := transitive_hitting_card_mul_ge hvt B C₁.toFinset 2 hhit_2
      rw [List.toFinset_card_of_nodup hC₁.2.1, ht₁] at h
      exact h.trans (Nat.mul_le_mul_right t hB_card)
    -- Conclude BOTH `5 * n^3 ≤ 3 * t^5` AND `bNew n ≤ t`!
    refine ⟨five_n3_le_three_t5_of_k_bounds hk3 hkn_le_t2 h2n_le_st, ?_⟩
    have hk_le_n : k ≤ n + 3 := by
      have := Finset.card_le_univ (C₁.toFinset ∩ C₂.toFinset)
      omega
    have hle_cand : newCand n k ≤ t := by
      unfold newCand
      refine max_le ?_ ?_
      · rw [le_ceilSqrt_iff]; simpa [sq] using hkn_le_t2
      · have hs_pos : 0 < sElem k := by unfold sElem; split_ifs <;> nlinarith
        rw [le_ceilDiv_iff hs_pos]; exact h2n_le_st
    exact (bNew_le_newCand hk3 hk_le_n).trans hle_cand

/-- **Exact Babai Crossover & Tightness Witness Certificate (`theorem1A_babai_crossover_64`):**
Certifies in pure kernel reduction:
- `bNew n = babaiBound n` for all `3 ≤ n ≤ 63`,
- `bNew 64 = 15 > 14 = babaiBound 64` (exact first crossover at `n = 64`),
- boundary crossover check `bDevos 444 = 37 = babaiBound 444` and `bDevos 445 = 38 > 37 = babaiBound 445`,
- `bNew 1125 = 75` with exact equality `3 * 75^5 = 5 * 1125^3`. -/
theorem theorem1A_babai_crossover_64 :
    (∀ n : Fin 64, 3 ≤ n.1 → bNew n.1 = babaiBound n.1) ∧
    bNew 64 = 15 ∧ babaiBound 64 = 14 ∧
    bDevos 444 = 37 ∧ babaiBound 444 = 37 ∧
    bDevos 445 = 38 ∧ babaiBound 445 = 37 ∧
    bNew 1125 = 75 ∧ 3 * 75 ^ 5 = 5 * 1125 ^ 3 := by
  have hfold_lb : ∀ {S : Finset ℕ} {init lb : ℕ},
      lb ≤ init → (∀ x ∈ S, lb ≤ x) → lb ≤ S.fold min init id := by
    intro S init lb hinit hall
    induction S using Finset.induction_on with
    | empty => simpa using hinit
    | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact le_min (hall a (Finset.mem_insert_self a s))
        (ih (fun x hx => hall x (Finset.mem_insert_of_mem hx)))
  have hfold_ub : ∀ {S : Finset ℕ} {init x : ℕ}, x ∈ S → S.fold min init id ≤ x := by
    intro S init x hx
    induction S using Finset.induction_on with
    | empty => exact absurd hx (Finset.notMem_empty _)
    | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hxs
      · exact min_le_left _ _
      · exact min_le_of_right_le (ih hxs)
  have hcs64 : ceilSqrt (3 * 64) = 14 := ceilSqrt_eq_of_bounds (by norm_num) (by norm_num)
  have hcs444 : ceilSqrt (3 * 444) = 37 := ceilSqrt_eq_of_bounds (by norm_num) (by norm_num)
  have hcs445 : ceilSqrt (3 * 445) = 37 := ceilSqrt_eq_of_bounds (by norm_num) (by norm_num)
  have hcs1125 : ceilSqrt (5 * 1125) = 75 := ceilSqrt_eq_of_bounds (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Check `n = 3..63` via fast `bNew` upper & lower bounds!
    intro ⟨n, hn⟩ h3
    have hb_eq : babaiBound n = ceilSqrt (3 * n) := by
      unfold babaiBound
      apply min_eq_right
      rw [le_ceilSqrt_iff]; nlinarith
    rw [hb_eq]
    apply le_antisymm
    · have hle3 : bNew n ≤ newCand n 3 := bNew_le_newCand le_rfl (by omega)
      have hcd : ceilDiv (2 * n) (sElem 3) ≤ ceilSqrt (3 * n) := by
        rw [sElem_three, le_ceilDiv_iff (by omega)]
        have hsq : 3 * n ≤ ceilSqrt (3 * n) * ceilSqrt (3 * n) := le_ceilSqrt_iff.mp le_rfl
        have h14 : n ≤ 60 ∨ n = 61 ∨ n = 62 ∨ n = 63 := by omega
        rcases h14 with h60 | rfl | rfl | rfl
        · nlinarith
        · have : ceilSqrt (3 * 61) = 14 := ceilSqrt_eq_of_bounds (by norm_num) (by norm_num)
          omega
        · have : ceilSqrt (3 * 62) = 14 := ceilSqrt_eq_of_bounds (by norm_num) (by norm_num)
          omega
        · have : ceilSqrt (3 * 63) = 14 := ceilSqrt_eq_of_bounds (by norm_num) (by norm_num)
          omega
      have hmax : newCand n 3 = ceilSqrt (3 * n) := max_eq_left hcd
      rw [hmax] at hle3
      exact hle3
    · unfold bNew
      apply hfold_lb
      · rw [le_ceilSqrt_iff]; nlinarith
      · intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨k, hk, rfl⟩ := hx
        rw [Finset.mem_Icc] at hk
        refine le_trans ?_ (le_max_left _ _)
        rw [le_ceilSqrt_iff]
        have hsq : k * n ≤ ceilSqrt (k * n) * ceilSqrt (k * n) := le_ceilSqrt_iff.mp le_rfl
        have h3k : 3 * n ≤ k * n := Nat.mul_le_mul_right n hk.1
        exact h3k.trans hsq
  · -- `bNew 64 = 15`: upper bound via `k = 3` (`newCand 64 3 = max 14 15 = 15`), lower bound via `k ≥ 3`!
    have hnc64 : newCand 64 3 = 15 := by
      unfold newCand ceilDiv; rw [sElem_three, hcs64]; norm_num
    apply le_antisymm
    · exact (bNew_le_newCand (n := 64) (k := 3) le_rfl (by omega)).trans hnc64.le
    · unfold bNew
      apply hfold_lb (by omega)
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      rw [Finset.mem_Icc] at hk
      by_cases hk3 : k = 3
      · subst hk3; omega
      · refine le_trans ?_ (le_max_left _ _)
        have hk4 : 4 ≤ k := by omega
        by_contra hlt
        have hle14 : ceilSqrt (k * 64) ≤ 14 := by omega
        have := le_ceilSqrt_iff.mp hle14
        omega
  · unfold babaiBound; rw [hcs64]; norm_num
  · -- `bDevos 444 = 37`: upper bound `k = 3` (`max 37 37 = 37`), lower bound `k ≥ 3` (`ceilSqrt(3*444) = 37`)!
    have hdc444 : devosCand 444 3 = 37 := by
      unfold devosCand ceilDiv; rw [hcs444]; norm_num
    apply le_antisymm
    · unfold bDevos
      have hmem : devosCand 444 3 ∈ (Finset.Icc 3 (444 + 3)).image (devosCand 444) :=
        Finset.mem_image.mpr ⟨3, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
      exact (hfold_ub hmem).trans hdc444.le
    · unfold bDevos
      apply hfold_lb (by omega)
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      rw [Finset.mem_Icc] at hk
      refine le_trans ?_ (le_max_left _ _)
      by_contra hlt
      have hle : ceilSqrt (k * 444) ≤ 36 := by omega
      have := le_ceilSqrt_iff.mp hle
      nlinarith [hk.1]
  · unfold babaiBound; rw [hcs444]; norm_num
  · -- `bDevos 445 = 38`: upper bound `k = 3` (`max 37 38 = 38`), lower bound `k = 3 -> 38`, `k ≥ 4 -> ceilSqrt(4*445) = 43 ≥ 38`!
    have hdc445 : devosCand 445 3 = 38 := by
      unfold devosCand ceilDiv; rw [hcs445]; norm_num
    apply le_antisymm
    · unfold bDevos
      have hmem : devosCand 445 3 ∈ (Finset.Icc 3 (445 + 3)).image (devosCand 445) :=
        Finset.mem_image.mpr ⟨3, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
      exact (hfold_ub hmem).trans hdc445.le
    · unfold bDevos
      apply hfold_lb (by omega)
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      rw [Finset.mem_Icc] at hk
      by_cases hk3 : k = 3
      · subst hk3; omega
      · refine le_trans ?_ (le_max_left _ _)
        by_contra hlt
        have hle : ceilSqrt (k * 445) ≤ 37 := by omega
        have := le_ceilSqrt_iff.mp hle
        have hk4 : 4 ≤ k := by omega
        nlinarith
  · unfold babaiBound; rw [hcs445]; norm_num
  · -- `bNew 1125 = 75`: upper bound `k = 5` (`max 75 75 = 75`), lower bound from `five_n3_le_three_t5_of_k_bounds`!
    have hnc1125 : newCand 1125 5 = 75 := by
      unfold newCand ceilDiv; rw [sElem_ge_five (by omega), hcs1125]; norm_num
    apply le_antisymm
    · exact (bNew_le_newCand (n := 1125) (k := 5) (by omega) (by omega)).trans hnc1125.le
    · unfold bNew
      apply hfold_lb (by omega)
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      rw [Finset.mem_Icc] at hk
      set t := newCand 1125 k
      have h1 : k * 1125 ≤ t ^ 2 := by
        rw [sq, ← le_ceilSqrt_iff]; exact le_max_left _ _
      have hs_pos : 0 < sElem k := by unfold sElem; split_ifs <;> nlinarith [hk.1]
      have h2 : 2 * 1125 ≤ sElem k * t := by
        rw [← le_ceilDiv_iff hs_pos]; exact le_max_right _ _
      have h5 := five_n3_le_three_t5_of_k_bounds hk.1 h1 h2
      by_contra hlt
      have ht74 : t ≤ 74 := by omega
      have h74 : t ^ 5 ≤ 74 ^ 5 := Nat.pow_le_pow_left ht74 5
      norm_num at h5 h74
      omega
  · norm_num

/-- **Exact Universal DeVos-vs-Babai Crossover (`theorem1A_devos_crossover_445`):**
Certifies across ALL integers `3 ≤ n ≤ 444` that DeVos's elementary envelope `bDevos n` equals
Babai's bound `babaiBound n`, and strictly beats it for the first time at `n = 445` (`38 > 37`). -/
theorem theorem1A_devos_crossover_445 :
    (∀ n : Fin 445, 3 ≤ n.1 → bDevos n.1 = babaiBound n.1) ∧
    bDevos 445 = 38 ∧ babaiBound 445 = 37 := by
  have hfold_lb : ∀ {S : Finset ℕ} {init lb : ℕ},
      lb ≤ init → (∀ x ∈ S, lb ≤ x) → lb ≤ S.fold min init id := by
    intro S init lb hinit hall
    induction S using Finset.induction_on with
    | empty => simpa using hinit
    | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact le_min (hall a (Finset.mem_insert_self a s))
        (ih (fun x hx => hall x (Finset.mem_insert_of_mem hx)))
  have hfold_ub : ∀ {S : Finset ℕ} {init x : ℕ}, x ∈ S → S.fold min init id ≤ x := by
    intro S init x hx
    induction S using Finset.induction_on with
    | empty => exact absurd hx (Finset.notMem_empty _)
    | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hxs
      · exact min_le_left _ _
      · exact min_le_of_right_le (ih hxs)
  refine ⟨?_, theorem1A_babai_crossover_64.2.2.2.2.2.1, theorem1A_babai_crossover_64.2.2.2.2.2.2.1⟩
  intro ⟨n, hn⟩ h3
  have hb_eq : babaiBound n = ceilSqrt (3 * n) := by
    unfold babaiBound
    apply min_eq_right
    rw [le_ceilSqrt_iff]; nlinarith
  rw [hb_eq]
  apply le_antisymm
  · have hmem3 : devosCand n 3 ∈ (Finset.Icc 3 (n + 3)).image (devosCand n) :=
      Finset.mem_image.mpr ⟨3, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
    have hle3 : bDevos n ≤ devosCand n 3 := hfold_ub hmem3
    have hcd : ceilDiv n (3 * (3 + 1)) ≤ ceilSqrt (3 * n) := by
      rw [le_ceilDiv_iff (by omega)]
      have hsq : 3 * n ≤ ceilSqrt (3 * n) * ceilSqrt (3 * n) := le_ceilSqrt_iff.mp le_rfl
      by_cases h432 : n ≤ 432
      · nlinarith [Nat.mul_le_mul_right n h432]
      · have hgt36 : 36 < ceilSqrt (3 * n) := by
          by_contra hle36
          have h36 : ceilSqrt (3 * n) ≤ 36 := by omega
          have := le_ceilSqrt_iff.mp h36
          omega
        omega
    have hmax : devosCand n 3 = ceilSqrt (3 * n) := max_eq_left hcd
    rw [hmax] at hle3
    exact hle3
  · unfold bDevos
    apply hfold_lb
    · rw [le_ceilSqrt_iff]; nlinarith
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      rw [Finset.mem_Icc] at hk
      refine le_trans ?_ (le_max_left _ _)
      rw [le_ceilSqrt_iff]
      have hsq : k * n ≤ ceilSqrt (k * n) * ceilSqrt (k * n) := le_ceilSqrt_iff.mp le_rfl
      have h3k : 3 * n ≤ k * n := Nat.mul_le_mul_right n hk.1
      exact h3k.trans hsq

end Theorem1A

end LovaszVT
