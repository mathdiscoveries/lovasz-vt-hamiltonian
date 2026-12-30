/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LovaszVT.Basic
public import LovaszVT.CubicTruncation
public import Mathlib.Combinatorics.SimpleGraph.Trails

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto

/-!
# Prong 2B: `d`-Clique-Replacement Supereulerian Equivalence & Unconditional `d ≥ 4` VT Healing

Generated and checked by AI systems.

Formalizes completely from first principles over Mathlib `SimpleGraph`:

1. **Euler's Circuit Theorem (`exists_eulerian_circuit`):**
   Every finite connected simple graph `H` in which every vertex has even degree admits a closed
   Eulerian trail (`p : H.Walk u₀ u₀`, `p.IsEulerian`) via Hierholzer's splicing argument.
2. **Theorem 2B(1) — Supereulerian Equivalence (`cliqueReplacement_hamiltonian_iff_supereulerian`;
   Alspach–Dobson 2015 / Harary–Nash-Williams 1965):**
   For every finite `d`-regular simple graph `G` (`d ≥ 3`, `|V| ≥ 2`),
   `IsHamiltonian (CliqueReplacement G) ↔ IsSupereulerian G`.
3. **Theorem 2B(2) — Universal Even-Degree Healing (`cliqueReplacement_even_regular_hamiltonian`):**
   For every finite connected `2m`-regular simple graph `G` (`m ≥ 2`), `CliqueReplacement G` is
   unconditionally Hamiltonian.
4. **Mader's Theorem (`mader_vt_edge_connectivity`, 1971):**
   Every finite connected vertex-transitive `d`-regular simple graph `G` is `d`-edge-connected
   (`d ≤ (edgeBoundary G A).card` for every nonempty proper `A ⊂ V`).
5. **4-Edge-Cut-Connectivity Sufficient Corollary of Nash-Williams–Tutte Tree-Packing
   (`k = 2`, `exists_two_edge_disjoint_spanning_trees`, 1961):**
   Every finite `4`-edge-cut-connected simple graph `G` (`|V| ≥ 1`) contains two edge-disjoint
   spanning trees `T₁, T₂ ≤ G`, proved directly via the chordless augmenting-path reachability
   exchange lemma (narrower than the full vertex-partition characterization, which also covers
   graphs such as `K_4` with minimum edge cut `3`).
6. **Jaeger's Parity-Forest Theorem (`jaeger_supereulerian_of_two_spanning_trees`, 1979):**
   Any graph containing two edge-disjoint spanning trees is supereulerian.
7. **Theorem 2B(3) — Unconditional `d ≥ 4` Connected VT Healing
   (`vt_deg_ge_four_cliqueReplacement_hamiltonian`):**
   For EVERY finite connected vertex-transitive simple graph `G` of valency `d ≥ 4` (even or odd),
   `CliqueReplacement G` is unconditionally Hamiltonian.
-/

@[expose] public section

namespace LovaszVT

open Finset SimpleGraph

/-! ## Section 1: Supereulerianity & Euler's Circuit Theorem (Hierholzer) -/

section EulerCircuit

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
theorem allEvenDegree_iff (H : SimpleGraph V) [DecidableRel H.Adj] :
    AllEvenDegree H ↔ ∀ v : V, Even (H.degree v) := by
  unfold AllEvenDegree
  refine forall_congr' (fun v => ?_)
  suffices ∀ (i₁ i₂ : Fintype (H.neighborSet v)),
      @SimpleGraph.degree V H v i₁ = @SimpleGraph.degree V H v i₂ by
    rw [this _ _]
  intro i₁ i₂
  simp only [SimpleGraph.degree, SimpleGraph.neighborFinset, Set.toFinset_card]
  exact @Fintype.card_congr _ _ i₁ i₂ (Equiv.refl _)

omit [Fintype V] in
/-- Count of edges of a trail `p` incident to `v` equals the cardinality of the finset of edges
of `p` containing `v`. -/
private theorem countP_edges_eq_card_filter {H : SimpleGraph V} {u w : V}
    {p : H.Walk u w} (hp : p.IsTrail) (v : V) :
    p.edges.countP (fun e : Sym2 V => decide (v ∈ e)) =
      (p.edges.toFinset.filter (fun e : Sym2 V => v ∈ e)).card := by
  have h1 : p.edges.countP (fun e : Sym2 V => decide (v ∈ e)) =
      (p.edges.filter (fun e : Sym2 V => decide (v ∈ e))).length :=
    List.countP_eq_length_filter
  rw [h1]
  have hnod : (p.edges.filter (fun e : Sym2 V => decide (v ∈ e))).Nodup :=
    hp.edges_nodup.filter _
  rw [← List.toFinset_card_of_nodup hnod]
  congr 1
  ext e
  simp

/-- In any finite graph with all even degrees, every non-isolated vertex lies on a non-nil closed
trail. -/
theorem exists_nonnil_closed_trail_at {H : SimpleGraph V} [DecidableRel H.Adj]
    (heven : ∀ v : V, Even (H.degree v)) {u : V} (hdeg : 0 < H.degree u) :
    ∃ q : H.Walk u u, q.IsTrail ∧ ¬ q.Nil := by
  classical
  -- Maximize trail length over all trails starting at `u` (bounded by `|E(H)|`).
  let Lset : Finset ℕ := (Finset.range (H.edgeFinset.card + 1)).filter
    (fun k => ∃ (w : V) (p : H.Walk u w), p.IsTrail ∧ p.length = k)
  have h0_mem : 0 ∈ Lset := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), u, Walk.nil, Walk.IsTrail.nil, rfl⟩
  let kMax := Lset.max' ⟨0, h0_mem⟩
  have hkMax_mem := Finset.mem_filter.mp (Finset.max'_mem Lset ⟨0, h0_mem⟩)
  obtain ⟨w, p, hp_trail, hp_len⟩ := hkMax_mem.2
  -- First, `kMax ≥ 1` because `H.degree u > 0` yields a 1-edge trail from `u`.
  have hkMax_pos : 1 ≤ kMax := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hdeg
    have huv : H.Adj u v := (mem_neighborFinset _ _ _).mp hv
    have h1_mem : 1 ∈ Lset := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, v, Walk.cons huv Walk.nil, ?_, rfl⟩
      · have : 0 < H.edgeFinset.card := Finset.card_pos.mpr ⟨s(u, v), mem_edgeFinset.mpr huv⟩
        omega
      · exact ⟨by simp⟩
    exact Finset.le_max' Lset 1 h1_mem
  -- Second, `w = u`; otherwise `p` has odd incidence at `w` < even `H.degree w`, so we can extend `p`!
  have hwu : w = u := by
    by_contra hne
    have hodd : ¬ Even (p.edges.countP (fun e => decide (w ∈ e))) := by
      have hiff := hp_trail.even_countP_edges_iff w
      intro hev
      have := hiff.mp (by simpa using hev) (Ne.symm hne)
      exact this.2 rfl
    -- Map incident edges of `w` in `p` into `H.neighborFinset w`.
    let usedNbrs : Finset V := (H.neighborFinset w).filter (fun z => s(w, z) ∈ p.edges)
    have hcard_used : usedNbrs.card = p.edges.countP (fun e => decide (w ∈ e)) := by
      rw [countP_edges_eq_card_filter hp_trail w]
      refine Finset.card_bij (fun z _ => s(w, z)) ?_ ?_ ?_
      · intro z hz
        simp only [usedNbrs, Finset.mem_filter, mem_neighborFinset] at hz
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hz.2, Sym2.mem_mk_left w z⟩
      · intro z₁ _ z₂ _ heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
        · exact h
        · exact h2.trans h1
      · intro e he
        simp only [Finset.mem_filter, List.mem_toFinset] at he
        have heH : e ∈ H.edgeSet := p.edges_subset_edgeSet he.1
        obtain ⟨z, hz_eq⟩ := Sym2.mem_iff_exists.mp he.2
        subst hz_eq
        exact ⟨z, Finset.mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr heH, he.1⟩, rfl⟩
    have hlt : usedNbrs.card < (H.neighborFinset w).card := by
      have hle : usedNbrs.card ≤ (H.neighborFinset w).card := Finset.card_le_card (Finset.filter_subset _ _)
      have hne_card : usedNbrs.card ≠ (H.neighborFinset w).card := by
        intro heq
        apply hodd
        rw [← hcard_used, heq]
        exact heven w
      omega
    obtain ⟨z, hzN, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hwz : H.Adj w z := (mem_neighborFinset _ _ _).mp hzN
    have hnot_in : s(w, z) ∉ p.edges := fun hm =>
      hz_not (Finset.mem_filter.mpr ⟨hzN, hm⟩)
    let p' : H.Walk u z := p.concat hwz
    have hp'_trail : p'.IsTrail := by
      refine ⟨?_⟩
      dsimp only [p']
      rw [Walk.edges_concat, List.concat_eq_append, List.nodup_append]
      refine ⟨hp_trail.edges_nodup, List.nodup_singleton _, fun e he e' he' h => ?_⟩
      simp only [List.mem_singleton] at he'
      subst he'; subst h; exact hnot_in he
    have hp'_len : p'.length = kMax + 1 := by simp [p', hp_len, kMax]
    have hle_edges : p'.length ≤ H.edgeFinset.card := by
      rw [← Walk.length_edges p', ← List.toFinset_card_of_nodup hp'_trail.edges_nodup]
      refine Finset.card_le_card (fun e he => ?_)
      rw [List.mem_toFinset] at he
      exact mem_edgeFinset.mpr (p'.edges_subset_edgeSet he)
    have hmem' : kMax + 1 ∈ Lset := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), z, p', hp'_trail, hp'_len⟩
    have := Finset.le_max' Lset (kMax + 1) hmem'
    omega
  subst hwu
  refine ⟨p, hp_trail, ?_⟩
  intro hnil
  have : p.length = 0 := by cases hnil; rfl
  omega

/-- Deleting the edges of a closed trail preserves even parity of every vertex degree. -/
private theorem deleteEdges_closed_trail_even_degree {H : SimpleGraph V} [DecidableRel H.Adj]
    (heven : ∀ v : V, Even (H.degree v)) {u : V} {p : H.Walk u u} (hp : p.IsTrail) :
    let H' := H.deleteEdges p.edgeSet
    ∀ [DecidableRel H'.Adj] (v : V), Even (H'.degree v) := by
  intro H' _ v
  have hp_even : Even (p.edges.countP (fun e => decide (v ∈ e))) := by
    simpa using (hp.even_countP_edges_iff v).mpr (fun h => absurd rfl h)
  -- Partition `H.neighborFinset v` into `H'.neighborFinset v` and `{w ∈ N_H(v) | s(v, w) ∈ p.edges}`.
  let usedNbrs : Finset V := (H.neighborFinset v).filter (fun w => s(v, w) ∈ p.edges)
  have hcard_used : usedNbrs.card = p.edges.countP (fun e => decide (v ∈ e)) := by
    rw [countP_edges_eq_card_filter hp v]
    refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
    · intro w hw
      simp only [usedNbrs, Finset.mem_filter, mem_neighborFinset] at hw
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hw.2, Sym2.mem_mk_left v w⟩
    · intro w₁ _ w₂ _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
    · intro e he
      simp only [Finset.mem_filter, List.mem_toFinset] at he
      have heH : e ∈ H.edgeSet := p.edges_subset_edgeSet he.1
      obtain ⟨w, hw_eq⟩ := Sym2.mem_iff_exists.mp he.2
      subst hw_eq
      exact ⟨w, Finset.mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr heH, he.1⟩, rfl⟩
  have hdisj : Disjoint (H'.neighborFinset v) usedNbrs := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [mem_neighborFinset, deleteEdges_adj] at hw1
    simp only [usedNbrs, Finset.mem_filter] at hw2
    exact hw1.2 hw2.2
  have hunion : H'.neighborFinset v ∪ usedNbrs = H.neighborFinset v := by
    ext w
    simp only [Finset.mem_union, mem_neighborFinset, H', deleteEdges_adj, usedNbrs, Finset.mem_filter,
      Walk.mem_edgeSet]
    tauto
  have hsum : H'.degree v + usedNbrs.card = H.degree v := by
    rw [SimpleGraph.degree, SimpleGraph.degree, ← Finset.card_union_of_disjoint hdisj, hunion]
  rw [hcard_used] at hsum
  obtain ⟨a, ha⟩ := heven v
  obtain ⟨b, hb⟩ := hp_even
  exact ⟨a - b, by omega⟩

/-- **Euler's Circuit Theorem (Hierholzer's Splicing Proof):**
Every finite connected graph `H` in which every vertex has even degree admits a closed Eulerian
trail `p : H.Walk u₀ u₀` (`p.IsEulerian`). -/
theorem exists_eulerian_circuit {H : SimpleGraph V} [DecidableRel H.Adj]
    (hconn : H.Connected) (heven : ∀ v : V, Even (H.degree v)) (u₀ : V) :
    ∃ p : H.Walk u₀ u₀, p.IsEulerian := by
  classical
  -- Maximize `p.length` over closed trails `p : H.Walk u₀ u₀` (bounded by `|E(H)|`).
  let Cset : Finset ℕ := (Finset.range (H.edgeFinset.card + 1)).filter
    (fun k => ∃ p : H.Walk u₀ u₀, p.IsTrail ∧ p.length = k)
  have h0_mem : 0 ∈ Cset := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), Walk.nil, Walk.IsTrail.nil, rfl⟩
  let kMax := Cset.max' ⟨0, h0_mem⟩
  have hkMax_mem := Finset.mem_filter.mp (Finset.max'_mem Cset ⟨0, h0_mem⟩)
  obtain ⟨p, hp_trail, hp_len⟩ := hkMax_mem.2
  refine ⟨p, ?_⟩
  rw [Walk.isEulerian_iff]
  refine ⟨hp_trail, ?_⟩
  by_contra hnot_all
  push Not at hnot_all
  obtain ⟨e₀, he₀_mem, he₀_not⟩ := hnot_all
  let H' := H.deleteEdges p.edgeSet
  have heven' : ∀ v : V, Even (H'.degree v) := deleteEdges_closed_trail_even_degree heven hp_trail
  -- Find a vertex `v ∈ p.support` with `0 < H'.degree v`!
  have hex_v : ∃ v ∈ p.support, 0 < H'.degree v := by
    induction e₀ using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := he₀_mem
      have hab' : H'.Adj a b := deleteEdges_adj.mpr ⟨hab, he₀_not⟩
      -- Take a walk `w` in `H` from `u₀ ∈ p.support` to `a`; find the LAST vertex of `w` in `p.support`!
      obtain ⟨w⟩ := hconn u₀ a
      let idxP := (Finset.range w.support.length).filter
        (fun i => ∃ hi : i < w.support.length, w.support[i]'hi ∈ p.support)
      have h0P : 0 ∈ idxP := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (List.length_pos_of_ne_nil w.support_ne_nil),
         List.length_pos_of_ne_nil w.support_ne_nil,
         by rw [← List.head_eq_getElem_zero w.support_ne_nil, Walk.head_support]; exact Walk.start_mem_support p⟩
      let m := idxP.max' ⟨0, h0P⟩
      have hm_mem := Finset.mem_filter.mp (Finset.max'_mem idxP ⟨0, h0P⟩)
      obtain ⟨hm_lt, hm_in⟩ := hm_mem.2
      by_cases hmlast : m + 1 < w.support.length
      · -- The edge `s(w.support[m], w.support[m+1])` leaves `p.support`, so it cannot be in `p.edges`!
        let v := w.support[m]'hm_lt
        let y := w.support[m + 1]'hmlast
        have hvy : H.Adj v y := by
          have hm_len : m < w.length := by rw [Walk.length_support] at hmlast; omega
          have h1 : v = w.getVert m := (Walk.getVert_eq_support_getElem w (by omega)).symm
          have h2 : y = w.getVert (m + 1) := (Walk.getVert_eq_support_getElem w (by omega)).symm
          rw [h1, h2]; exact w.adj_getVert_succ hm_len
        have hy_notP : y ∉ p.support := by
          intro hmem
          have hin : m + 1 ∈ idxP := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hmlast, hmlast, hmem⟩
          have := Finset.le_max' idxP (m + 1) hin
          omega
        have hnot_pe : s(v, y) ∉ p.edges := fun hme => hy_notP (p.snd_mem_support_of_mem_edges hme)
        have hvy' : H'.Adj v y := deleteEdges_adj.mpr ⟨hvy, hnot_pe⟩
        exact ⟨v, hm_in, Finset.card_pos.mpr ⟨y, (mem_neighborFinset _ _ _).mpr hvy'⟩⟩
      · -- `m = w.support.length - 1`, so `a = w.support[m] ∈ p.support` and `H'.Adj a b`!
        have ha_eq : w.support[m]'hm_lt = a := by
          have hm_end : m = w.support.length - 1 := by omega
          calc w.support[m]'hm_lt
              = w.support[w.support.length - 1]'(by omega) := by congr 1
            _ = w.support.getLast w.support_ne_nil := (List.getLast_eq_getElem _).symm
            _ = a := Walk.getLast_support w
        rw [ha_eq] at hm_in
        exact ⟨a, hm_in, Finset.card_pos.mpr ⟨b, (mem_neighborFinset _ _ _).mpr hab'⟩⟩
  obtain ⟨v, hvP, hv_deg⟩ := hex_v
  obtain ⟨q, hq_trail, hq_not_nil⟩ := exists_nonnil_closed_trail_at heven' hv_deg
  let qH : H.Walk v v := q.mapLe (deleteEdges_le _)
  have hqH_edges : qH.edges = q.edges := by simp [qH, Walk.mapLe, Walk.edges_map]
  have hqH_trail : qH.IsTrail := ⟨by rw [hqH_edges]; exact hq_trail.edges_nodup⟩
  have hqH_disj : List.Disjoint qH.edges p.edges := by
    intro e heq hep
    rw [hqH_edges] at heq
    have heH' : e ∈ H'.edgeSet := q.edges_subset_edgeSet heq
    induction e using Sym2.ind with
    | _ x y => exact (deleteEdges_adj.mp heH').2 hep
  -- Splice `qH` into `p` at `v`: `p' := (p.takeUntil v hvP).append (qH.append (p.dropUntil v hvP))`!
  let p₁ := p.takeUntil v hvP
  let p₂ := p.dropUntil v hvP
  have hpsplit : p₁.append p₂ = p := Walk.take_spec p hvP
  let p' : H.Walk u₀ u₀ := p₁.append (qH.append p₂)
  have hp'_edges_nodup : p'.edges.Nodup := by
    have hp12_edges : p₁.edges ++ p₂.edges = p.edges := by
      rw [← Walk.edges_append, hpsplit]
    have hp12_nodup : (p₁.edges ++ p₂.edges).Nodup := hp12_edges ▸ hp_trail.edges_nodup
    rw [List.nodup_append] at hp12_nodup
    simp only [p', Walk.edges_append]
    rw [List.nodup_append]
    refine ⟨hp12_nodup.1, ?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hqH_trail.edges_nodup, hp12_nodup.2.1, ?_⟩
      intro e₁ he₁ e₂ he₂ heq
      subst heq
      exact hqH_disj he₁ (hp12_edges ▸ List.mem_append_right _ he₂)
    · intro e₁ he₁ e₂ he₂ heq
      subst heq
      rw [List.mem_append] at he₂
      rcases he₂ with heq | hep₂
      · exact hqH_disj heq (hp12_edges ▸ List.mem_append_left _ he₁)
      · exact hp12_nodup.2.2 e₁ he₁ e₁ hep₂ rfl
  have hp'_trail : p'.IsTrail := ⟨hp'_edges_nodup⟩
  have hq_pos : 0 < q.length := by
    cases q with
    | nil => exact absurd Walk.Nil.nil hq_not_nil
    | cons _ _ => simp
  have hp'_len : kMax < p'.length := by
    have h1 : p₁.length + p₂.length = p.length := by rw [← Walk.length_append, hpsplit]
    have h2 : p'.length = p₁.length + (qH.length + p₂.length) := by simp [p']
    have h3 : qH.length = q.length := by simp [qH, Walk.mapLe]
    omega
  have hp'_le_E : p'.length ≤ H.edgeFinset.card := by
    rw [← Walk.length_edges p', ← List.toFinset_card_of_nodup hp'_edges_nodup]
    refine Finset.card_le_card (fun e he => ?_)
    rw [List.mem_toFinset] at he
    exact mem_edgeFinset.mpr (p'.edges_subset_edgeSet he)
  have hmem' : p'.length ∈ Cset := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), p', hp'_trail, rfl⟩
  have hle_max := Finset.le_max' Cset p'.length hmem'
  omega

end EulerCircuit

/-! ## Section 2: Theorem 2B(1) & 2B(2) — Supereulerian Equivalence & Even-Regular Healing -/

section Theorem2B1

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem cliqueReplacement_hamiltonian_imp_supereulerian {d : ℕ}
    (hd : 3 ≤ d) (hreg : IsKRegular G d) (hn : 2 ≤ Fintype.card V)
    (hHam : IsHamiltonian (CliqueReplacement G)) : IsSupereulerian G := by
  classical
  have hcard_dart : Fintype.card G.Dart = d * Fintype.card V := card_dart_of_isKRegular hreg
  obtain ⟨C, hC, hClen⟩ := hHam
  rw [hcard_dart] at hClen
  have hCpos : 0 < C.length := by have := hC.1; omega
  -- Step 1: Rotate `C` so its wrap-around step crosses between distinct cliques (`d < d * n`).
  have hex_step : ∃ r : ℕ, ∃ hr : r < C.length,
      (C[r]'hr).fst ≠ (C[(r + 1) % C.length]'(Nat.mod_lt _ hCpos)).fst := by
    by_contra hno
    push Not at hno
    have hconst : ∀ j (hj : j < C.length), (C[j]'hj).fst = (C[0]'hCpos).fst := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hstep := hno k (by omega)
        simp only [Nat.mod_eq_of_lt hk] at hstep
        exact hstep.symm.trans (ih (by omega))
    let v₀ := (C[0]'hCpos).fst
    have hsub : C.toFinset ⊆ dartFiber (G := G) v₀ := by
      intro x hx; rw [List.mem_toFinset] at hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      exact mem_dartFiber.mpr (hconst j hj)
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hC.2.1, card_dartFiber, hreg v₀, hClen] at hcard
    nlinarith
  obtain ⟨r, hr_lt, hr_ne⟩ := hex_step
  set R := C.rotate (r + 1)
  have hR : IsSimpleCycle (CliqueReplacement G) R := hC.rotate (r + 1)
  have hRlen : R.length = C.length := List.length_rotate C (r + 1)
  have hRpos : 0 < R.length := by omega
  have hwrap : (R[R.length - 1]'(by omega)).fst ≠ (R[0]'hRpos).fst := by
    have h0 : R[0]'hRpos = C[(0 + (r + 1)) % C.length]'(Nat.mod_lt _ hCpos) :=
      List.getElem_rotate C (r + 1) 0 (by rw [List.length_rotate]; omega)
    have hlast : R[R.length - 1]'(by omega) = C[(R.length - 1 + (r + 1)) % C.length]'(Nat.mod_lt _ hCpos) :=
      List.getElem_rotate C (r + 1) (R.length - 1) (by rw [List.length_rotate]; omega)
    rw [h0, hlast]
    have hidx : (R.length - 1 + (r + 1)) % C.length = r := by
      have : R.length - 1 + (r + 1) = r + C.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
    simpa [hidx] using hr_ne
  -- Every dart of `G` belongs to `R` (since `R.length = Fintype.card G.Dart` and `R.Nodup`).
  have hR_all : ∀ x : G.Dart, x ∈ R := by
    have huniv : R.toFinset = Finset.univ :=
      Finset.eq_univ_of_card R.toFinset (by rw [List.toFinset_card_of_nodup hR.2.1, hRlen, hClen, hcard_dart])
    intro x; exact List.mem_toFinset.mp (huniv.symm ▸ Finset.mem_univ x)
  set runs := dartRuns R
  have hflat : runs.flatten = R := dartRuns_flatten R
  have hge2 : ∀ i (hi : i < runs.length), 2 ≤ (runs[i]'hi).length :=
    dartRuns_cycle_length_ge_two hR hwrap
  -- Define the spoke-edge subgraph `H ≤ G`: `H.Adj u v` iff some consecutive step of `R`
  -- (including wrap-around) traverses the spoke `(u, v) ↔ (v, u)`.
  let spokeDarts : Finset G.Dart :=
    Finset.univ.filter (fun x : G.Dart =>
      ∃ i : Fin R.length,
        (R[i.1] = x ∧ R[(i.1 + 1) % R.length]'(Nat.mod_lt _ hRpos) = x.symm) ∨
        (R[i.1] = x.symm ∧ R[(i.1 + 1) % R.length]'(Nat.mod_lt _ hRpos) = x))
  have hspoke_symm : ∀ x : G.Dart, x ∈ spokeDarts ↔ x.symm ∈ spokeDarts := by
    intro x
    simp only [spokeDarts, Finset.mem_filter, Finset.mem_univ, true_and, Dart.symm_symm]
    constructor <;> rintro ⟨i, h | h⟩
    · exact ⟨i, Or.inr h⟩
    · exact ⟨i, Or.inl h⟩
    · exact ⟨i, Or.inr h⟩
    · exact ⟨i, Or.inl h⟩
  let H : SimpleGraph V :=
    { Adj := fun u v => ∃ h : G.Adj u v, (⟨(u, v), h⟩ : G.Dart) ∈ spokeDarts
      symm := ⟨fun _ _ ⟨h, hs⟩ => ⟨h.symm, (hspoke_symm _).mp hs⟩⟩
      loopless := ⟨fun v ⟨h, _⟩ => G.loopless.irrefl v h⟩ }
  refine ⟨H, fun _ _ ⟨h, _⟩ => h, ?_, ?_⟩
  · -- `H.Connected`: consecutive elements of `W := dartRunVerts R` are `H`-adjacent, and `W` hits every `v : V`!
    have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    set W := dartRunVerts R
    have hWlen : W.length = runs.length := dartRunVerts_length R
    have hW_all : ∀ v : V, v ∈ W := by
      intro v
      have hpos : 0 < (G.neighborFinset v).card := by rw [← SimpleGraph.degree, hreg v]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      let x : G.Dart := ⟨(v, w), (mem_neighborFinset _ _ _).mp hw⟩
      have hxR : x ∈ runs.flatten := hflat.symm ▸ hR_all x
      rw [List.mem_flatten] at hxR
      obtain ⟨g, hg, hxg⟩ := hxR
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
      have hv_eq : W[i]'(by omega) = v := by
        rw [dartRunVerts_getElem R i hi]
        exact dartRuns_const_fst (List.getElem_mem hi) _ (List.head_mem _) x hxg
      rw [← hv_eq]
      exact List.getElem_mem _
    have hW_adj : ∀ (i : ℕ) (hi : i + 1 < W.length), H.Adj W[i] W[i + 1] := by
      intro i hi
      have hi' : i + 1 < runs.length := by omega
      set g₁ := runs[i]'(by omega)
      set g₂ := runs[i + 1]'hi'
      have hg₁ne : g₁ ≠ [] := dartRuns_ne_nil_of_mem (List.getElem_mem _)
      have hg₂ne : g₂ ≠ [] := dartRuns_ne_nil_of_mem (List.getElem_mem _)
      have hadj_b := dartRuns_boundary_adj_in_path hR.toSimplePath i hi'
      have hne_b := dartRuns_adj_fst_ne R i hi'
      have hsymm_b : g₂.head hg₂ne = (g₁.getLast hg₁ne).symm :=
        cliqueReplacement_eq_symm_of_fst_ne hadj_b hne_b
      have h1 : W[i]'(by omega) = (g₁.getLast hg₁ne).fst := by
        rw [dartRunVerts_getElem R i (by change i < runs.length; omega)]
        exact dartRuns_const_fst (List.getElem_mem _) _ (List.head_mem _) _ (List.getLast_mem _)
      have h2 : W[i + 1]'hi = (g₂.head hg₂ne).fst := dartRunVerts_getElem R (i + 1) hi'
      -- Locate `g₁.getLast` and `g₂.head` at consecutive positions `idx, idx + 1` in `R`!
      have hg₁pos : 0 < g₁.length := List.length_pos_of_ne_nil hg₁ne
      have hg₂pos : 0 < g₂.length := List.length_pos_of_ne_nil hg₂ne
      obtain ⟨h1_lt, h1_eq⟩ := flatten_getElem_of_runs (R := runs) i (by omega) (g₁.length - 1)
        (by change g₁.length - 1 < g₁.length; omega)
      obtain ⟨h2_lt, h2_eq⟩ := flatten_getElem_of_runs (R := runs) (i + 1) hi' 0 hg₂pos
      have hstep_off := dartRuns_offset_step (R := runs) i (by omega)
      change (runs.take (i + 1)).flatten.length = (runs.take i).flatten.length + g₁.length at hstep_off
      let idx := (runs.take i).flatten.length + (g₁.length - 1)
      have hidx1 : idx + 1 = (runs.take (i + 1)).flatten.length + 0 := by omega
      have hidx_lt : idx + 1 < R.length := by rw [← hflat, hidx1]; exact h2_lt
      have hRidx : R[idx]'(by omega) = g₁.getLast hg₁ne := by
        have ha : R[idx]'(by omega) = runs.flatten[idx]'h1_lt := by simp only [← hflat]
        rw [ha, h1_eq, List.getLast_eq_getElem]
      have hRidx1 : R[(idx + 1) % R.length]'(Nat.mod_lt _ hRpos) = (g₁.getLast hg₁ne).symm := by
        simp only [Nat.mod_eq_of_lt hidx_lt]
        have ha : R[idx + 1]'hidx_lt = runs.flatten[(runs.take (i + 1)).flatten.length + 0]'h2_lt := by
          simp only [← hflat, hidx1]
        rw [ha, h2_eq, ← List.head_eq_getElem_zero hg₂ne, hsymm_b]
      have hGadj : G.Adj W[i] W[i + 1] := by
        rw [h1, h2, hsymm_b]; exact (g₁.getLast hg₁ne).adj
      refine ⟨hGadj, ?_⟩
      have hdart_eq : (⟨(W[i], W[i + 1]), hGadj⟩ : G.Dart) = g₁.getLast hg₁ne := by
        apply Dart.ext; apply Prod.ext
        · exact h1
        · change W[i + 1] = (g₁.getLast hg₁ne).snd
          rw [h2, hsymm_b]; rfl
      rw [hdart_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨idx, by omega⟩, Or.inl ⟨hRidx, hRidx1⟩⟩
    -- Since `W` is a walk visiting every vertex of `V`, `H` is connected!
    have hWne : W ≠ [] := by
      obtain ⟨v₀⟩ := ‹Nonempty V›
      intro h; have := hW_all v₀; simp [h] at this
    let wwalk := listToWalk (G := H) W hWne hW_adj
    have hw_supp : wwalk.support = W := listToWalk_support W hWne hW_adj
    refine ⟨fun u v => ?_⟩
    have hu : u ∈ wwalk.support := hw_supp.symm ▸ hW_all u
    have hv : v ∈ wwalk.support := hw_supp.symm ▸ hW_all v
    exact ⟨(wwalk.takeUntil u hu).reverse.append (wwalk.takeUntil v hv)⟩
  · -- `AllEvenDegree H`: at each vertex `v`, the darts of `dartFiber v` in `spokeDarts` are
    -- EXACTLY the endpoints `{g.head, g.getLast}` of the runs `g ∈ runs` with base vertex `v`!
    rw [allEvenDegree_iff]
    intro v
    -- Identify `H.neighborFinset v` bijectively with `spokeDarts ∩ dartFiber v`.
    have hdeg_eq : H.degree v = (spokeDarts ∩ dartFiber (G := G) v).card := by
      refine Finset.card_bij (fun w hw => ⟨(v, w), ((mem_neighborFinset _ _ _).mp hw).1⟩) ?_ ?_ ?_
      · intro w hw
        have hvw := (mem_neighborFinset _ _ _).mp hw
        exact Finset.mem_inter.mpr ⟨hvw.2, mem_dartFiber.mpr rfl⟩
      · intro w₁ _ w₂ _ h
        exact congrArg (fun d : G.Dart => d.snd) h
      · intro x hx
        rw [Finset.mem_inter, mem_dartFiber] at hx
        refine ⟨x.snd, ?_, Dart.ext _ _ (Prod.ext hx.2.symm rfl)⟩
        rw [mem_neighborFinset]
        have hadj : G.Adj v x.snd := hx.2 ▸ x.adj
        refine ⟨hadj, ?_⟩
        have heq : (⟨(v, x.snd), hadj⟩ : G.Dart) = x := Dart.ext _ _ (Prod.ext hx.2.symm rfl)
        rw [heq]; exact hx.1
    rw [hdeg_eq]
    have hnodup_flat : runs.flatten.Nodup := hflat.symm ▸ hR.2.1
    have hdisj_runs : List.Pairwise List.Disjoint runs := (List.nodup_flatten.mp hnodup_flat).2
    have hnodup_each : ∀ g ∈ runs, g.Nodup := (List.nodup_flatten.mp hnodup_flat).1
    let vRuns : Finset (Fin runs.length) := Finset.univ.filter
      (fun i => ((runs[i.1]).head (dartRuns_ne_nil_of_mem (List.getElem_mem i.2))).fst = v)
    let endPair (i : Fin runs.length) : Finset G.Dart :=
      {(runs[i.1]).head (dartRuns_ne_nil_of_mem (List.getElem_mem i.2)),
       (runs[i.1]).getLast (dartRuns_ne_nil_of_mem (List.getElem_mem i.2))}
    have hcard2 : ∀ i : Fin runs.length, (endPair i).card = 2 := by
      intro i
      apply Finset.card_pair
      intro heq
      rw [List.head_eq_getElem_zero, List.getLast_eq_getElem] at heq
      have hidx := (List.Nodup.getElem_inj_iff (hnodup_each _ (List.getElem_mem i.2))).mp heq
      have := hge2 i.1 i.2
      omega
    have hdisj_ep : Set.PairwiseDisjoint (vRuns : Set (Fin runs.length)) endPair := by
      intro i _ j _ hij
      change Disjoint (endPair i) (endPair j)
      rw [Finset.disjoint_left]
      intro x hxi hxj
      have hx1 : x ∈ runs[i.1] := by
        simp only [endPair, Finset.mem_insert, Finset.mem_singleton] at hxi
        rcases hxi with rfl | rfl; exact List.head_mem _; exact List.getLast_mem _
      have hx2 : x ∈ runs[j.1] := by
        simp only [endPair, Finset.mem_insert, Finset.mem_singleton] at hxj
        rcases hxj with rfl | rfl; exact List.head_mem _; exact List.getLast_mem _
      have hlt_or : i.1 < j.1 ∨ j.1 < i.1 := by have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega
      rcases hlt_or with hlt | hlt
      · exact List.pairwise_iff_getElem.mp hdisj_runs i.1 j.1 i.2 j.2 hlt hx1 hx2
      · exact List.pairwise_iff_getElem.mp hdisj_runs j.1 i.1 j.2 i.2 hlt hx2 hx1
    have hset_eq : spokeDarts ∩ dartFiber (G := G) v = vRuns.biUnion endPair := by
      have hR_spoke_iff : ∀ k : Fin R.length,
          R[k.1] ∈ spokeDarts ↔
            (R[(k.1 + 1) % R.length]'(Nat.mod_lt _ hRpos)).fst ≠ R[k.1].fst ∨
            (R[(k.1 + R.length - 1) % R.length]'(Nat.mod_lt _ hRpos)).fst ≠ R[k.1].fst := by
        intro k
        constructor
        · intro hk
          simp only [spokeDarts, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          obtain ⟨i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hk
          · have hik : i.1 = k.1 := (List.Nodup.getElem_inj_iff hR.2.1).mp h1
            left; simp only [← hik]; rw [h2, ← h1]; exact R[i.1].snd_ne_fst
          · have hnext_k : (i.1 + 1) % R.length = k.1 := (List.Nodup.getElem_inj_iff hR.2.1).mp h2
            have hprev : (k.1 + R.length - 1) % R.length = i.1 := by
              rw [← hnext_k]
              by_cases hlast : i.1 + 1 < R.length
              · rw [Nat.mod_eq_of_lt hlast]
                have : i.1 + 1 + R.length - 1 = i.1 + R.length := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
              · have heq : i.1 + 1 = R.length := by omega
                rw [heq, Nat.mod_self]
                have : 0 + R.length - 1 = i.1 := by omega
                rw [this, Nat.mod_eq_of_lt i.2]
            right; simp only [hprev]; rw [h1]; exact R[k.1].snd_ne_fst
        · rintro (hne | hne)
          · have hadj := hR.2.2 k
            have hsymm := cliqueReplacement_eq_symm_of_fst_ne hadj hne.symm
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, Or.inl ⟨rfl, hsymm⟩⟩
          · let prev : Fin R.length := ⟨(k.1 + R.length - 1) % R.length, Nat.mod_lt _ hRpos⟩
            have hmod : (prev.1 + 1) % R.length = k.1 := by
              change ((k.1 + R.length - 1) % R.length + 1) % R.length = k.1
              by_cases h0 : k.1 = 0
              · rw [h0]; simp only [Nat.zero_add]
                rw [Nat.mod_eq_of_lt (by omega : R.length - 1 < R.length)]
                have : R.length - 1 + 1 = R.length := by omega
                rw [this, Nat.mod_self]
              · have : k.1 + R.length - 1 = (k.1 - 1) + R.length := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : k.1 - 1 < R.length)]
                have h2 : k.1 - 1 + 1 = k.1 := by omega
                rw [h2, Nat.mod_eq_of_lt k.2]
            have hadj := hR.2.2 prev
            simp only [hmod] at hadj
            have hsymm := cliqueReplacement_eq_symm_of_fst_ne hadj.symm hne.symm
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, prev, Or.inr ⟨hsymm, by simp [hmod]⟩⟩
      let off (i : ℕ) : ℕ := (runs.take i).flatten.length
      have hloc : ∀ (i : Fin runs.length) (j : ℕ) (hj : j < (runs[i.1]).length),
          ∃ hlt : off i.1 + j < R.length, R[off i.1 + j]'hlt = (runs[i.1])[j]'hj := by
        intro i j hj
        obtain ⟨hlt, heq⟩ := flatten_getElem_of_runs (R := runs) i.1 i.2 j hj
        refine ⟨by rw [← hflat]; exact hlt, ?_⟩
        have ha : R[off i.1 + j]'(by rw [← hflat]; exact hlt) = runs.flatten[off i.1 + j]'hlt := by
          simp only [← hflat]
        rw [ha, heq]
      ext x
      simp only [Finset.mem_inter, mem_dartFiber, Finset.mem_biUnion, vRuns, Finset.mem_filter,
        Finset.mem_univ, true_and, endPair, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxS, hxfst⟩
        have hxflat : x ∈ runs.flatten := hflat.symm ▸ hR_all x
        rw [List.mem_flatten] at hxflat
        obtain ⟨g, hg, hxg⟩ := hxflat
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hxg
        have hbase : ((runs[i]'hi).head (dartRuns_ne_nil_of_mem (List.getElem_mem hi))).fst = v :=
          (dartRuns_const_fst (List.getElem_mem hi) _ (List.head_mem _) _ (List.getElem_mem hj)).trans hxfst
        refine ⟨⟨i, hi⟩, hbase, ?_⟩
        by_contra hmid
        push Not at hmid
        have hj0 : 0 < j := by
          by_contra h0; have : j = 0 := by omega
          apply hmid.1; rw [List.head_eq_getElem_zero]; congr 1
        have hj1 : j + 1 < (runs[i]'hi).length := by
          by_contra hge; have : j = (runs[i]'hi).length - 1 := by omega
          apply hmid.2; rw [List.getLast_eq_getElem]; congr 1
        obtain ⟨hk_lt, hk_eq⟩ := hloc ⟨i, hi⟩ j hj
        obtain ⟨hk1_lt, hk1_eq⟩ := hloc ⟨i, hi⟩ (j + 1) hj1
        obtain ⟨hkm_lt, hkm_eq⟩ := hloc ⟨i, hi⟩ (j - 1) (by change j - 1 < (runs[i]'hi).length; omega)
        have hsp := (hR_spoke_iff ⟨off i + j, hk_lt⟩).mp (hk_eq.symm ▸ hxS)
        rcases hsp with hnext | hprev
        · apply hnext
          have hmod : (off i + j + 1) % R.length = off i + (j + 1) := by
            rw [Nat.mod_eq_of_lt (by omega)]; omega
          simp only [hmod, hk1_eq, hk_eq]
          exact dartRuns_const_fst (List.getElem_mem hi) _ (List.getElem_mem hj1) _ (List.getElem_mem hj)
        · apply hprev
          have hmod : (off i + j + R.length - 1) % R.length = off i + (j - 1) := by
            have : off i + j + R.length - 1 = (off i + (j - 1)) + R.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simp only [hmod, hkm_eq, hk_eq]
          exact dartRuns_const_fst (List.getElem_mem hi) _ (List.getElem_mem (by omega)) _ (List.getElem_mem hj)
      · rintro ⟨i, hi_base, rfl | rfl⟩
        · have hpos_i : 0 < (runs[i.1]).length := List.length_pos_of_ne_nil (dartRuns_ne_nil_of_mem (List.getElem_mem i.2))
          obtain ⟨hk_lt, hk_eq⟩ := hloc i 0 hpos_i
          refine ⟨?_, hi_base⟩
          rw [List.head_eq_getElem_zero, ← hk_eq]
          apply (hR_spoke_iff ⟨off i.1 + 0, hk_lt⟩).mpr
          right
          by_cases hi0 : i.1 = 0
          · have hoff0 : off i.1 = 0 := by simp [off, hi0]
            have hmod : (0 + R.length - 1) % R.length = R.length - 1 := by
              simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
            simp only [hoff0, Nat.add_zero, hmod]
            exact hwrap
          · have hi_prev : i.1 - 1 + 1 < runs.length := by omega
            have hgprev_ne := dartRuns_ne_nil_of_mem (List.getElem_mem (by omega : i.1 - 1 < runs.length))
            have hgprev_pos := List.length_pos_of_ne_nil hgprev_ne
            obtain ⟨hp_lt, hp_eq⟩ := hloc ⟨i.1 - 1, by omega⟩ ((runs[i.1 - 1]'(by omega)).length - 1)
              (by change (runs[i.1 - 1]'(by omega)).length - 1 < (runs[i.1 - 1]'(by omega)).length; omega)
            have hoff_step : off (i.1 - 1) + (runs[i.1 - 1]'(by omega)).length = off i.1 := by
              have h := dartRuns_offset_step (R := runs) (i.1 - 1) (by omega)
              have hsub : i.1 - 1 + 1 = i.1 := by omega
              rw [hsub] at h
              exact h.symm
            have hmod : (off i.1 + 0 + R.length - 1) % R.length =
                off (i.1 - 1) + ((runs[i.1 - 1]'(by omega)).length - 1) := by
              have : off i.1 + 0 + R.length - 1 = (off (i.1 - 1) + ((runs[i.1 - 1]'(by omega)).length - 1)) + R.length := by
                omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hp_lt]
            simp only [hmod, hp_eq, hk_eq]
            have hne := dartRuns_adj_fst_ne R (i.1 - 1) hi_prev
            have hsub : i.1 - 1 + 1 = i.1 := by omega
            simp only [hsub, List.getLast_eq_getElem, List.head_eq_getElem_zero] at hne
            exact hne
        · have hne_i := dartRuns_ne_nil_of_mem (List.getElem_mem i.2)
          have hpos_i := List.length_pos_of_ne_nil hne_i
          obtain ⟨hk_lt, hk_eq⟩ := hloc i ((runs[i.1]).length - 1) (by omega)
          refine ⟨?_, (dartRuns_const_fst (List.getElem_mem i.2) _ (List.getLast_mem _) _ (List.head_mem _)).trans hi_base⟩
          rw [List.getLast_eq_getElem, ← hk_eq]
          apply (hR_spoke_iff ⟨off i.1 + ((runs[i.1]).length - 1), hk_lt⟩).mpr
          left
          by_cases hilast : i.1 + 1 < runs.length
          · have hpos_nxt := List.length_pos_of_ne_nil (dartRuns_ne_nil_of_mem (List.getElem_mem hilast))
            obtain ⟨hn_lt, hn_eq⟩ := hloc ⟨i.1 + 1, hilast⟩ 0 hpos_nxt
            have hoff_step : off i.1 + (runs[i.1]).length = off (i.1 + 1) :=
              (dartRuns_offset_step (R := runs) i.1 i.2).symm
            have hmod : (off i.1 + ((runs[i.1]).length - 1) + 1) % R.length = off (i.1 + 1) + 0 := by
              have : off i.1 + ((runs[i.1]).length - 1) + 1 = off (i.1 + 1) + 0 := by omega
              rw [this, Nat.mod_eq_of_lt hn_lt]
            simp only [hmod, hn_eq, hk_eq]
            have hne := dartRuns_adj_fst_ne R i.1 hilast
            simp only [List.getLast_eq_getElem, List.head_eq_getElem_zero] at hne
            exact hne.symm
          · have hi_eq : i.1 = runs.length - 1 := by omega
            have htotal : off i.1 + (runs[i.1]).length = R.length := by
              have h := dartRuns_offset_step (R := runs) i.1 i.2
              have htake : runs.take (i.1 + 1) = runs := List.take_of_length_le (by omega)
              rw [htake, hflat] at h
              exact h.symm
            have hlast_idx : off i.1 + ((runs[i.1]).length - 1) = R.length - 1 := by omega
            have hmod : (R.length - 1 + 1) % R.length = 0 := by
              have : R.length - 1 + 1 = R.length := by omega
              rw [this, Nat.mod_self]
            simp only [hlast_idx, hmod]
            exact hwrap.symm
    rw [hset_eq, Finset.card_biUnion (fun i hi j hj hij => hdisj_ep hi hj hij)]
    rw [Finset.sum_congr rfl (fun i _ => hcard2 i)]
    exact ⟨vRuns.card, by simp; omega⟩

private theorem cliqueReplacement_supereulerian_imp_hamiltonian {d : ℕ}
    (hd : 3 ≤ d) (hreg : IsKRegular G d) (hn : 2 ≤ Fintype.card V)
    (hSup : IsSupereulerian G) : IsHamiltonian (CliqueReplacement G) := by
  classical
  have hcard_dart : Fintype.card G.Dart = d * Fintype.card V := card_dart_of_isKRegular hreg
  obtain ⟨H, hHG, hHconn, hHeven⟩ := hSup
  have hHeven' : ∀ v : V, Even (H.degree v) := (allEvenDegree_iff H).mp hHeven
  obtain ⟨u₀⟩ := hHconn.nonempty
  obtain ⟨p, hp_eul⟩ := exists_eulerian_circuit hHconn hHeven' u₀
  have hp_trail : p.IsTrail := hp_eul.isTrail
  set M := p.length
  have hHdeg_ge2 : ∀ v : V, 2 ≤ H.degree v := by
    intro v
    obtain ⟨w, hvw⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v
    obtain ⟨q⟩ := hHconn v w
    have hpos : 0 < H.degree v := by
      cases q with
      | nil => exact absurd rfl hvw
      | @cons _ y _ hvy _ => exact Finset.card_pos.mpr ⟨y, (mem_neighborFinset _ _ _).mpr hvy⟩
    obtain ⟨m, hm⟩ := hHeven' v
    omega
  have hM_ge2 : 2 ≤ M := by
    have hM_eq : M = H.edgeFinset.card := by
      change p.length = H.edgeFinset.card
      rw [← Walk.length_edges p, ← List.toFinset_card_of_nodup hp_trail.edges_nodup]
      congr 1; ext e
      simp [hp_eul.mem_edges_iff, mem_edgeFinset]
    have hhs := SimpleGraph.sum_degrees_eq_twice_card_edges (G := H)
    have hsum_ge : 2 * Fintype.card V ≤ ∑ v : V, H.degree v := by
      calc 2 * Fintype.card V = ∑ _v : V, 2 := by simp [mul_comm]
        _ ≤ ∑ v : V, H.degree v := Finset.sum_le_sum (fun v _ => hHdeg_ge2 v)
    omega
  let vOf (t : Fin M) : V := p.getVert t.1
  have hvOf_wrap : p.getVert M = p.getVert 0 := by simp [M]
  have hstep_adj : ∀ t : Fin M, H.Adj (vOf t) (vOf ⟨(t.1 + 1) % M, Nat.mod_lt _ (by omega)⟩) := by
    intro t
    have hstep := p.adj_getVert_succ t.2
    by_cases hlast : t.1 + 1 < M
    · simpa [vOf, Nat.mod_eq_of_lt hlast] using hstep
    · have heq : t.1 + 1 = M := by omega
      simpa [vOf, heq, Nat.mod_self, hvOf_wrap] using hstep
  have hget_edge : ∀ t : Fin M, p.edges[t.1]'(by rw [Walk.length_edges]; exact t.2) =
      s(vOf t, vOf ⟨(t.1 + 1) % M, Nat.mod_lt _ (by omega)⟩) := by
    intro t
    have h1 := Walk.getElem_edges (p := p) (by rw [Walk.length_edges]; exact t.2)
    by_cases hlast : t.1 + 1 < M
    · simpa [vOf, Nat.mod_eq_of_lt hlast] using h1
    · have heq : t.1 + 1 = M := by omega
      simpa [vOf, heq, Nat.mod_self, hvOf_wrap] using h1
  let prevT (t : Fin M) : Fin M := ⟨(t.1 + M - 1) % M, Nat.mod_lt _ (by omega)⟩
  let nextT (t : Fin M) : Fin M := ⟨(t.1 + 1) % M, Nat.mod_lt _ (by omega)⟩
  have hnext_prev : ∀ t : Fin M, nextT (prevT t) = t := by
    intro t; apply Fin.ext
    change ((t.1 + M - 1) % M + 1) % M = t.1
    by_cases h0 : t.1 = 0
    · rw [h0]; simp only [Nat.zero_add]
      rw [Nat.mod_eq_of_lt (by omega : M - 1 < M)]
      have : M - 1 + 1 = M := by omega
      rw [this, Nat.mod_self]
    · have : t.1 + M - 1 = (t.1 - 1) + M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : t.1 - 1 < M)]
      have h2 : t.1 - 1 + 1 = t.1 := by omega
      rw [h2, Nat.mod_eq_of_lt t.2]
  have hprev_next : ∀ t : Fin M, prevT (nextT t) = t := by
    intro t; apply Fin.ext
    change ((t.1 + 1) % M + M - 1) % M = t.1
    by_cases hlast : t.1 + 1 < M
    · rw [Nat.mod_eq_of_lt hlast]
      have : t.1 + 1 + M - 1 = t.1 + M := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt t.2]
    · have heq : t.1 + 1 = M := by omega
      rw [heq, Nat.mod_self]
      have : 0 + M - 1 = t.1 := by omega
      rw [this, Nat.mod_eq_of_lt t.2]
  let dOut (t : Fin M) : G.Dart := ⟨(vOf t, vOf (nextT t)), hHG (hstep_adj t)⟩
  let dIn (t : Fin M) : G.Dart := (dOut (prevT t)).symm
  have hdIn_fst : ∀ t : Fin M, (dIn t).fst = vOf t := by
    intro t; change vOf (nextT (prevT t)) = vOf t; rw [hnext_prev]
  have hdOut_fst : ∀ t : Fin M, (dOut t).fst = vOf t := fun _ => rfl
  have hdOut_edge : ∀ t : Fin M, (dOut t).edge = p.edges[t.1]'(by rw [Walk.length_edges]; exact t.2) :=
    fun t => (hget_edge t).symm
  have hdIn_edge : ∀ t : Fin M, (dIn t).edge = p.edges[(prevT t).1]'(by rw [Walk.length_edges]; exact (prevT t).2) :=
    fun t => by rw [Dart.edge_symm]; exact hdOut_edge (prevT t)
  have hdOut_inj : Function.Injective dOut := by
    intro t₁ t₂ heq
    have hedge : p.edges[t₁.1]'(by rw [Walk.length_edges]; exact t₁.2) =
        p.edges[t₂.1]'(by rw [Walk.length_edges]; exact t₂.2) := by
      rw [← hdOut_edge t₁, ← hdOut_edge t₂, heq]
    exact Fin.ext ((List.Nodup.getElem_inj_iff hp_trail.edges_nodup).mp hedge)
  have hdIn_inj : Function.Injective dIn := by
    intro t₁ t₂ heq
    have h1 : dOut (prevT t₁) = dOut (prevT t₂) := Dart.symm_involutive.injective heq
    have h2 := hdOut_inj h1
    rw [← hnext_prev t₁, ← hnext_prev t₂, h2]
  have hdIn_ne_dOut : ∀ t₁ t₂ : Fin M, dIn t₁ ≠ dOut t₂ := by
    intro t₁ t₂ heq
    have hedge : p.edges[(prevT t₁).1]'(by rw [Walk.length_edges]; exact (prevT t₁).2) =
        p.edges[t₂.1]'(by rw [Walk.length_edges]; exact t₂.2) := by
      rw [← hdIn_edge t₁, ← hdOut_edge t₂, heq]
    have ht_eq : prevT t₁ = t₂ := Fin.ext ((List.Nodup.getElem_inj_iff hp_trail.edges_nodup).mp hedge)
    change (dOut (prevT t₁)).symm = dOut t₂ at heq
    rw [ht_eq] at heq
    exact (dOut t₂).symm_ne heq
  have hex_visit : ∀ v : V, ∃ t : Fin M, vOf t = v := by
    intro v
    have hnot_iso : ¬ H.IsIsolated v := by
      intro hiso
      have hdeg0 : H.degree v = 0 := by
        rw [SimpleGraph.degree, Finset.card_eq_zero]
        ext w; simp only [mem_neighborFinset, Finset.notMem_empty, iff_false]
        exact hiso w
      have := hHdeg_ge2 v; omega
    have hv_supp : v ∈ p.support := hp_eul.mem_support_of_not_isIsolated hnot_iso
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hv_supp
    rw [Walk.length_support] at hj
    have hjv : p.getVert j = v := by rwa [Walk.getVert_eq_support_getElem p (by omega)]
    by_cases hjlt : j < M
    · exact ⟨⟨j, hjlt⟩, hjv⟩
    · have hjM : j = M := by omega
      exact ⟨⟨0, by omega⟩, by simpa [vOf, hjM, hvOf_wrap] using hjv⟩
  let visitSet (v : V) : Finset (Fin M) := Finset.univ.filter (fun t => vOf t = v)
  have hvisit_ne : ∀ v : V, (visitSet v).Nonempty := fun v => by
    obtain ⟨t, ht⟩ := hex_visit v
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  let lastVisit (v : V) : Fin M := (visitSet v).max' (hvisit_ne v)
  have hlastVisit_v : ∀ v : V, vOf (lastVisit v) = v :=
    fun v => (Finset.mem_filter.mp (Finset.max'_mem (visitSet v) (hvisit_ne v))).2
  let usedDarts : Finset G.Dart := Finset.univ.image dIn ∪ Finset.univ.image dOut
  let unusedList (v : V) : List G.Dart := ((dartFiber (G := G) v) \ usedDarts).toList
  let blk (t : Fin M) : List G.Dart :=
    if t = lastVisit (vOf t) then dIn t :: (unusedList (vOf t) ++ [dOut t])
    else [dIn t, dOut t]
  have hblk_ne : ∀ t : Fin M, blk t ≠ [] := by
    intro t; unfold blk; split_ifs <;> simp
  have hblk_head : ∀ t : Fin M, (blk t).head (hblk_ne t) = dIn t := by
    intro t; simp only [blk]; split_ifs <;> rfl
  have hblk_last : ∀ t : Fin M, (blk t).getLast (hblk_ne t) = dOut t := by
    intro t; simp only [blk]; split_ifs
    · simp
    · rfl
  have hblk_fst : ∀ (t : Fin M) x, x ∈ blk t → x.fst = vOf t := by
    intro t x hx
    simp only [blk] at hx
    split_ifs at hx with ht
    · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | hx_u | rfl
      · exact hdIn_fst t
      · exact mem_dartFiber.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx_u)).1
      · exact hdOut_fst t
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hdIn_fst t
      · exact hdOut_fst t
  have hblk_nodup : ∀ t : Fin M, (blk t).Nodup := by
    intro t
    simp only [blk]
    split_ifs with ht
    · rw [List.nodup_cons]
      refine ⟨?_, ?_⟩
      · simp only [List.mem_append, List.mem_singleton, not_or]
        refine ⟨fun h => (Finset.mem_sdiff.mp (Finset.mem_toList.mp h)).2
          (Finset.mem_union_left _ (Finset.mem_image_of_mem dIn (Finset.mem_univ t))),
          hdIn_ne_dOut t t⟩
      · rw [List.nodup_append]
        refine ⟨Finset.nodup_toList _, List.nodup_singleton _, ?_⟩
        intro a ha b hb hab
        simp only [List.mem_singleton] at hb; subst hb; subst hab
        exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp ha)).2
          (Finset.mem_union_right _ (Finset.mem_image_of_mem dOut (Finset.mem_univ t)))
    · simp [hdIn_ne_dOut t t]
  have hblk_disj : ∀ t₁ t₂ : Fin M, t₁ ≠ t₂ → List.Disjoint (blk t₁) (blk t₂) := by
    intro t₁ t₂ hne x hx1 hx2
    have hmem_case : ∀ t x, x ∈ blk t →
        x = dIn t ∨ x = dOut t ∨ (t = lastVisit (vOf t) ∧ x ∈ (dartFiber (G := G) (vOf t) \ usedDarts)) := by
      intro t x hx
      simp only [blk] at hx
      split_ifs at hx with ht
      · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | hx_u | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨ht, Finset.mem_toList.mp hx_u⟩)
        · exact Or.inr (Or.inl rfl)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
    rcases hmem_case t₁ x hx1 with rfl | rfl | ⟨ht₁, hx_s1⟩ <;>
      rcases hmem_case t₂ _ hx2 with h | h | ⟨ht₂, hx_s2⟩
    · exact hne (hdIn_inj h)
    · exact hdIn_ne_dOut t₁ t₂ h
    · exact (Finset.mem_sdiff.mp hx_s2).2 (Finset.mem_union_left _ (Finset.mem_image_of_mem dIn (Finset.mem_univ t₁)))
    · exact hdIn_ne_dOut t₂ t₁ h.symm
    · exact hne (hdOut_inj h)
    · exact (Finset.mem_sdiff.mp hx_s2).2 (Finset.mem_union_right _ (Finset.mem_image_of_mem dOut (Finset.mem_univ t₁)))
    · rw [h] at hx_s1
      exact (Finset.mem_sdiff.mp hx_s1).2 (Finset.mem_union_left _ (Finset.mem_image_of_mem dIn (Finset.mem_univ t₂)))
    · rw [h] at hx_s1
      exact (Finset.mem_sdiff.mp hx_s1).2 (Finset.mem_union_right _ (Finset.mem_image_of_mem dOut (Finset.mem_univ t₂)))
    · have hv_eq : vOf t₁ = vOf t₂ :=
        (mem_dartFiber.mp (Finset.mem_sdiff.mp hx_s1).1).symm.trans (mem_dartFiber.mp (Finset.mem_sdiff.mp hx_s2).1)
      exact hne (ht₁.trans (hv_eq ▸ ht₂.symm))
  let blks : List (List G.Dart) := (List.finRange M).map blk
  let C : List G.Dart := blks.flatten
  have hC_nodup : C.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro l hl
      rw [List.mem_map] at hl
      obtain ⟨t, _, rfl⟩ := hl
      exact hblk_nodup t
    · rw [List.pairwise_map]
      exact (List.nodup_finRange M).imp_of_mem (fun {a b} _ _ hne => hblk_disj a b hne)
  have hC_all : ∀ x : G.Dart, x ∈ C := by
    intro x
    rw [List.mem_flatten]
    by_cases hused : x ∈ usedDarts
    · rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hused
      rcases hused with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩
      · refine ⟨blk t, List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩, ?_⟩
        rw [← hblk_head t]; exact List.head_mem _
      · refine ⟨blk t, List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩, ?_⟩
        rw [← hblk_last t]; exact List.getLast_mem _
    · let t := lastVisit x.fst
      refine ⟨blk t, List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩, ?_⟩
      have hvt : vOf t = x.fst := hlastVisit_v x.fst
      have ht_eq : t = lastVisit (vOf t) := by rw [hvt]
      dsimp only [blk]
      split_ifs
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
      right; left
      rw [hvt, Finset.mem_toList]
      exact Finset.mem_sdiff.mpr ⟨mem_dartFiber.mpr rfl, hused⟩
  have hC_len : C.length = Fintype.card G.Dart := by
    rw [← List.toFinset_card_of_nodup hC_nodup]
    have huniv : C.toFinset = Finset.univ := by ext x; simp [hC_all x]
    rw [huniv, Finset.card_univ]
  have hC_pos : 0 < C.length := by rw [hC_len, hcard_dart]; nlinarith
  have hC_adj : ∀ k : Fin C.length,
      (CliqueReplacement G).Adj C[k.1] (C[(k.1 + 1) % C.length]'(Nat.mod_lt _ hC_pos)) := by
    have hblocks_eq : blks.flatten = C := rfl
    have hblks_len : blks.length = M := by simp [blks]
    have hblks_get : ∀ (t : ℕ) (ht : t < blks.length), blks[t]'ht = blk ⟨t, by omega⟩ := by
      intro t ht; simp [blks]
    let off (t : ℕ) : ℕ := (blks.take t).flatten.length
    have hoff_zero : off 0 = 0 := rfl
    have hoff_M : off M = C.length := by
      dsimp only [off]
      rw [List.take_of_length_le hblks_len.le]
    have hoff_succ : ∀ t (ht : t < M), off (t + 1) = off t + (blk ⟨t, ht⟩).length := by
      intro t ht
      have h := dartRuns_offset_step (R := blks) t (by omega)
      rw [hblks_get t (by omega)] at h
      exact h
    have hloc : ∀ (t : Fin M) (j : ℕ) (hj : j < (blk t).length),
        ∃ hlt : off t.1 + j < C.length, C[off t.1 + j]'hlt = (blk t)[j]'hj := by
      intro t j hj
      have hget : blks[t.1]'(by omega) = blk t := hblks_get t.1 (by omega)
      obtain ⟨hlt, heq⟩ := flatten_getElem_of_runs (R := blks) t.1 (by omega) j (by rw [hget]; exact hj)
      refine ⟨hlt, ?_⟩
      change blks.flatten[off t.1 + j]'hlt = (blk t)[j]'hj
      rw [heq]; simp only [hget]
    intro k
    let Tset : Finset ℕ := (Finset.range M).filter (fun t => off t ≤ k.1)
    have h0T : 0 ∈ Tset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp [hoff_zero]⟩
    let ti := Tset.max' ⟨0, h0T⟩
    have hti_mem := Finset.mem_filter.mp (Finset.max'_mem Tset ⟨0, h0T⟩)
    have hti_lt : ti < M := Finset.mem_range.mp hti_mem.1
    have hti_le : off ti ≤ k.1 := hti_mem.2
    have hti_next : k.1 < off (ti + 1) := by
      by_contra hge
      by_cases hlast : ti + 1 < M
      · have hin : ti + 1 ∈ Tset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlast, by omega⟩
        have := Finset.le_max' Tset (ti + 1) hin; change ti + 1 ≤ ti at this; omega
      · have : ti + 1 = M := by omega
        rw [this, hoff_M] at hge; omega
    set t : Fin M := ⟨ti, hti_lt⟩
    let j := k.1 - off ti
    have hstep_t : off (ti + 1) = off ti + (blk t).length := hoff_succ ti hti_lt
    have hj_lt : j < (blk t).length := by omega
    have hk_eq_off : k.1 = off ti + j := by omega
    obtain ⟨_, hk_get⟩ := hloc t j hj_lt
    by_cases hj1 : j + 1 < (blk t).length
    · obtain ⟨hk1_lt, hk1_get⟩ := hloc t (j + 1) hj1
      change off ti + (j + 1) < C.length at hk1_lt
      have hmod : (k.1 + 1) % C.length = off ti + (j + 1) := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hc1 : C[k.1]'k.2 = (blk t)[j]'hj_lt := by simp only [hk_eq_off]; exact hk_get
      have hc2 : C[(k.1 + 1) % C.length]'(Nat.mod_lt _ hC_pos) = (blk t)[j + 1]'hj1 := by
        simp only [hmod]; exact hk1_get
      rw [hc1, hc2]
      refine ⟨fun heq => by
        have := (List.Nodup.getElem_inj_iff (hblk_nodup t)).mp heq; omega, Or.inl ?_⟩
      exact (hblk_fst t _ (List.getElem_mem hj_lt)).trans (hblk_fst t _ (List.getElem_mem hj1)).symm
    · have hj_last : j = (blk t).length - 1 := by omega
      have hc1 : C[k.1]'k.2 = dOut t := by
        have h1 : C[k.1]'k.2 = (blk t)[j]'hj_lt := by simp only [hk_eq_off]; exact hk_get
        rw [h1, ← hblk_last t, List.getLast_eq_getElem]; congr 1
      have hpos_nxt : 0 < (blk (nextT t)).length := List.length_pos_of_ne_nil (hblk_ne _)
      obtain ⟨hn_lt, hn_get⟩ := hloc (nextT t) 0 hpos_nxt
      have hmod : (k.1 + 1) % C.length = off (nextT t).1 + 0 := by
        by_cases hlast : ti + 1 < M
        · have hnxt : (nextT t).1 = ti + 1 := Nat.mod_eq_of_lt hlast
          have hEq : k.1 + 1 = off (nextT t).1 + 0 := by rw [hnxt, hstep_t]; omega
          rw [hEq, Nat.mod_eq_of_lt hn_lt]
        · have htiM : ti + 1 = M := by omega
          have hnxt : (nextT t).1 = 0 := by change (ti + 1) % M = 0; rw [htiM, Nat.mod_self]
          have hM_eq : off (ti + 1) = C.length := htiM ▸ hoff_M
          have hEq : k.1 + 1 = C.length := by omega
          rw [hEq, Nat.mod_self, hnxt, hoff_zero]
      have hc2 : C[(k.1 + 1) % C.length]'(Nat.mod_lt _ hC_pos) = dIn (nextT t) := by
        have h1 : C[(k.1 + 1) % C.length]'(Nat.mod_lt _ hC_pos) = (blk (nextT t))[0]'hpos_nxt := by
          simp only [hmod]; exact hn_get
        rw [h1, ← hblk_head (nextT t), List.head_eq_getElem_zero]
      rw [hc1, hc2]
      have hsymm : dOut t = (dIn (nextT t)).symm := by
        simp only [dIn, hprev_next, Dart.symm_symm]
      refine ⟨?_, Or.inr hsymm⟩
      rw [hsymm]
      exact (dIn (nextT t)).symm_ne
  refine ⟨C, ⟨?_, hC_nodup, hC_adj⟩, hC_len⟩
  rw [hC_len, hcard_dart]; nlinarith

end Theorem2B1

/-- **Theorem 2B(1) (`cliqueReplacement_hamiltonian_iff_supereulerian`; Alspach–Dobson 2015 /
Harary–Nash-Williams 1965):**
For every finite `d`-regular simple graph `G` (`d ≥ 3`, `|V| ≥ 2`), `CliqueReplacement G` is
Hamiltonian **if and only if** `G` is supereulerian (contains a connected spanning even-degree
subgraph `H ≤ G`). -/
theorem cliqueReplacement_hamiltonian_iff_supereulerian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : 3 ≤ d) (hreg : IsKRegular G d) (hn : 2 ≤ Fintype.card V) :
    IsHamiltonian (CliqueReplacement G) ↔ IsSupereulerian G :=
  ⟨cliqueReplacement_hamiltonian_imp_supereulerian hd hreg hn,
   cliqueReplacement_supereulerian_imp_hamiltonian hd hreg hn⟩

/-- **Theorem 2B(2) (Universal Even-Degree Clique-Replacement Healing):**
For every finite connected `2m`-regular simple graph `G` with `m ≥ 2`, `CliqueReplacement G` is
unconditionally Hamiltonian! -/
theorem cliqueReplacement_even_regular_hamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (hm : 2 ≤ m)
    (hconn : G.Connected) (hreg : IsKRegular G (2 * m)) :
    IsHamiltonian (CliqueReplacement G) := by
  have hn : 2 ≤ Fintype.card V := by
    obtain ⟨v₀⟩ := hconn.nonempty
    have hcard : (G.neighborFinset v₀).card = 2 * m := hreg v₀
    have hle := Finset.card_le_univ (G.neighborFinset v₀)
    omega
  rw [cliqueReplacement_hamiltonian_iff_supereulerian (by omega) hreg hn]
  refine ⟨G, le_rfl, hconn, ?_⟩
  rw [allEvenDegree_iff]
  intro v
  exact ⟨m, by rw [hreg v]; omega⟩

/-! ## Section 3. Mader’s edge-cut lower bound for finite connected vertex-transitive graphs (1971) -/

section MaderEdgeConnectivity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem mem_edgeBoundary_mk {A : Finset V} {u v : V} :
    s(u, v) ∈ edgeBoundary G A ↔ G.Adj u v ∧ ((u ∈ A ∧ v ∉ A) ∨ (v ∈ A ∧ u ∉ A)) := by
  simp only [edgeBoundary, Finset.mem_filter, mem_edgeFinset, Sym2.eq_iff]
  constructor
  · rintro ⟨hadj, a, ha, b, hb, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨hadj, Or.inl ⟨ha, hb⟩⟩
    · exact ⟨hadj, Or.inr ⟨ha, hb⟩⟩
  · rintro ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · exact ⟨hadj, u, hu, v, hv, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨hadj, v, hv, u, hu, Or.inr ⟨rfl, rfl⟩⟩

theorem edgeBoundary_compl (A : Finset V) :
    edgeBoundary G (Finset.univ \ A) = edgeBoundary G A := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_edgeBoundary_mk, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
    tauto

theorem edgeBoundary_singleton (v : V) :
    (edgeBoundary G {v}).card = G.degree v := by
  symm
  refine Finset.card_bij (fun w _ => s(v, w)) ?_ ?_ ?_
  · intro w hw
    rw [mem_neighborFinset] at hw
    exact mem_edgeBoundary_mk.mpr ⟨hw, Or.inl ⟨Finset.mem_singleton_self v, by simp [hw.ne.symm]⟩⟩
  · intro w₁ _ w₂ _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h⟩ | ⟨h1, h2⟩
    · exact h
    · exact h2.trans h1
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeBoundary_mk] at he
      rcases he.2 with ⟨ha, _⟩ | ⟨hb, _⟩
      · rw [Finset.mem_singleton.mp ha] at he ⊢
        exact ⟨b, (mem_neighborFinset _ _ _).mpr he.1, rfl⟩
      · rw [Finset.mem_singleton.mp hb] at he ⊢
        exact ⟨a, (mem_neighborFinset _ _ _).mpr he.1.symm, Sym2.eq_swap⟩

theorem edgeBoundary_image_iso (σ : G ≃g G) (A : Finset V) :
    (edgeBoundary G (A.image σ)).card = (edgeBoundary G A).card := by
  refine Finset.card_bij (fun e _ => e.map σ.symm) ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeBoundary_mk] at he
      change s(σ.symm a, σ.symm b) ∈ edgeBoundary G A
      rw [mem_edgeBoundary_mk]
      refine ⟨σ.symm.map_adj_iff.mpr he.1, ?_⟩
      have hmem : ∀ z, σ.symm z ∈ A ↔ z ∈ A.image σ := fun z => by
        simp only [Finset.mem_image]
        exact ⟨fun h => ⟨σ.symm z, h, σ.apply_symm_apply z⟩,
               fun ⟨w, hw, hwz⟩ => by
                 have : σ.symm z = w := by rw [← hwz]; exact σ.symm_apply_apply w
                 rwa [this]⟩
      rw [hmem a, hmem b]
      exact he.2
  · intro e₁ _ e₂ _ heq
    exact Sym2.map.injective σ.symm.injective heq
  · intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeBoundary_mk] at he
      refine ⟨s(σ a, σ b), ?_, by simp⟩
      rw [mem_edgeBoundary_mk]
      refine ⟨σ.map_adj_iff.mpr he.1, ?_⟩
      have hmem : ∀ z, σ z ∈ A.image σ ↔ z ∈ A := fun z => by
        simp only [Finset.mem_image]
        exact ⟨fun ⟨w, hw, h⟩ => σ.injective h ▸ hw, fun h => ⟨z, h, rfl⟩⟩
      rw [hmem a, hmem b]
      exact he.2

/-- Submodularity of the graph edge-cut function:
`|∂(A ∩ B)| + |∂(A ∪ B)| ≤ |∂A| + |∂B|`. -/
theorem edgeBoundary_submodular (A B : Finset V) :
    (edgeBoundary G (A ∩ B)).card + (edgeBoundary G (A ∪ B)).card ≤
      (edgeBoundary G A).card + (edgeBoundary G B).card := by
  have hcount : ∀ S : Finset V,
      (edgeBoundary G S).card = ∑ e ∈ G.edgeFinset, if e ∈ edgeBoundary G S then 1 else 0 := by
    intro S
    rw [← Finset.card_filter]
    congr 1; ext e
    simp only [Finset.mem_filter, edgeBoundary]
    tauto
  rw [hcount (A ∩ B), hcount (A ∪ B), hcount A, hcount B, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun e he => ?_)
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := mem_edgeFinset.mp he
    simp only [mem_edgeBoundary_mk, huv, true_and, Finset.mem_inter, Finset.mem_union]
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;> by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B <;>
      simp [huA, hvA, huB, hvB]

/-- Degree sum identity on a subset `A`: `∑ a ∈ A, (G.neighborFinset a \ A).card = (edgeBoundary G A).card`. -/
theorem sum_sdiff_neighbors_eq_edgeBoundary (A : Finset V) :
    ∑ a ∈ A, (G.neighborFinset a \ A).card = (edgeBoundary G A).card := by
  have h1 : ∑ a ∈ A, (G.neighborFinset a \ A).card =
      ((A ×ˢ (Finset.univ \ A)).filter (fun p : V × V => G.Adj p.1 p.2)).card := by
    have hsplit : (A ×ˢ (Finset.univ \ A)).filter (fun p : V × V => G.Adj p.1 p.2) =
        A.biUnion (fun a => (G.neighborFinset a \ A).map ⟨fun b => (a, b), fun _ _ h => congrArg Prod.snd h⟩) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_map, mem_neighborFinset]
      constructor
      · rintro ⟨⟨ha, hb⟩, hab⟩; exact ⟨a, ha, b, ⟨hab, hb⟩, rfl⟩
      · rintro ⟨a', ha', b', ⟨hab, hb⟩, heq⟩; cases heq; exact ⟨⟨ha', hb⟩, hab⟩
    rw [hsplit, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun a _ => (Finset.card_map _).symm)
    · intro a₁ _ a₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1; obtain ⟨_, _, heq⟩ := hp2
      exact hne (congrArg Prod.fst heq).symm
  rw [h1]
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro ⟨a, b⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp
    exact mem_edgeBoundary_mk.mpr ⟨hp.2, Or.inl hp.1⟩
  · intro ⟨a₁, b₁⟩ hp1 ⟨a₂, b₂⟩ hp2 heq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at hp1 hp2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hp2.1.1 hp1.1.2
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeBoundary_mk] at he
      rcases he.2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact ⟨(u, v), by simp [hu, hv, he.1], rfl⟩
      · exact ⟨(v, u), by simp [hu, hv, he.1.symm], Sym2.eq_swap⟩

end MaderEdgeConnectivity

/-- **Mader's Theorem (`mader_vt_edge_connectivity`, 1971):**
Every finite connected vertex-transitive `d`-regular simple graph `G` is `d`-edge-cut-connected:
for every nonempty proper vertex subset `A ⊂ V`, `d ≤ (edgeBoundary G A).card`. -/
theorem mader_vt_edge_connectivity {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hconn : G.Connected) (hvt : IsVertexTransitive G) (hreg : IsKRegular G d) :
    IsKEdgeCutConnected G d := by
  intro A_init hA_ne hA_proper
  by_contra hlt_d
  -- Let `λ` be the minimum size of `edgeBoundary G A` over nonempty proper `A`, and `m` the minimum
  -- size of `A` achieving `λ`!
  let cuts : Finset (Finset V) := Finset.univ.filter (fun A : Finset V => A.Nonempty ∧ A ≠ Finset.univ)
  have hcuts_ne : cuts.Nonempty := ⟨A_init, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA_ne, hA_proper⟩⟩
  obtain ⟨A_lam, hA_lam_mem, hA_lam_min⟩ := Finset.exists_min_image cuts (fun A => (edgeBoundary G A).card) hcuts_ne
  let lam := (edgeBoundary G A_lam).card
  have hlam_lt : lam < d := by
    have hle := hA_lam_min A_init (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA_ne, hA_proper⟩)
    omega
  have hlam_pos : 0 < lam := by
    -- Since `G` is connected, every nonempty proper cut has at least 1 boundary edge!
    have hmem := (Finset.mem_filter.mp hA_lam_mem).2
    obtain ⟨u, hu⟩ := hmem.1
    have hex_v : ∃ v : V, v ∉ A_lam := by
      by_contra hall; push Not at hall
      exact hmem.2 (Finset.eq_univ_iff_forall.mpr hall)
    obtain ⟨v, hv⟩ := hex_v
    obtain ⟨p⟩ := hconn u v
    have hcross : ∀ {x y : V} (q : G.Walk x y), x ∈ A_lam → y ∉ A_lam →
        ∃ a ∈ A_lam, ∃ b ∉ A_lam, G.Adj a b := by
      intro x y q
      induction q with
      | nil => intro hx hy; exact absurd hx hy
      | @cons x y z hxy _ ih =>
        intro hx hz
        by_cases hy : y ∈ A_lam
        · exact ih hy hz
        · exact ⟨x, hx, y, hy, hxy⟩
    obtain ⟨a, ha, b, hb, hab⟩ := hcross p hu hv
    exact Finset.card_pos.mpr ⟨s(a, b), mem_edgeBoundary_mk.mpr ⟨hab, Or.inl ⟨ha, hb⟩⟩⟩
  let minCuts : Finset (Finset V) := cuts.filter (fun A => (edgeBoundary G A).card = lam)
  have hminCuts_ne : minCuts.Nonempty := ⟨A_lam, Finset.mem_filter.mpr ⟨hA_lam_mem, rfl⟩⟩
  obtain ⟨A₀, hA₀_mem, hA₀_min⟩ := Finset.exists_min_image minCuts Finset.card hminCuts_ne
  let m := A₀.card
  let IsBlock : Finset V → Prop := fun A =>
    A.Nonempty ∧ A ≠ Finset.univ ∧ (edgeBoundary G A).card = lam ∧ A.card = m
  have hlam_le : ∀ A : Finset V, A.Nonempty → A ≠ Finset.univ → lam ≤ (edgeBoundary G A).card :=
    fun A hne hpr => hA_lam_min A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hpr⟩)
  have hm_le : ∀ A : Finset V, A.Nonempty → A ≠ Finset.univ → (edgeBoundary G A).card = lam → m ≤ A.card :=
    fun A hne hpr hbd => hA₀_min A (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hpr⟩, hbd⟩)
  -- Automorphism invariance of blocks.
  have hblock_img : ∀ (σ : G ≃g G) A, IsBlock A → IsBlock (A.image σ) := by
    intro σ A ⟨hne, hpr, hbd, hcard⟩
    refine ⟨hne.image σ, ?_, ?_, ?_⟩
    · intro huniv
      apply hpr
      ext x
      simp only [Finset.mem_univ, iff_true]
      have : σ x ∈ A.image σ := huniv.symm ▸ Finset.mem_univ (σ x)
      rw [Finset.mem_image] at this
      obtain ⟨y, hy, hyx⟩ := this
      exact σ.injective hyx ▸ hy
    · rw [edgeBoundary_image_iso, hbd]
    · rw [Finset.card_image_of_injective _ σ.injective, hcard]
  -- Distinct blocks are pairwise disjoint!
  have hblock_disj : ∀ A A', IsBlock A → IsBlock A' → A ≠ A' → Disjoint A A' := by
    intro A A' hA hA' hne
    rw [Finset.disjoint_left]
    intro x hxA hxA'
    have hinter_ne : (A ∩ A').Nonempty := ⟨x, Finset.mem_inter.mpr ⟨hxA, hxA'⟩⟩
    have hinter_lt : (A ∩ A').card < m := by
      have hssub : A ∩ A' ⊂ A := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.inter_subset_left, fun heq => hne (Finset.eq_of_subset_of_card_le
          (heq ▸ Finset.inter_subset_right) (by rw [hA.2.2.2, hA'.2.2.2]))⟩
      rw [← hA.2.2.2]; exact Finset.card_lt_card hssub
    have hinter_pr : A ∩ A' ≠ Finset.univ := fun heq => by
      have : A = Finset.univ := Finset.eq_univ_iff_forall.mpr
        (fun z => (Finset.mem_inter.mp (heq.symm ▸ Finset.mem_univ z)).1)
      exact hA.2.1 this
    have hunion_ne : (A ∪ A').Nonempty := hA.1.mono Finset.subset_union_left
    by_cases hunion_univ : A ∪ A' = Finset.univ
    · -- If `A ∪ A' = univ`, then `A \ A' = univ \ A'` has cut `= lam` and strictly smaller size `< m`!
      have hsdiff_eq : Finset.univ \ A' = A \ A' := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · intro hz
          have : z ∈ A ∪ A' := hunion_univ.symm ▸ Finset.mem_univ z
          rw [Finset.mem_union] at this
          exact ⟨this.resolve_right hz, hz⟩
        · exact fun h => h.2
      have hcompl_ne : (Finset.univ \ A').Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
        apply hA'.2.1; ext z; simp only [Finset.mem_univ, iff_true]
        by_contra hz; have : z ∈ Finset.univ \ A' := by simp [hz]
        rw [h] at this; exact Finset.notMem_empty _ this
      have hcompl_pr : Finset.univ \ A' ≠ Finset.univ := by
        intro heq; obtain ⟨y, hy⟩ := hA'.1
        have : y ∈ Finset.univ \ A' := heq.symm ▸ Finset.mem_univ y
        exact (Finset.mem_sdiff.mp this).2 hy
      have hcompl_bd : (edgeBoundary G (Finset.univ \ A')).card = lam := by
        rw [edgeBoundary_compl, hA'.2.2.1]
      have hge := hm_le _ hcompl_ne hcompl_pr hcompl_bd
      have hlt : (A \ A').card < m := by
        have hssub : A \ A' ⊂ A := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.sdiff_subset, fun heq => (Finset.mem_sdiff.mp (heq.symm ▸ hxA)).2 hxA'⟩
        rw [← hA.2.2.2]; exact Finset.card_lt_card hssub
      rw [hsdiff_eq] at hge; omega
    · -- Otherwise `A ∪ A'` is nonempty proper, so submodularity forces `|∂(A ∩ A')| = lam`, contradicting `|A ∩ A'| < m`!
      have hsub := edgeBoundary_submodular (G := G) A A'
      rw [hA.2.2.1, hA'.2.2.1] at hsub
      have hge1 := hlam_le (A ∩ A') hinter_ne hinter_pr
      have hge2 := hlam_le (A ∪ A') hunion_ne hunion_univ
      have heq1 : (edgeBoundary G (A ∩ A')).card = lam := by omega
      have hge_m := hm_le (A ∩ A') hinter_ne hinter_pr heq1
      omega
  -- For any `v ∈ A₀`, every `σ` with `σ v₀ = v` fixes `A₀`! Hence every vertex in `A₀` has the SAME
  -- external degree `d_ext`, giving `lam = |A₀| * d_ext ≥ |A₀|`!
  have hA₀_block : IsBlock A₀ := by
    have hm1 := Finset.mem_filter.mp hA₀_mem
    have hm2 := Finset.mem_filter.mp hm1.1
    exact ⟨hm2.2.1, hm2.2.2, hm1.2, rfl⟩
  obtain ⟨v₀, hv₀⟩ := hA₀_block.1
  have hconst_ext : ∀ a ∈ A₀, (G.neighborFinset a \ A₀).card = (G.neighborFinset v₀ \ A₀).card := by
    intro a ha
    obtain ⟨σ, hσ⟩ := hvt v₀ a
    have hσA : A₀.image σ = A₀ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hblock_disj (A₀.image σ) A₀ (hblock_img σ A₀ hA₀_block) hA₀_block hne)
        (Finset.mem_image.mpr ⟨v₀, hv₀, hσ⟩) ha
    refine Finset.card_bij (fun w _ => σ.symm w) ?_ ?_ ?_
    · intro w hw
      simp only [Finset.mem_sdiff, mem_neighborFinset] at hw ⊢
      refine ⟨?_, ?_⟩
      · have := σ.symm.map_adj_iff.mpr hw.1
        have hv : σ.symm a = v₀ := by rw [← hσ]; exact σ.symm_apply_apply v₀
        rwa [hv] at this
      · intro hm; exact hw.2 (hσA ▸ Finset.mem_image.mpr ⟨σ.symm w, hm, σ.apply_symm_apply w⟩)
    · intro _ _ _ _ h; exact σ.symm.injective h
    · intro u hu
      simp only [Finset.mem_sdiff, mem_neighborFinset] at hu
      refine ⟨σ u, ?_, σ.symm_apply_apply u⟩
      simp only [Finset.mem_sdiff, mem_neighborFinset]
      refine ⟨hσ ▸ σ.map_adj_iff.mpr hu.1, ?_⟩
      intro hm; rw [← hσA, Finset.mem_image] at hm
      obtain ⟨z, hz, hzu⟩ := hm
      exact hu.2 (σ.injective hzu ▸ hz)
  have hsum_bd : ∑ a ∈ A₀, (G.neighborFinset a \ A₀).card = lam := by
    rw [sum_sdiff_neighbors_eq_edgeBoundary, hA₀_block.2.2.1]
  rw [Finset.sum_congr rfl hconst_ext, Finset.sum_const, smul_eq_mul] at hsum_bd
  set d_ext := (G.neighborFinset v₀ \ A₀).card
  have hd_ext_pos : 1 ≤ d_ext := by
    by_contra h0; have : d_ext = 0 := by omega
    rw [this, mul_zero] at hsum_bd; omega
  have hm_le_lam : m ≤ lam := by
    calc m = A₀.card := rfl
      _ ≤ A₀.card * d_ext := Nat.le_mul_of_pos_right _ (by omega)
      _ = lam := hsum_bd
  -- Also `m > d` (from `d * m = ∑_{a ∈ A₀} deg(a) = ∑ (deg_in) + lam ≤ m*(m - 1) + lam` with `lam < d` and `m ≥ 2`)!
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have h1 : A₀.card = 1 := by have := Finset.card_pos.mpr hA₀_block.1; omega
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    have hbd_eq := hA₀_block.2.2.1
    rw [hx, edgeBoundary_singleton, hreg x] at hbd_eq
    omega
  have hdeg_in : ∀ a ∈ A₀, (G.neighborFinset a ∩ A₀).card ≤ m - 1 := by
    intro a ha
    have hsub : G.neighborFinset a ∩ A₀ ⊆ A₀.erase a := by
      intro w hw; rw [Finset.mem_inter, mem_neighborFinset] at hw
      exact Finset.mem_erase.mpr ⟨hw.1.ne.symm, hw.2⟩
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem ha])
  have hdeg_v0 : d = (G.neighborFinset v₀ ∩ A₀).card + d_ext := by
    rw [← hreg v₀, SimpleGraph.degree]
    exact (Finset.card_inter_add_card_sdiff (G.neighborFinset v₀) A₀).symm
  have h1 : d + 1 ≤ m + d_ext := by have := hdeg_in v₀ hv₀; omega
  have h2 : d * m + m ≤ m * m + lam := by
    have := Nat.mul_le_mul_right m h1
    calc d * m + m = (d + 1) * m := by ring
      _ ≤ (m + d_ext) * m := this
      _ = m * m + m * d_ext := by ring
      _ = m * m + lam := by rw [hsum_bd]
  nlinarith

/-! ## Section 4: 4-Edge-Cut-Connectivity Corollary of Nash-Williams–Tutte (`k = 2`), Jaeger (1979), & Unconditional Theorem 2B(3) -/

section NashWilliamsTutteAndJaeger

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For an acyclic graph `T`, `OnFundPath T e f` holds iff `e = s(u, v)` has endpoints reachable
in `T` and `f ∈ E(T)` lies on the unique `(u, v)`-path of `T` (i.e., deleting `f` disconnects `u`
and `v` in `T`). -/
def OnFundPath (T : SimpleGraph V) (e f : Sym2 V) : Prop :=
  f ∈ T.edgeSet ∧ ∀ u v : V, e = s(u, v) → T.Reachable u v ∧ ¬ (T.deleteEdges {f}).Reachable u v

private theorem sym2_exists_mk {α : Type*} (e : Sym2 α) : ∃ x y : α, e = s(x, y) := by
  induction e using Sym2.ind with
  | _ x y => exact ⟨x, y, rfl⟩

omit [Fintype V] [DecidableEq V] in
/-- In an acyclic graph `T`, if `T.Reachable u v` and NO edge `f ∈ S` satisfies `OnFundPath T s(u, v) f`,
then `(T.deleteEdges S).Reachable u v`. -/
theorem reachable_deleteEdges_of_not_onFundPath {T : SimpleGraph V} (hT : T.IsAcyclic)
    {u v : V} (hreach : T.Reachable u v) {S : Set (Sym2 V)}
    (hno : ∀ f ∈ S, ¬ OnFundPath T s(u, v) f) :
    (T.deleteEdges S).Reachable u v := by
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  -- Every edge `f ∈ p.edges` MUST satisfy `OnFundPath T s(u, v) f`, hence `f ∉ S`!
  have havoid : ∀ f ∈ p.edges, f ∉ S := by
    intro f hf hfS
    apply hno f hfS
    refine ⟨p.edges_subset_edgeSet hf, fun a b heq => ?_⟩
    rw [Sym2.eq_iff] at heq
    have hdisconn : ¬ (T.deleteEdges {f}).Reachable u v := by
      intro hreach'
      obtain ⟨q', hq'⟩ := hreach'.exists_isPath
      let q : T.Walk u v := q'.mapLe (deleteEdges_le _)
      have hq_path : q.IsPath := hq'.mapLe (deleteEdges_le _)
      have : Subsingleton (T.Path u v) := hT.subsingleton_path u v
      have hpq : (⟨p, hp⟩ : T.Path u v) = ⟨q, hq_path⟩ := Subsingleton.elim _ _
      have hf_in_q : f ∈ q.edges := by
        have : p = q := congrArg Subtype.val hpq
        rwa [← this]
      have hqe : q.edges = q'.edges := by simp [q, Walk.mapLe, Walk.edges_map]
      rw [hqe] at hf_in_q
      have hqe' : f ∈ (T.deleteEdges {f}).edgeSet := q'.edges_subset_edgeSet hf_in_q
      induction f using Sym2.ind with
      | _ x y => exact (deleteEdges_adj.mp hqe').2 rfl
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hreach, hdisconn⟩
    · exact ⟨hreach.symm, fun h => hdisconn h.symm⟩
  exact ⟨p.toDeleteEdges S havoid⟩

omit [Fintype V] [DecidableEq V] in
/-- **Chordless Forest Exchange Lemma (`acyclic_chordless_swap`):**
Given an acyclic graph `T` and sequences `a, b : Fin q → Sym2 V` with `b j ∈ T.edgeSet`,
`a j = s(u, v)` (`u ≠ v`), `OnFundPath T (a j) (b j)` for all `j`, and **chordlessness**
`∀ j < l, ¬ OnFundPath T (a j) (b l)`:
1. The swapped graph `T' := (T.deleteEdges (Set.range b)) ⊔ fromEdgeSet (Set.range a)` is acyclic;
2. Every pair of vertices reachable in `T'` is ALREADY reachable in `T`! -/
theorem acyclic_chordless_swap {T : SimpleGraph V} (hT : T.IsAcyclic)
    {q : ℕ} (a b : Fin q → Sym2 V)
    (ha_not_diag : ∀ j : Fin q, ¬ (a j).IsDiag)
    (hfund : ∀ j : Fin q, OnFundPath T (a j) (b j))
    (hchord : ∀ j l : Fin q, j.1 < l.1 → ¬ OnFundPath T (a j) (b l)) :
    let T' := (T.deleteEdges (Set.range b)) ⊔ SimpleGraph.fromEdgeSet (Set.range a)
    T'.IsAcyclic ∧ ∀ u v : V, T'.Reachable u v → T.Reachable u v := by
  -- Prove by induction on `k ≤ q` for `F k := (T.deleteEdges (Set.range b)) ⊔ fromEdgeSet {a j | j.1 < k}`:
  -- `(F k).IsAcyclic ∧ ∀ u v, (F k).Reachable u v → (T.deleteEdges {b l | k ≤ l.1}).Reachable u v`!
  let F (k : ℕ) : SimpleGraph V :=
    (T.deleteEdges (Set.range b)) ⊔ SimpleGraph.fromEdgeSet {e | ∃ j : Fin q, j.1 < k ∧ a j = e}
  have hind : ∀ k : ℕ, k ≤ q →
      (F k).IsAcyclic ∧
      ∀ u v : V, (F k).Reachable u v →
        (T.deleteEdges {e | ∃ l : Fin q, k ≤ l.1 ∧ b l = e}).Reachable u v := by
    intro k
    induction k with
    | zero =>
      intro _
      have hF0 : F 0 = T.deleteEdges (Set.range b) := by
        ext u v; simp [F]
      have hset : {e : Sym2 V | ∃ l : Fin q, 0 ≤ l.1 ∧ b l = e} = Set.range b := by
        ext e; simp
      rw [hF0, hset]
      exact ⟨hT.anti (deleteEdges_le _), fun _ _ h => h⟩
    | succ k ih =>
      intro hk_le
      obtain ⟨hFk_acyc, hFk_reach⟩ := ih (by omega)
      set j₀ : Fin q := ⟨k, by omega⟩
      -- Decompose `a j₀ = s(x, y)` with `x ≠ y`.
      obtain ⟨x, y, hxy_eq⟩ := sym2_exists_mk (a j₀)
      have hxy_ne : x ≠ y := by
        intro h; subst h; exact ha_not_diag j₀ (hxy_eq ▸ Sym2.mk_isDiag_iff.mpr rfl)
      have hstep_eq : F (k + 1) = F k ⊔ SimpleGraph.fromEdgeSet {s(x, y)} := by
        ext u v
        simp only [F, sup_adj, fromEdgeSet_adj, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro (h | ⟨⟨j, hj_lt, hjeq⟩, huv⟩)
          · exact Or.inl (Or.inl h)
          · by_cases hjk : j.1 < k
            · exact Or.inl (Or.inr ⟨⟨j, hjk, hjeq⟩, huv⟩)
            · have hje : j = j₀ := Fin.ext (by change j.1 = k; omega)
              rw [hje, hxy_eq] at hjeq
              exact Or.inr ⟨hjeq.symm, huv⟩
        · rintro ((h | ⟨⟨j, hjk, hjeq⟩, huv⟩) | ⟨heq, huv⟩)
          · exact Or.inl h
          · exact Or.inr ⟨⟨j, by omega, hjeq⟩, huv⟩
          · exact Or.inr ⟨⟨j₀, by simp [j₀], hxy_eq.trans heq.symm⟩, huv⟩
      -- `¬ (F k).Reachable x y`: else by IH, `(T.deleteEdges {b l | k ≤ l.1}).Reachable x y`,
      -- contradicting `OnFundPath T (a j₀) (b j₀)`!
      have hnot_reach : ¬ (F k).Reachable x y := by
        intro hr
        have hdel := hFk_reach x y hr
        have hle : T.deleteEdges {e | ∃ l : Fin q, k ≤ l.1 ∧ b l = e} ≤ T.deleteEdges {b j₀} := by
          apply deleteEdges_anti
          intro e he
          simp only [Set.mem_singleton_iff] at he
          exact ⟨j₀, le_rfl, he.symm⟩
        exact ((hfund j₀).2 x y hxy_eq).2 (hdel.mono hle)
      have hFk1_acyc : (F (k + 1)).IsAcyclic := by
        rw [hstep_eq]
        exact hFk_acyc.sup_edge_of_not_reachable hnot_reach
      -- Reachability invariant: every edge of `F (k + 1)` connects vertices reachable in
      -- `T.deleteEdges {b l | k + 1 ≤ l.1}`!
      have hFk1_reach : ∀ u v : V, (F (k + 1)).Reachable u v →
          (T.deleteEdges {e | ∃ l : Fin q, k + 1 ≤ l.1 ∧ b l = e}).Reachable u v := by
        -- Show every single adjacency of `F (k + 1)` is reachable in `T_rem := T.deleteEdges {b l | k + 1 ≤ l.1}`!
        let T_rem := T.deleteEdges {e | ∃ l : Fin q, k + 1 ≤ l.1 ∧ b l = e}
        have hedge_reach : ∀ u v : V, (F (k + 1)).Adj u v → T_rem.Reachable u v := by
          intro u v huv
          rw [hstep_eq, sup_adj, fromEdgeSet_adj] at huv
          rcases huv with hFk_adj | ⟨heq, _⟩
          · have hr := hFk_reach u v hFk_adj.reachable
            exact hr.mono (deleteEdges_anti (fun e he => by
              rcases he with ⟨l, hl, hle⟩; exact ⟨l, by omega, hle⟩))
          · -- `s(u, v) = s(x, y) = a j₀`: by chordlessness, NO `b l` with `l.1 ≥ k + 1` lies on `OnFundPath T s(x, y)`!
            have hxy_rem : T_rem.Reachable x y :=
              reachable_deleteEdges_of_not_onFundPath hT ((hfund j₀).2 x y hxy_eq).1
                (fun f ⟨l, hl, hlf⟩ => hlf ▸ hxy_eq ▸ hchord j₀ l (by simp [j₀]; omega))
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hxy_rem
            · exact hxy_rem.symm
        intro u v ⟨p⟩
        induction p with
        | nil => exact Reachable.refl _
        | @cons a b c hab _ ihp => exact (hedge_reach a b hab).trans ihp
      exact ⟨hFk1_acyc, hFk1_reach⟩
  have hq := hind q le_rfl
  have hFq_eq : F q = (T.deleteEdges (Set.range b)) ⊔ SimpleGraph.fromEdgeSet (Set.range a) := by
    ext u v
    simp only [F, sup_adj, fromEdgeSet_adj, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro (h | ⟨⟨j, _, hjeq⟩, huv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨j, hjeq⟩, huv⟩
    · rintro (h | ⟨⟨j, hjeq⟩, huv⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨j, j.2, hjeq⟩, huv⟩
  have hrem_eq : T.deleteEdges {e | ∃ l : Fin q, q ≤ l.1 ∧ b l = e} = T := by
    ext u v
    simp only [deleteEdges_adj, Set.mem_ofPred_eq, not_exists, not_and]
    exact ⟨fun h => h.1, fun h => ⟨h, fun l hl => absurd hl (not_le.mpr l.2)⟩⟩
  rw [hFq_eq, hrem_eq] at hq
  exact hq

/-- Every acyclic graph on a finite type `V` satisfies `|E(T)| + #(components of T) = |V|`! -/
theorem card_edgeFinset_acyclic_eq (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsAcyclic) :
    T.edgeFinset.card + Nat.card T.ConnectedComponent = Fintype.card V := by
  classical
  have : Finite T.ConnectedComponent := Finite.of_surjective T.connectedComponentMk (fun c => c.exists_rep)
  let _ : Fintype T.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  have hcomp_edges : ∀ c : T.ConnectedComponent,
      (T.edgeFinset.filter (fun e => ∀ v ∈ e, T.connectedComponentMk v = c)).card + 1 =
        (Finset.univ.filter (fun v : V => T.connectedComponentMk v = c)).card := by
    intro c
    have htree : c.toSimpleGraph.IsTree := hT.isTree_connectedComponent c
    have hcard_tree := htree.card_edgeFinset
    have hV_eq : Fintype.card c = (Finset.univ.filter (fun v : V => T.connectedComponentMk v = c)).card := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
      · intro x _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro v hv; exact ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩
    have hE_eq : c.toSimpleGraph.edgeFinset.card =
        (T.edgeFinset.filter (fun e => ∀ v ∈ e, T.connectedComponentMk v = c)).card := by
      refine Finset.card_bij (fun e _ => e.map Subtype.val) ?_ ?_ ?_
      · intro e he
        induction e using Sym2.ind with
        | _ a b =>
          rw [mem_edgeFinset] at he
          change s(a.1, b.1) ∈ T.edgeFinset.filter _
          simp only [Finset.mem_filter, mem_edgeFinset]
          refine ⟨he, fun v hv => ?_⟩
          rw [Sym2.mem_iff] at hv
          rcases hv with rfl | rfl; exact a.2; exact b.2
      · intro e₁ _ e₂ _ h; exact Sym2.map.injective Subtype.val_injective h
      · intro e he
        induction e using Sym2.ind with
        | _ a b =>
          simp only [Finset.mem_filter, mem_edgeFinset] at he
          have ha : T.connectedComponentMk a = c := he.2 a (Sym2.mem_mk_left a b)
          have hb : T.connectedComponentMk b = c := he.2 b (Sym2.mem_mk_right a b)
          refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
          rw [mem_edgeFinset]
          exact he.1
    have : Nonempty c := c.nonempty_supp.to_subtype
    have hpos : 1 ≤ Fintype.card c := Fintype.card_pos
    rw [← hE_eq, ← hV_eq]
    omega
  have hsum : ∑ c : T.ConnectedComponent,
      ((T.edgeFinset.filter (fun e => ∀ v ∈ e, T.connectedComponentMk v = c)).card + 1) =
      ∑ c : T.ConnectedComponent, (Finset.univ.filter (fun v : V => T.connectedComponentMk v = c)).card :=
    Finset.sum_congr rfl (fun c _ => hcomp_edges c)
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at hsum
  have hsum_V : ∑ c : T.ConnectedComponent,
      (Finset.univ.filter (fun v : V => T.connectedComponentMk v = c)).card = Fintype.card V := by
    rw [← Finset.card_biUnion]
    · have : (Finset.univ : Finset T.ConnectedComponent).biUnion
          (fun c => Finset.univ.filter (fun v : V => T.connectedComponentMk v = c)) = Finset.univ := by
        ext v; simp
      rw [this, Finset.card_univ]
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro v h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
  have hsum_E : ∑ c : T.ConnectedComponent,
      (T.edgeFinset.filter (fun e => ∀ v ∈ e, T.connectedComponentMk v = c)).card = T.edgeFinset.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, mem_edgeFinset]
        constructor
        · rintro ⟨_, h, _⟩; exact h
        · intro hab
          refine ⟨T.connectedComponentMk a, hab, fun v hv => ?_⟩
          rw [Sym2.mem_iff] at hv
          rcases hv with rfl | rfl
          · rfl
          · exact (ConnectedComponent.eq.mpr hab.reachable).symm
    · intro c₁ _ c₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      induction e using Sym2.ind with
      | _ a b =>
        rw [Finset.mem_filter] at h1 h2
        exact hne ((h1.2 a (Sym2.mem_mk_left a b)).symm.trans (h2.2 a (Sym2.mem_mk_left a b)))
  rw [hsum_V, hsum_E] at hsum
  exact hsum

/-- Internal directed exchange step for Nash-Williams–Tutte (`k = 2`). -/
private def NwtStep (G T₁ T₂ : SimpleGraph V) [DecidableRel G.Adj] (e f : Sym2 V) : Prop :=
  e ∈ G.edgeFinset ∧ f ∈ G.edgeFinset ∧
  ((e ∉ T₁.edgeSet ∧ f ∈ T₁.edgeSet ∧ OnFundPath T₁ e f) ∨
   (e ∉ T₂.edgeSet ∧ f ∈ T₂.edgeSet ∧ OnFundPath T₂ e f))

/-- Internal target predicate: `e ∈ G.edgeFinset` bridges two distinct components of `T₁` or `T₂`. -/
private def NwtTarget (G T₁ T₂ : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) : Prop :=
  e ∈ G.edgeFinset ∧
  ((∀ u v, e = s(u, v) → ¬ T₁.Reachable u v) ∨ (∀ u v, e = s(u, v) → ¬ T₂.Reachable u v))

/-- Internal augmenting path in the `k = 2` exchange digraph ending at a target edge. -/
private def NwtAugPath (G T₁ T₂ : SimpleGraph V) [DecidableRel G.Adj] (P : List (Sym2 V)) : Prop :=
  P ≠ [] ∧ (∀ e ∈ P, e ∈ G.edgeFinset) ∧
  (∀ (i : ℕ) (hi : i + 1 < P.length), NwtStep G T₁ T₂ P[i] P[i + 1]) ∧
  ∃ h : P ≠ [], NwtTarget G T₁ T₂ (P.getLast h)

omit [Fintype V] in
/-- Internal helper: deleting `Set.range b` and adding `Set.range a` preserves edge count. -/
private theorem nwt_swap_card_eq {q : ℕ} (T Tm : SimpleGraph V)
    [Fintype T.edgeSet] [Fintype Tm.edgeSet]
    (a b : Fin q → Sym2 V)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hb_in : ∀ k : Fin q, b k ∈ T.edgeSet)
    (ha_not : ∀ k : Fin q, a k ∉ T.edgeSet)
    (hTm_edges : Tm.edgeSet = (T.edgeSet \ Set.range b) ∪ Set.range a) :
    Tm.edgeFinset.card = T.edgeFinset.card := by
  classical
  have hfin_eq : Tm.edgeFinset = (T.edgeFinset \ Finset.univ.image b) ∪ Finset.univ.image a := by
    ext e
    simp only [mem_edgeFinset, hTm_edges, Set.mem_union, Set.mem_sdiff, Set.mem_range,
      Finset.mem_union, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and]
  have hsub_b : Finset.univ.image b ⊆ T.edgeFinset := by
    intro e he; rw [Finset.mem_image] at he; obtain ⟨k, _, rfl⟩ := he
    exact mem_edgeFinset.mpr (hb_in k)
  have hdisj_ab : Disjoint (T.edgeFinset \ Finset.univ.image b) (Finset.univ.image a) := by
    rw [Finset.disjoint_left]; intro e he1 he2
    rw [Finset.mem_image] at he2; obtain ⟨k, _, rfl⟩ := he2
    exact ha_not k (mem_edgeFinset.mp (Finset.mem_sdiff.mp he1).1)
  rw [hfin_eq, Finset.card_union_of_disjoint hdisj_ab, Finset.card_sdiff_of_subset hsub_b,
    Finset.card_image_of_injective _ ha_inj, Finset.card_image_of_injective _ hb_inj,
    Finset.card_univ]
  have hle : (Finset.univ.image b).card ≤ T.edgeFinset.card := Finset.card_le_card hsub_b
  rw [Finset.card_image_of_injective _ hb_inj, Finset.card_univ] at hle
  omega

/-- Internal helper: any `NwtAugPath` can be shortened to a `Nodup` `NwtAugPath` with the same head. -/
private theorem nwt_exists_nodup_augPath (G T₁ T₂ : SimpleGraph V) [DecidableRel G.Adj]
    (P : List (Sym2 V)) (hP : NwtAugPath G T₁ T₂ P) :
    ∃ Q : List (Sym2 V), NwtAugPath G T₁ T₂ Q ∧ Q.Nodup ∧ Q.length ≤ P.length ∧
      (∃ hPne : P ≠ [], ∃ hQne : Q ≠ [], Q.head hQne = P.head hPne) := by
  induction hlen : P.length using Nat.strong_induction_on generalizing P with
  | h n ihP =>
    by_cases hnod : P.Nodup
    · exact ⟨P, hP, hnod, hlen.le, hP.1, hP.1, rfl⟩
    · have hex_dup : ∃ i j : ℕ, ∃ (hij : i < j) (hj : j < P.length),
          P[i]'(lt_trans hij hj) = P[j]'hj := by
        by_contra hno; push Not at hno
        apply hnod
        rw [List.nodup_iff_injective_getElem]
        intro ⟨i, hi⟩ ⟨j, hj⟩ heq
        by_contra hne
        have : i < j ∨ j < i := by have : i ≠ j := fun h => hne (Fin.ext h); omega
        rcases this with hlt | hlt
        · exact hno i j hlt hj heq
        · exact hno j i hlt hi heq.symm
      obtain ⟨i, j, hij, hj, hdup⟩ := hex_dup
      let P' := P.take (i + 1) ++ P.drop (j + 1)
      have hP'_lt : P'.length < n := by
        simp only [P', List.length_append, List.length_take, List.length_drop]
        rw [Nat.min_eq_left (by omega : i + 1 ≤ P.length)]; omega
      have hP'_ne : P' ≠ [] := by simp [P', hP.1]
      have hP'_head : P'.head hP'_ne = P.head hP.1 := by
        rw [List.head_append_of_ne_nil (by simp [hP.1])]
        rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero, List.getElem_take]
      have hP'_last : P'.getLast hP'_ne = P.getLast hP.1 := by
        by_cases hjlast : j + 1 = P.length
        · have hdrop0 : P.drop (j + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
          simp only [P', hdrop0, List.append_nil]
          rw [List.getLast_eq_getElem, List.getLast_eq_getElem]
          have hlen_t : (P.take (i + 1)).length = i + 1 := by simp [Nat.min_eq_left (by omega : i + 1 ≤ P.length)]
          have h1 : (P.take (i + 1))[(P.take (i + 1)).length - 1]'(by omega) = P[i]'(by omega) := by
            simp only [List.getElem_take]; congr 1; omega
          rw [h1, hdup]; congr 1; omega
        · have hdrop_ne : P.drop (j + 1) ≠ [] := by
            intro h; have := List.drop_eq_nil_iff.mp h; omega
          rw [List.getLast_append_of_ne_nil _ hdrop_ne]
          simp only [List.getLast_eq_getElem, List.length_drop, List.getElem_drop]
          congr 1; omega
      have hP'_aug : NwtAugPath G T₁ T₂ P' := by
        refine ⟨hP'_ne, ?_, ?_, hP'_ne, hP'_last ▸ hP.2.2.2.choose_spec⟩
        · intro e he
          simp only [P', List.mem_append] at he
          rcases he with h | h
          · exact hP.2.1 e (List.mem_of_mem_take h)
          · exact hP.2.1 e (List.mem_of_mem_drop h)
        · intro k hk
          have hlen_t : (P.take (i + 1)).length = i + 1 := by simp [Nat.min_eq_left (by omega : i + 1 ≤ P.length)]
          rw [List.length_append, hlen_t, List.length_drop] at hk
          by_cases hk1 : k + 1 < i + 1
          · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
            simp only [List.getElem_take]
            exact hP.2.2.1 k (by omega)
          · by_cases hk2 : i + 1 ≤ k
            · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
              simp only [hlen_t, List.getElem_drop]
              have hsub : j + 1 + (k + 1 - (i + 1)) = (j + 1 + (k - (i + 1))) + 1 := by omega
              simp only [hsub]
              exact hP.2.2.1 (j + 1 + (k - (i + 1))) (by omega)
            · have hki : k = i := by omega
              rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
              simp only [hlen_t, List.getElem_take, List.getElem_drop, hki, Nat.sub_self, Nat.add_zero, hdup]
              exact hP.2.2.1 j (by omega)
      obtain ⟨Q, hQ_aug, hQ_nodup, hQle, _, hQne, hQhd⟩ := ihP P'.length hP'_lt P' hP'_aug rfl
      exact ⟨Q, hQ_aug, hQ_nodup, by omega, hP.1, hQne, hQhd.trans hP'_head⟩

/-- Internal helper (Case 1 of Nash-Williams–Tutte): an augmenting path starting from an unused
edge strictly increases `|E(T₁)| + |E(T₂)|`. -/
private theorem nwt_case1_augment (G T₁ T₂ : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel T₁.Adj] [DecidableRel T₂.Adj]
    (hT₁G : T₁ ≤ G) (hT₂G : T₂ ≤ G) (hT₁a : T₁.IsAcyclic) (hT₂a : T₂.IsAcyclic)
    (hdisj : Disjoint T₁.edgeSet T₂.edgeSet)
    (hex : ∃ P : List (Sym2 V), NwtAugPath G T₁ T₂ P ∧
      ∃ h : P ≠ [], P.head h ∉ T₁.edgeSet ∧ P.head h ∉ T₂.edgeSet) :
    ∃ T₁' T₂' : SimpleGraph V, T₁' ≤ G ∧ T₂' ≤ G ∧ T₁'.IsAcyclic ∧ T₂'.IsAcyclic ∧
      Disjoint T₁'.edgeSet T₂'.edgeSet ∧
      ∀ [DecidableRel T₁'.Adj] [DecidableRel T₂'.Adj],
        T₁.edgeFinset.card + T₂.edgeFinset.card < T₁'.edgeFinset.card + T₂'.edgeFinset.card := by
  classical
  let Pset : Finset ℕ := (Finset.range (G.edgeFinset.card + 1)).filter (fun len =>
    ∃ P : List (Sym2 V), NwtAugPath G T₁ T₂ P ∧ P.length = len ∧
      ∃ h : P ≠ [], P.head h ∉ T₁.edgeSet ∧ P.head h ∉ T₂.edgeSet)
  have hPset_ne : Pset.Nonempty := by
    obtain ⟨P, hP_aug, hPne, h01, h02⟩ := hex
    obtain ⟨Q, hQ_aug, hQ_nod, _, _, hQne, hQhd⟩ := nwt_exists_nodup_augPath G T₁ T₂ P hP_aug
    have hQlen_le : Q.length ≤ G.edgeFinset.card := by
      rw [← List.toFinset_card_of_nodup hQ_nod]
      exact Finset.card_le_card (fun e he => hQ_aug.2.1 e (List.mem_toFinset.mp he))
    refine ⟨Q.length, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      Q, hQ_aug, rfl, hQne, hQhd ▸ h01, hQhd ▸ h02⟩⟩
  let mLen := Pset.min' hPset_ne
  have hmLen_mem := Finset.mem_filter.mp (Finset.min'_mem Pset hPset_ne)
  obtain ⟨P, hP_aug, hPlen, hPne, hP0_not1, hP0_not2⟩ := hmLen_mem.2
  have hPmin' : ∀ Q : List (Sym2 V), NwtAugPath G T₁ T₂ Q →
      (∃ hQ : Q ≠ [], Q.head hQ ∉ T₁.edgeSet ∧ Q.head hQ ∉ T₂.edgeSet) → P.length ≤ Q.length := by
    intro Q hQ hQstart
    by_contra hlt
    have hQlt : Q.length < G.edgeFinset.card + 1 := by
      have := Finset.mem_range.mp hmLen_mem.1; omega
    have hin : Q.length ∈ Pset := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hQlt, Q, hQ, rfl, hQstart⟩
    have := Finset.min'_le Pset Q.length hin
    change mLen ≤ Q.length at this
    omega
  have hP_nodup : P.Nodup := by
    by_contra hnot
    have hex_dup : ∃ i j : ℕ, ∃ (hij : i < j) (hj : j < P.length),
        P[i]'(lt_trans hij hj) = P[j]'hj := by
      by_contra hno; push Not at hno; apply hnot
      rw [List.nodup_iff_injective_getElem]
      intro ⟨i, hi⟩ ⟨j, hj⟩ heq
      by_contra hne
      have : i < j ∨ j < i := by have : i ≠ j := fun h => hne (Fin.ext h); omega
      rcases this with hlt | hlt
      · exact hno i j hlt hj heq
      · exact hno j i hlt hi heq.symm
    obtain ⟨i, j, hij, hj, hdup⟩ := hex_dup
    let P' := P.take (i + 1) ++ P.drop (j + 1)
    have hP'_ne : P' ≠ [] := by simp [P', hPne]
    have hP'_head : P'.head hP'_ne = P.head hPne := by
      rw [List.head_append_of_ne_nil (by simp [hPne]), List.head_eq_getElem_zero,
        List.head_eq_getElem_zero, List.getElem_take]
    have hP'_last : P'.getLast hP'_ne = P.getLast hPne := by
      by_cases hjlast : j + 1 = P.length
      · have hdrop0 : P.drop (j + 1) = [] := List.drop_eq_nil_iff.mpr (by omega)
        simp only [P', hdrop0, List.append_nil, List.getLast_eq_getElem]
        have hlen_t : (P.take (i + 1)).length = i + 1 := by simp [Nat.min_eq_left (by omega : i + 1 ≤ P.length)]
        have h1 : (P.take (i + 1))[(P.take (i + 1)).length - 1]'(by omega) = P[i]'(by omega) := by
          simp only [List.getElem_take]; congr 1; omega
        rw [h1, hdup]; congr 1; omega
      · have hdrop_ne : P.drop (j + 1) ≠ [] := by intro h; have := List.drop_eq_nil_iff.mp h; omega
        rw [List.getLast_append_of_ne_nil _ hdrop_ne]
        simp only [List.getLast_eq_getElem, List.length_drop, List.getElem_drop]; congr 1; omega
    have hP'_aug : NwtAugPath G T₁ T₂ P' := by
      refine ⟨hP'_ne, ?_, ?_, hP'_ne, hP'_last ▸ hP_aug.2.2.2.choose_spec⟩
      · intro e he; simp only [P', List.mem_append] at he
        rcases he with h | h; exact hP_aug.2.1 e (List.mem_of_mem_take h); exact hP_aug.2.1 e (List.mem_of_mem_drop h)
      · intro k hk
        have hlen_t : (P.take (i + 1)).length = i + 1 := by simp [Nat.min_eq_left (by omega : i + 1 ≤ P.length)]
        rw [List.length_append, hlen_t, List.length_drop] at hk
        by_cases hk1 : k + 1 < i + 1
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          simp only [List.getElem_take]; exact hP_aug.2.2.1 k (by omega)
        · by_cases hk2 : i + 1 ≤ k
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            simp only [hlen_t, List.getElem_drop]
            have hsub : j + 1 + (k + 1 - (i + 1)) = (j + 1 + (k - (i + 1))) + 1 := by omega
            simp only [hsub]; exact hP_aug.2.2.1 (j + 1 + (k - (i + 1))) (by omega)
          · have hki : k = i := by omega
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simp only [hlen_t, List.getElem_take, List.getElem_drop, hki, Nat.sub_self, Nat.add_zero, hdup]
            exact hP_aug.2.2.1 j (by omega)
    have hle := hPmin' P' hP'_aug ⟨hP'_ne, hP'_head ▸ hP0_not1, hP'_head ▸ hP0_not2⟩
    simp only [P', List.length_append, List.length_take, List.length_drop,
      Nat.min_eq_left (by omega : i + 1 ≤ P.length)] at hle
    omega
  have hno_chord : ∀ i j : ℕ, (hj : j < P.length) → (hij : i + 1 < j) →
      ¬ NwtStep G T₁ T₂ (P[i]'(by omega)) (P[j]'hj) := by
    intro i j hj hij hst
    let P' := P.take (i + 1) ++ P.drop j
    have hP'_ne : P' ≠ [] := by simp [P', hPne]
    have hP'_head : P'.head hP'_ne = P.head hPne := by
      rw [List.head_append_of_ne_nil (by simp [hPne]), List.head_eq_getElem_zero,
        List.head_eq_getElem_zero, List.getElem_take]
    have hP'_last : P'.getLast hP'_ne = P.getLast hPne := by
      have hdrop_ne : P.drop j ≠ [] := by intro h; have := List.drop_eq_nil_iff.mp h; omega
      rw [List.getLast_append_of_ne_nil _ hdrop_ne]
      simp only [List.getLast_eq_getElem, List.length_drop, List.getElem_drop]; congr 1; omega
    have hP'_aug : NwtAugPath G T₁ T₂ P' := by
      refine ⟨hP'_ne, ?_, ?_, hP'_ne, hP'_last ▸ hP_aug.2.2.2.choose_spec⟩
      · intro e he; simp only [P', List.mem_append] at he
        rcases he with h | h; exact hP_aug.2.1 e (List.mem_of_mem_take h); exact hP_aug.2.1 e (List.mem_of_mem_drop h)
      · intro k hk
        have hlen_t : (P.take (i + 1)).length = i + 1 := by simp [Nat.min_eq_left (by omega : i + 1 ≤ P.length)]
        rw [List.length_append, hlen_t, List.length_drop] at hk
        by_cases hk1 : k + 1 < i + 1
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          simp only [List.getElem_take]; exact hP_aug.2.2.1 k (by omega)
        · by_cases hk2 : i + 1 ≤ k
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            simp only [hlen_t, List.getElem_drop]
            have hsub : j + (k + 1 - (i + 1)) = (j + (k - (i + 1))) + 1 := by omega
            simp only [hsub]; exact hP_aug.2.2.1 (j + (k - (i + 1))) (by omega)
          · have hki : k = i := by omega
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simp only [hlen_t, List.getElem_take, List.getElem_drop, hki, Nat.sub_self, Nat.add_zero]; exact hst
    have hle := hPmin' P' hP'_aug ⟨hP'_ne, hP'_head ▸ hP0_not1, hP'_head ▸ hP0_not2⟩
    simp only [P', List.length_append, List.length_take, List.length_drop,
      Nat.min_eq_left (by omega : i + 1 ≤ P.length)] at hle
    omega
  set m := P.length
  have hm_pos : 0 < m := List.length_pos_of_ne_nil hPne
  let L1 : List (Fin (m - 1)) := (List.finRange (m - 1)).filter
    (fun i => decide (P[i.1 + 1]'(by omega) ∈ T₁.edgeSet))
  let L2 : List (Fin (m - 1)) := (List.finRange (m - 1)).filter
    (fun i => decide (P[i.1 + 1]'(by omega) ∈ T₂.edgeSet))
  have hL1_nodup : L1.Nodup := (List.nodup_finRange (m - 1)).filter _
  have hL2_nodup : L2.Nodup := (List.nodup_finRange (m - 1)).filter _
  have hL1_sorted : L1.Pairwise (fun x y : Fin (m - 1) => x.1 < y.1) := by
    have hfr : (List.finRange (m - 1)).Pairwise (fun x y : Fin (m - 1) => x.1 < y.1) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hlt; simp [hlt]
    exact hfr.filter _
  have hL2_sorted : L2.Pairwise (fun x y : Fin (m - 1) => x.1 < y.1) := by
    have hfr : (List.finRange (m - 1)).Pairwise (fun x y : Fin (m - 1) => x.1 < y.1) := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hlt; simp [hlt]
    exact hfr.filter _
  let a1 : Fin L1.length → Sym2 V := fun k => P[(L1[k.1]).1]'(by have := (L1[k.1]).2; omega)
  let b1 : Fin L1.length → Sym2 V := fun k => P[(L1[k.1]).1 + 1]'(by have := (L1[k.1]).2; omega)
  let a2 : Fin L2.length → Sym2 V := fun k => P[(L2[k.1]).1]'(by have := (L2[k.1]).2; omega)
  let b2 : Fin L2.length → Sym2 V := fun k => P[(L2[k.1]).1 + 1]'(by have := (L2[k.1]).2; omega)
  have ha1_not_diag : ∀ k : Fin L1.length, ¬ (a1 k).IsDiag := fun k =>
    G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hP_aug.2.1 _ (List.getElem_mem _)))
  have ha2_not_diag : ∀ k : Fin L2.length, ¬ (a2 k).IsDiag := fun k =>
    G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (hP_aug.2.1 _ (List.getElem_mem _)))
  have hb1_in1 : ∀ k : Fin L1.length, b1 k ∈ T₁.edgeSet := fun k => by
    have hmem := List.getElem_mem k.2
    rw [List.mem_filter] at hmem
    simpa [b1] using hmem.2
  have hb2_in2 : ∀ k : Fin L2.length, b2 k ∈ T₂.edgeSet := fun k => by
    have hmem := List.getElem_mem k.2
    rw [List.mem_filter] at hmem
    simpa [b2] using hmem.2
  have hfund1 : ∀ k : Fin L1.length, OnFundPath T₁ (a1 k) (b1 k) ∧ a1 k ∉ T₁.edgeSet := by
    intro k
    have hst := hP_aug.2.2.1 (L1[k.1]).1 (by have := (L1[k.1]).2; omega)
    rcases hst.2.2 with ⟨hn1, _, hfp⟩ | ⟨_, h2, _⟩
    · exact ⟨hfp, hn1⟩
    · exact absurd (hb1_in1 k) (Set.disjoint_right.mp hdisj h2)
  have hfund2 : ∀ k : Fin L2.length, OnFundPath T₂ (a2 k) (b2 k) ∧ a2 k ∉ T₂.edgeSet := by
    intro k
    have hst := hP_aug.2.2.1 (L2[k.1]).1 (by have := (L2[k.1]).2; omega)
    rcases hst.2.2 with ⟨_, h1, _⟩ | ⟨hn2, _, hfp⟩
    · exact absurd (hb2_in2 k) (Set.disjoint_left.mp hdisj h1)
    · exact ⟨hfp, hn2⟩
  have hchord1 : ∀ j l : Fin L1.length, j.1 < l.1 → ¬ OnFundPath T₁ (a1 j) (b1 l) := by
    intro j l hjl hfp
    have hlt_idx : (L1[j.1]).1 < (L1[l.1]).1 :=
      List.pairwise_iff_getElem.mp hL1_sorted j.1 l.1 j.2 l.2 hjl
    apply hno_chord (L1[j.1]).1 ((L1[l.1]).1 + 1) (by have := (L1[l.1]).2; omega) (by omega)
    exact ⟨hP_aug.2.1 _ (List.getElem_mem _), hP_aug.2.1 _ (List.getElem_mem _),
      Or.inl ⟨(hfund1 j).2, hb1_in1 l, hfp⟩⟩
  have hchord2 : ∀ j l : Fin L2.length, j.1 < l.1 → ¬ OnFundPath T₂ (a2 j) (b2 l) := by
    intro j l hjl hfp
    have hlt_idx : (L2[j.1]).1 < (L2[l.1]).1 :=
      List.pairwise_iff_getElem.mp hL2_sorted j.1 l.1 j.2 l.2 hjl
    apply hno_chord (L2[j.1]).1 ((L2[l.1]).1 + 1) (by have := (L2[l.1]).2; omega) (by omega)
    exact ⟨hP_aug.2.1 _ (List.getElem_mem _), hP_aug.2.1 _ (List.getElem_mem _),
      Or.inr ⟨(hfund2 j).2, hb2_in2 l, hfp⟩⟩
  obtain ⟨hT₁m_acyc, hT₁m_reach⟩ := acyclic_chordless_swap hT₁a a1 b1 ha1_not_diag (fun k => (hfund1 k).1) hchord1
  obtain ⟨hT₂m_acyc, hT₂m_reach⟩ := acyclic_chordless_swap hT₂a a2 b2 ha2_not_diag (fun k => (hfund2 k).1) hchord2
  set T₁m := (T₁.deleteEdges (Set.range b1)) ⊔ SimpleGraph.fromEdgeSet (Set.range a1)
  set T₂m := (T₂.deleteEdges (Set.range b2)) ⊔ SimpleGraph.fromEdgeSet (Set.range a2)
  set eLast := P.getLast hPne
  have heLast_tgt : NwtTarget G T₁ T₂ eLast := hP_aug.2.2.2.choose_spec
  have heLast_G : eLast ∈ G.edgeFinset := heLast_tgt.1
  obtain ⟨uL, vL, heLast_eq⟩ := sym2_exists_mk eLast
  have huLvL_ne : uL ≠ vL := by
    intro h; subst h; exact G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp heLast_G) (heLast_eq ▸ Sym2.mk_isDiag_iff.mpr rfl)
  have hT₁m_edges : T₁m.edgeSet = (T₁.edgeSet \ Set.range b1) ∪ Set.range a1 := by
    ext e
    simp only [T₁m, edgeSet_sup, edgeSet_deleteEdges, edgeSet_fromEdgeSet, Set.mem_union,
      Set.mem_sdiff, Set.mem_range]
    constructor
    · rintro (h | ⟨⟨k, rfl⟩, _⟩)
      · exact Or.inl h
      · exact Or.inr ⟨k, rfl⟩
    · rintro (h | ⟨k, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨k, rfl⟩, ha1_not_diag k⟩
  have hT₂m_edges : T₂m.edgeSet = (T₂.edgeSet \ Set.range b2) ∪ Set.range a2 := by
    ext e
    simp only [T₂m, edgeSet_sup, edgeSet_deleteEdges, edgeSet_fromEdgeSet, Set.mem_union,
      Set.mem_sdiff, Set.mem_range]
    constructor
    · rintro (h | ⟨⟨k, rfl⟩, _⟩)
      · exact Or.inl h
      · exact Or.inr ⟨k, rfl⟩
    · rintro (h | ⟨k, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨⟨k, rfl⟩, ha2_not_diag k⟩
  have ha1_not_T₂m : ∀ k : Fin L1.length, a1 k ∉ T₂m.edgeSet := by
    intro k hm
    rw [hT₂m_edges] at hm
    set i := (L1[k.1]).1
    have hi_lt : i + 1 < m := by have := (L1[k.1]).2; omega
    rcases hm with ⟨hin2, hnotb2⟩ | ⟨l, hl⟩
    · by_cases hi0 : i = 0
      · have h0 : a1 k = P.head hPne := by simp [a1, i, hi0, List.head_eq_getElem_zero]
        exact hP0_not2 (h0 ▸ hin2)
      · have hmemL2 : (⟨i - 1, by omega⟩ : Fin (m - 1)) ∈ L2 := by
          simp only [L2, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          have hsub : i - 1 + 1 = i := by omega
          simpa [hsub] using hin2
        obtain ⟨l, hl_lt, hl_eq⟩ := List.getElem_of_mem hmemL2
        apply hnotb2
        refine ⟨⟨l, hl_lt⟩, ?_⟩
        simp only [b2, hl_eq, a1, i]
        congr 1; omega
    · have hidx_eq : (L2[l.1]).1 = (L1[k.1]).1 := (List.Nodup.getElem_inj_iff hP_nodup).mp hl
      have hb_eq : b2 l = b1 k := by simp only [b2, b1, hidx_eq]
      exact Set.disjoint_left.mp hdisj (hb1_in1 k) (hb_eq ▸ hb2_in2 l)
  have hT₁m_T₂m_disj : Disjoint T₁m.edgeSet T₂m.edgeSet := by
    rw [Set.disjoint_left]
    intro e he1 he2
    rw [hT₁m_edges] at he1
    rcases he1 with ⟨heT1, hnotb1⟩ | ⟨k, rfl⟩
    · rw [hT₂m_edges] at he2
      rcases he2 with ⟨heT2, _⟩ | ⟨l, rfl⟩
      · exact Set.disjoint_left.mp hdisj heT1 heT2
      · set j := (L2[l.1]).1
        have hj_pos : 0 < j := by
          by_contra h0; have : j = 0 := by omega
          have hhd : a2 l = P.head hPne := by simp [a2, j, this, List.head_eq_getElem_zero]
          exact hP0_not1 (hhd ▸ heT1)
        have hmemL1 : (⟨j - 1, by have := (L2[l.1]).2; omega⟩ : Fin (m - 1)) ∈ L1 := by
          simp only [L1, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          have hsub : j - 1 + 1 = j := by omega
          simpa [hsub] using heT1
        obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hmemL1
        apply hnotb1
        refine ⟨⟨k, hk_lt⟩, ?_⟩
        simp only [b1, hk_eq, a2, j]; congr 1; omega
    · exact ha1_not_T₂m k he2
  have hcard_T₁m : T₁m.edgeFinset.card = T₁.edgeFinset.card :=
    nwt_swap_card_eq T₁ T₁m a1 b1
      (fun j l h => Fin.ext ((List.Nodup.getElem_inj_iff hL1_nodup).mp
        (Fin.ext ((List.Nodup.getElem_inj_iff hP_nodup).mp h))))
      (fun j l h => Fin.ext ((List.Nodup.getElem_inj_iff hL1_nodup).mp
        (Fin.ext (by have := (List.Nodup.getElem_inj_iff hP_nodup).mp h; omega))))
      hb1_in1 (fun k => (hfund1 k).2) hT₁m_edges
  have hcard_T₂m : T₂m.edgeFinset.card = T₂.edgeFinset.card :=
    nwt_swap_card_eq T₂ T₂m a2 b2
      (fun j l h => Fin.ext ((List.Nodup.getElem_inj_iff hL2_nodup).mp
        (Fin.ext ((List.Nodup.getElem_inj_iff hP_nodup).mp h))))
      (fun j l h => Fin.ext ((List.Nodup.getElem_inj_iff hL2_nodup).mp
        (Fin.ext (by have := (List.Nodup.getElem_inj_iff hP_nodup).mp h; omega))))
      hb2_in2 (fun k => (hfund2 k).2) hT₂m_edges
  have heLast_get : eLast = P[m - 1]'(by omega) := List.getLast_eq_getElem hPne
  have heLast_not_T₁m : eLast ∉ T₁m.edgeSet := by
    rw [hT₁m_edges]
    rintro (⟨h1, hnotb1⟩ | ⟨k, hk⟩)
    · have hm2 : 2 ≤ m := by
        by_contra hlt; have hm1 : m = 1 := by omega
        have : eLast = P.head hPne := by
          rw [heLast_get, List.head_eq_getElem_zero]; congr 1; omega
        exact hP0_not1 (this ▸ h1)
      have hmemL1 : (⟨m - 2, by omega⟩ : Fin (m - 1)) ∈ L1 := by
        simp only [L1, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        have hsub : m - 2 + 1 = m - 1 := by omega
        simpa [hsub, ← heLast_get] using h1
      obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hmemL1
      apply hnotb1; refine ⟨⟨k, hk_lt⟩, ?_⟩
      simp only [b1, hk_eq, heLast_get]; congr 1; omega
    · rw [heLast_get] at hk
      have := (List.Nodup.getElem_inj_iff hP_nodup).mp hk
      have := (L1[k.1]).2; omega
  have heLast_not_T₂m : eLast ∉ T₂m.edgeSet := by
    rw [hT₂m_edges]
    rintro (⟨h2, hnotb2⟩ | ⟨k, hk⟩)
    · have hm2 : 2 ≤ m := by
        by_contra hlt; have hm1 : m = 1 := by omega
        have : eLast = P.head hPne := by
          rw [heLast_get, List.head_eq_getElem_zero]; congr 1; omega
        exact hP0_not2 (this ▸ h2)
      have hmemL2 : (⟨m - 2, by omega⟩ : Fin (m - 1)) ∈ L2 := by
        simp only [L2, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        have hsub : m - 2 + 1 = m - 1 := by omega
        simpa [hsub, ← heLast_get] using h2
      obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hmemL2
      apply hnotb2; refine ⟨⟨k, hk_lt⟩, ?_⟩
      simp only [b2, hk_eq, heLast_get]; congr 1; omega
    · rw [heLast_get] at hk
      have := (List.Nodup.getElem_inj_iff hP_nodup).mp hk
      have := (L2[k.1]).2; omega
  have hT₁m_le_G : T₁m ≤ G := by
    refine sup_le ((deleteEdges_le _).trans hT₁G) ?_
    intro u v huv
    rw [fromEdgeSet_adj] at huv
    obtain ⟨⟨k, hk⟩, _⟩ := huv
    have hmem : a1 k ∈ G.edgeSet := mem_edgeFinset.mp (hP_aug.2.1 _ (List.getElem_mem _))
    rwa [hk] at hmem
  have hT₂m_le_G : T₂m ≤ G := by
    refine sup_le ((deleteEdges_le _).trans hT₂G) ?_
    intro u v huv
    rw [fromEdgeSet_adj] at huv
    obtain ⟨⟨k, hk⟩, _⟩ := huv
    have hmem : a2 k ∈ G.edgeSet := mem_edgeFinset.mp (hP_aug.2.1 _ (List.getElem_mem _))
    rwa [hk] at hmem
  rcases heLast_tgt.2 with hx1 | hx2
  · let T₁' := T₁m ⊔ SimpleGraph.fromEdgeSet {s(uL, vL)}
    have hnot_r : ¬ T₁m.Reachable uL vL := fun h => hx1 uL vL heLast_eq (hT₁m_reach uL vL h)
    have hT₁'_acyc : T₁'.IsAcyclic := hT₁m_acyc.sup_edge_of_not_reachable hnot_r
    have hT₁'_le : T₁' ≤ G := by
      refine sup_le hT₁m_le_G (fun u v huv => ?_)
      rw [fromEdgeSet_adj, Set.mem_singleton_iff] at huv
      have hmem : eLast ∈ G.edgeSet := mem_edgeFinset.mp heLast_G
      rwa [heLast_eq, ← huv.1] at hmem
    have hdisj' : Disjoint T₁'.edgeSet T₂m.edgeSet := by
      rw [Set.disjoint_left]; intro e he1 he2
      simp only [T₁', edgeSet_sup, edgeSet_fromEdgeSet, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at he1
      rcases he1 with h | ⟨rfl, _⟩
      · exact Set.disjoint_left.mp hT₁m_T₂m_disj h he2
      · exact heLast_not_T₂m (heLast_eq ▸ he2)
    refine ⟨T₁', T₂m, hT₁'_le, hT₂m_le_G, hT₁'_acyc, hT₂m_acyc, hdisj', ?_⟩
    intro inst1 inst2
    have hcard' : ∀ (i : Fintype T₁'.edgeSet), (@edgeFinset V T₁' i).card = T₁.edgeFinset.card + 1 := by
      intro i
      refine (congrArg Finset.card (?_ : @edgeFinset V T₁' i = insert eLast T₁m.edgeFinset)).trans ?_
      · ext e
        simp only [T₁', mem_edgeFinset, edgeSet_sup, edgeSet_fromEdgeSet, Set.mem_union,
          Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_insert, heLast_eq]
        constructor
        · rintro (h | ⟨rfl, _⟩); exact Or.inr h; exact Or.inl rfl
        · rintro (rfl | h); exact Or.inr ⟨rfl, Sym2.mk_isDiag_iff.not.mpr huLvL_ne⟩; exact Or.inl h
      · rw [Finset.card_insert_of_notMem (by rwa [mem_edgeFinset])]
        exact congrArg (· + 1) ((congrArg Finset.card (by ext e; simp only [mem_edgeFinset])).trans hcard_T₁m)
    have hcard2_eq : ∀ (i : Fintype T₂m.edgeSet), (@edgeFinset V T₂m i).card = T₂.edgeFinset.card := fun i =>
      (congrArg Finset.card (by ext e; simp only [mem_edgeFinset])).trans hcard_T₂m
    rw [hcard', hcard2_eq]; omega
  · let T₂' := T₂m ⊔ SimpleGraph.fromEdgeSet {s(uL, vL)}
    have hnot_r : ¬ T₂m.Reachable uL vL := fun h => hx2 uL vL heLast_eq (hT₂m_reach uL vL h)
    have hT₂'_acyc : T₂'.IsAcyclic := hT₂m_acyc.sup_edge_of_not_reachable hnot_r
    have hT₂'_le : T₂' ≤ G := by
      refine sup_le hT₂m_le_G (fun u v huv => ?_)
      rw [fromEdgeSet_adj, Set.mem_singleton_iff] at huv
      have hmem : eLast ∈ G.edgeSet := mem_edgeFinset.mp heLast_G
      rwa [heLast_eq, ← huv.1] at hmem
    have hdisj' : Disjoint T₁m.edgeSet T₂'.edgeSet := by
      rw [Set.disjoint_left]; intro e he1 he2
      simp only [T₂', edgeSet_sup, edgeSet_fromEdgeSet, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff] at he2
      rcases he2 with h | ⟨rfl, _⟩
      · exact Set.disjoint_left.mp hT₁m_T₂m_disj he1 h
      · exact heLast_not_T₁m (heLast_eq ▸ he1)
    refine ⟨T₁m, T₂', hT₁m_le_G, hT₂'_le, hT₁m_acyc, hT₂'_acyc, hdisj', ?_⟩
    intro inst1 inst2
    have hcard' : ∀ (i : Fintype T₂'.edgeSet), (@edgeFinset V T₂' i).card = T₂.edgeFinset.card + 1 := by
      intro i
      refine (congrArg Finset.card (?_ : @edgeFinset V T₂' i = insert eLast T₂m.edgeFinset)).trans ?_
      · ext e
        simp only [T₂', mem_edgeFinset, edgeSet_sup, edgeSet_fromEdgeSet, Set.mem_union,
          Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_insert, heLast_eq]
        constructor
        · rintro (h | ⟨rfl, _⟩); exact Or.inr h; exact Or.inl rfl
        · rintro (rfl | h); exact Or.inr ⟨rfl, Sym2.mk_isDiag_iff.not.mpr huLvL_ne⟩; exact Or.inl h
      · rw [Finset.card_insert_of_notMem (by rwa [mem_edgeFinset])]
        exact congrArg (· + 1) ((congrArg Finset.card (by ext e; simp only [mem_edgeFinset])).trans hcard_T₂m)
    have hcard1_eq : ∀ (i : Fintype T₁m.edgeSet), (@edgeFinset V T₁m i).card = T₁.edgeFinset.card := fun i =>
      (congrArg Finset.card (by ext e; simp only [mem_edgeFinset])).trans hcard_T₁m
    rw [hcard', hcard1_eq]; omega

/-- Internal helper (Case 2 of Nash-Williams–Tutte): if `|E(T₁)| + |E(T₂)| < 2(|V|-1)` and no
unused edge admits an augmenting path, then `G` fails `4`-edge-cut-connectivity. -/
private theorem nwt_case2_contradiction [Nonempty V]
    (G T₁ T₂ : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel T₁.Adj] [DecidableRel T₂.Adj]
    (h4 : IsKEdgeCutConnected G 4)
    (hT₁G : T₁ ≤ G) (hT₂G : T₂ ≤ G) (hT₁a : T₁.IsAcyclic) (hT₂a : T₂.IsAcyclic)
    (hlt_full : T₁.edgeFinset.card + T₂.edgeFinset.card < 2 * (Fintype.card V - 1))
    (hno_aug : ∀ e₀ ∈ G.edgeFinset, e₀ ∉ T₁.edgeSet → e₀ ∉ T₂.edgeSet →
      ¬ ∃ P, NwtAugPath G T₁ T₂ P ∧ ∃ h : P ≠ [], P.head h = e₀) : False := by
  classical
  let R : Finset (Sym2 V) := G.edgeFinset.filter
    (fun e => ∃ P, NwtAugPath G T₁ T₂ P ∧ ∃ h : P ≠ [], P.head h = e)
  have hR_sub : R ⊆ T₁.edgeFinset ∪ T₂.edgeFinset := by
    intro e heR
    have heG : e ∈ G.edgeFinset := (Finset.mem_filter.mp heR).1
    by_contra hnot
    rw [Finset.mem_union, mem_edgeFinset, mem_edgeFinset, not_or] at hnot
    exact hno_aug e heG hnot.1 hnot.2 (Finset.mem_filter.mp heR).2
  let T₁S := T₁.deleteEdges (R : Set (Sym2 V))
  let T₂S := T₂.deleteEdges (R : Set (Sym2 V))
  have hS_reach1 : ∀ u v : V, G.Adj u v → s(u, v) ∉ R → T₁S.Reachable u v := by
    intro u v huv hnotR
    have heG : s(u, v) ∈ G.edgeFinset := mem_edgeFinset.mpr huv
    have hreach1 : T₁.Reachable u v := by
      by_contra hnr
      apply hnotR
      refine Finset.mem_filter.mpr ⟨heG, [s(u, v)], ?_, by simp, rfl⟩
      refine ⟨by simp, fun e he => by rw [List.mem_singleton.mp he]; exact heG,
        fun _ hi => by simp at hi, by simp, heG, Or.inl ?_⟩
      intro a b heq
      simp only [List.getLast_singleton, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnr
      · exact fun h => hnr h.symm
    by_cases hin1 : s(u, v) ∈ T₁.edgeSet
    · exact SimpleGraph.Adj.reachable (deleteEdges_adj.mpr ⟨hin1, hnotR⟩)
    · refine reachable_deleteEdges_of_not_onFundPath hT₁a hreach1 (fun f hfR hfp => ?_)
      apply hnotR
      obtain ⟨P, hP_aug, hPne, hPhd⟩ := (Finset.mem_filter.mp hfR).2
      have hst : NwtStep G T₁ T₂ s(u, v) f := ⟨heG, (Finset.mem_filter.mp hfR).1,
        Or.inl ⟨hin1, hfp.1, hfp⟩⟩
      refine Finset.mem_filter.mpr ⟨heG, s(u, v) :: P, ?_, by simp, rfl⟩
      refine ⟨by simp, ?_, ?_, by simp, ?_⟩
      · intro e he; rw [List.mem_cons] at he
        rcases he with rfl | he; exact heG; exact hP_aug.2.1 e he
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, ← List.head_eq_getElem_zero hPne, hPhd]
          exact hst
        | succ j =>
          simp only [List.getElem_cons_succ]
          exact hP_aug.2.2.1 j (by simpa using hi)
      · simpa [List.getLast_cons hPne] using hP_aug.2.2.2.choose_spec
  have hS_reach2 : ∀ u v : V, G.Adj u v → s(u, v) ∉ R → T₂S.Reachable u v := by
    intro u v huv hnotR
    have heG : s(u, v) ∈ G.edgeFinset := mem_edgeFinset.mpr huv
    have hreach2 : T₂.Reachable u v := by
      by_contra hnr
      apply hnotR
      refine Finset.mem_filter.mpr ⟨heG, [s(u, v)], ?_, by simp, rfl⟩
      refine ⟨by simp, fun e he => by rw [List.mem_singleton.mp he]; exact heG,
        fun _ hi => by simp at hi, by simp, heG, Or.inr ?_⟩
      intro a b heq
      simp only [List.getLast_singleton, Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hnr
      · exact fun h => hnr h.symm
    by_cases hin2 : s(u, v) ∈ T₂.edgeSet
    · exact SimpleGraph.Adj.reachable (deleteEdges_adj.mpr ⟨hin2, hnotR⟩)
    · refine reachable_deleteEdges_of_not_onFundPath hT₂a hreach2 (fun f hfR hfp => ?_)
      apply hnotR
      obtain ⟨P, hP_aug, hPne, hPhd⟩ := (Finset.mem_filter.mp hfR).2
      have hst : NwtStep G T₁ T₂ s(u, v) f := ⟨heG, (Finset.mem_filter.mp hfR).1,
        Or.inr ⟨hin2, hfp.1, hfp⟩⟩
      refine Finset.mem_filter.mpr ⟨heG, s(u, v) :: P, ?_, by simp, rfl⟩
      refine ⟨by simp, ?_, ?_, by simp, ?_⟩
      · intro e he; rw [List.mem_cons] at he
        rcases he with rfl | he; exact heG; exact hP_aug.2.1 e he
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, List.getElem_cons_succ, ← List.head_eq_getElem_zero hPne, hPhd]
          exact hst
        | succ j =>
          simp only [List.getElem_cons_succ]
          exact hP_aug.2.2.1 j (by simpa using hi)
      · simpa [List.getLast_cons hPne] using hP_aug.2.2.2.choose_spec
  have hreach_eq : ∀ u v : V, T₁S.Reachable u v ↔ T₂S.Reachable u v := by
    intro u v
    constructor
    · intro ⟨p⟩; induction p with
      | nil => exact Reachable.refl _
      | @cons a b c hab _ ihp =>
        rw [deleteEdges_adj] at hab
        exact (hS_reach2 a b (hT₁G hab.1) hab.2).trans ihp
    · intro ⟨p⟩; induction p with
      | nil => exact Reachable.refl _
      | @cons a b c hab _ ihp =>
        rw [deleteEdges_adj] at hab
        exact (hS_reach1 a b (hT₂G hab.1) hab.2).trans ihp
  have : Finite T₁S.ConnectedComponent := Finite.of_surjective T₁S.connectedComponentMk (fun c => c.exists_rep)
  have : Finite T₂S.ConnectedComponent := Finite.of_surjective T₂S.connectedComponentMk (fun c => c.exists_rep)
  let _ : Fintype T₁S.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype T₂S.ConnectedComponent := Fintype.ofFinite _
  have hcomp_eq : Fintype.card T₁S.ConnectedComponent = Fintype.card T₂S.ConnectedComponent := by
    refine Fintype.card_congr
      { toFun := ConnectedComponent.lift (fun v => T₂S.connectedComponentMk v)
          (fun _ _ h _ => ConnectedComponent.eq.mpr ((hreach_eq _ _).mp h.reachable))
        invFun := ConnectedComponent.lift (fun v => T₁S.connectedComponentMk v)
          (fun _ _ h _ => ConnectedComponent.eq.mpr ((hreach_eq _ _).mpr h.reachable))
        left_inv := fun c => ConnectedComponent.ind (fun _ => rfl) c
        right_inv := fun c => ConnectedComponent.ind (fun _ => rfl) c }
  set r := Fintype.card T₁S.ConnectedComponent
  have hT₁S_card : T₁S.edgeFinset.card + r = Fintype.card V := by
    simpa [r, Nat.card_eq_fintype_card] using card_edgeFinset_acyclic_eq T₁S (hT₁a.anti (deleteEdges_le _))
  have hT₂S_card : T₂S.edgeFinset.card + Fintype.card T₂S.ConnectedComponent = Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using card_edgeFinset_acyclic_eq T₂S (hT₂a.anti (deleteEdges_le _))
  rw [← hcomp_eq] at hT₂S_card
  have hr_ge2 : 2 ≤ r := by
    have h1 : T₁S.edgeFinset.card ≤ T₁.edgeFinset.card :=
      Finset.card_le_card (fun e he => mem_edgeFinset.mpr (edgeSet_mono (deleteEdges_le _) (mem_edgeFinset.mp he)))
    have h2 : T₂S.edgeFinset.card ≤ T₂.edgeFinset.card :=
      Finset.card_le_card (fun e he => mem_edgeFinset.mpr (edgeSet_mono (deleteEdges_le _) (mem_edgeFinset.mp he)))
    have hr_pos : 1 ≤ r := by
      obtain ⟨v₀⟩ := ‹Nonempty V›
      exact Fintype.card_pos_iff.mpr ⟨T₁S.connectedComponentMk v₀⟩
    omega
  have hR_le : R.card ≤ 2 * r - 3 := by
    have h1 : T₁S.edgeFinset.card + (T₁.edgeFinset ∩ R).card = T₁.edgeFinset.card := by
      have heq : T₁S.edgeFinset = T₁.edgeFinset \ R := by
        ext e; simp [T₁S, mem_edgeFinset]
      rw [heq]
      exact Finset.card_sdiff_add_card_inter T₁.edgeFinset R
    have h2 : T₂S.edgeFinset.card + (T₂.edgeFinset ∩ R).card = T₂.edgeFinset.card := by
      have heq : T₂S.edgeFinset = T₂.edgeFinset \ R := by
        ext e; simp [T₂S, mem_edgeFinset]
      rw [heq]
      exact Finset.card_sdiff_add_card_inter T₂.edgeFinset R
    have hR_split : R.card ≤ (T₁.edgeFinset ∩ R).card + (T₂.edgeFinset ∩ R).card := by
      have hsub : R ⊆ (T₁.edgeFinset ∩ R) ∪ (T₂.edgeFinset ∩ R) := by
        intro e he
        have hu := hR_sub he
        rw [Finset.mem_union] at hu ⊢
        rcases hu with h | h; exact Or.inl (Finset.mem_inter.mpr ⟨h, he⟩); exact Or.inr (Finset.mem_inter.mpr ⟨h, he⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  let part (c : T₁S.ConnectedComponent) : Finset V :=
    Finset.univ.filter (fun v : V => T₁S.connectedComponentMk v = c)
  have hpart_cut : ∀ c : T₁S.ConnectedComponent, 4 ≤ (edgeBoundary G (part c)).card := by
    intro c
    apply h4 (part c)
    · obtain ⟨v, hv⟩ := c.nonempty_supp
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    · intro huniv
      have hsub : Subsingleton T₁S.ConnectedComponent := by
        refine ⟨fun c₁ c₂ => ?_⟩
        obtain ⟨v₁, hv₁⟩ := c₁.nonempty_supp
        obtain ⟨v₂, hv₂⟩ := c₂.nonempty_supp
        have h1 := (Finset.mem_filter.mp (huniv.symm ▸ Finset.mem_univ v₁)).2
        have h2 := (Finset.mem_filter.mp (huniv.symm ▸ Finset.mem_univ v₂)).2
        exact hv₁.symm.trans (h1.trans (h2.symm.trans hv₂))
      have := Fintype.card_le_one_iff_subsingleton.mpr hsub
      omega
  have hsum_ge : 4 * r ≤ ∑ c : T₁S.ConnectedComponent, (edgeBoundary G (part c)).card := by
    calc 4 * r = ∑ _c : T₁S.ConnectedComponent, 4 := by simp [r, mul_comm]
      _ ≤ ∑ c : T₁S.ConnectedComponent, (edgeBoundary G (part c)).card :=
          Finset.sum_le_sum (fun c _ => hpart_cut c)
  have hbd_sub_R : ∀ c : T₁S.ConnectedComponent, edgeBoundary G (part c) ⊆ R := by
    intro c e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeBoundary_mk] at he
      by_contra hnotR
      have hreach := hS_reach1 u v he.1 hnotR
      have hsame : T₁S.connectedComponentMk u = T₁S.connectedComponentMk v :=
        ConnectedComponent.eq.mpr hreach
      simp only [part, Finset.mem_filter, Finset.mem_univ, true_and] at he
      rcases he.2 with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · exact hv (hsame.symm.trans hu)
      · exact hu (hsame.trans hv)
  have hsum_le : ∑ c : T₁S.ConnectedComponent, (edgeBoundary G (part c)).card ≤ 2 * R.card := by
    have hrew : ∑ c : T₁S.ConnectedComponent, (edgeBoundary G (part c)).card =
        ∑ e ∈ R, (Finset.univ.filter (fun c : T₁S.ConnectedComponent => e ∈ edgeBoundary G (part c))).card := by
      have h1 : ∀ c : T₁S.ConnectedComponent, (edgeBoundary G (part c)).card =
          ∑ e ∈ R, if e ∈ edgeBoundary G (part c) then 1 else 0 := by
        intro c
        rw [← Finset.card_filter]
        congr 1; ext e
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨hbd_sub_R c h, h⟩, fun h => h.2⟩
      rw [Finset.sum_congr rfl (fun c _ => h1 c), Finset.sum_comm]
      refine Finset.sum_congr rfl (fun e _ => by rw [Finset.card_filter])
    rw [hrew]
    have hle2 : ∀ e ∈ R,
        (Finset.univ.filter (fun c : T₁S.ConnectedComponent => e ∈ edgeBoundary G (part c))).card ≤ 2 := by
      intro e _
      induction e using Sym2.ind with
      | _ u v =>
        have hsub : Finset.univ.filter (fun c : T₁S.ConnectedComponent => s(u, v) ∈ edgeBoundary G (part c)) ⊆
            {T₁S.connectedComponentMk u, T₁S.connectedComponentMk v} := by
          intro c hc
          rw [Finset.mem_filter] at hc
          rw [mem_edgeBoundary_mk] at hc
          simp only [part, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          simp only [Finset.mem_insert, Finset.mem_singleton]
          rcases hc.2 with ⟨hu, _⟩ | ⟨hv, _⟩
          · exact Or.inl hu.symm
          · exact Or.inr hv.symm
        exact (Finset.card_le_card hsub).trans Finset.card_le_two
    calc ∑ e ∈ R, (Finset.univ.filter (fun c : T₁S.ConnectedComponent => e ∈ edgeBoundary G (part c))).card
        ≤ ∑ _e ∈ R, 2 := Finset.sum_le_sum hle2
      _ = 2 * R.card := by simp [mul_comm]
  omega

end NashWilliamsTutteAndJaeger

/-- **4-Edge-Cut-Connectivity Sufficient Corollary of Nash-Williams–Tutte Tree-Packing (`k = 2`, 1961):**
Every finite nonempty `4`-edge-cut-connected simple graph `G` contains two edge-disjoint spanning
trees `T₁, T₂ ≤ G` (a sufficient corollary of the full partition characterization, which also
covers graphs such as `K_4` with minimum edge cut `3`). -/
theorem exists_two_edge_disjoint_spanning_trees {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (h4 : IsKEdgeCutConnected G 4) :
    ∃ T₁ T₂ : SimpleGraph V, T₁ ≤ G ∧ T₂ ≤ G ∧ T₁.IsTree ∧ T₂.IsTree ∧
      Disjoint T₁.edgeSet T₂.edgeSet := by
  classical
  let validPair : SimpleGraph V × SimpleGraph V → Prop := fun p =>
    p.1 ≤ G ∧ p.2 ≤ G ∧ p.1.IsAcyclic ∧ p.2.IsAcyclic ∧ Disjoint p.1.edgeSet p.2.edgeSet
  let edgeSum : SimpleGraph V × SimpleGraph V → ℕ := fun p =>
    p.1.edgeFinset.card + p.2.edgeFinset.card
  let Mset : Finset ℕ := (Finset.range (2 * G.edgeFinset.card + 1)).filter
    (fun k => ∃ p : SimpleGraph V × SimpleGraph V, validPair p ∧ edgeSum p = k)
  have h0_mem : 0 ∈ Mset := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), (⊥, ⊥),
      ⟨bot_le, bot_le, isAcyclic_bot, isAcyclic_bot, by simp⟩, by simp [edgeSum]⟩
  let kMax := Mset.max' ⟨0, h0_mem⟩
  have hkMax_mem := Finset.mem_filter.mp (Finset.max'_mem Mset ⟨0, h0_mem⟩)
  obtain ⟨⟨T₁, T₂⟩, ⟨hT₁G, hT₂G, hT₁a, hT₂a, hdisj⟩, hsum_eq⟩ := hkMax_mem.2
  have hsum_eq' : T₁.edgeFinset.card + T₂.edgeFinset.card = kMax := hsum_eq
  have hmax : ∀ T₁' T₂' : SimpleGraph V, validPair (T₁', T₂') →
      T₁'.edgeFinset.card + T₂'.edgeFinset.card ≤ kMax := by
    intro T₁' T₂' hv
    have hle1 : T₁'.edgeFinset.card ≤ G.edgeFinset.card :=
      Finset.card_le_card (fun e he => mem_edgeFinset.mpr (edgeSet_mono hv.1 (mem_edgeFinset.mp he)))
    have hle2 : T₂'.edgeFinset.card ≤ G.edgeFinset.card :=
      Finset.card_le_card (fun e he => mem_edgeFinset.mpr (edgeSet_mono hv.2.1 (mem_edgeFinset.mp he)))
    exact Finset.le_max' Mset _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
      (by change T₁'.edgeFinset.card + T₂'.edgeFinset.card < 2 * G.edgeFinset.card + 1; omega), (T₁', T₂'), hv, rfl⟩)
  have : Finite T₁.ConnectedComponent := Finite.of_surjective T₁.connectedComponentMk (fun c => c.exists_rep)
  have : Finite T₂.ConnectedComponent := Finite.of_surjective T₂.connectedComponentMk (fun c => c.exists_rep)
  let _ : Fintype T₁.ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype T₂.ConnectedComponent := Fintype.ofFinite _
  have hc1 : T₁.edgeFinset.card + Fintype.card T₁.ConnectedComponent = Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using card_edgeFinset_acyclic_eq T₁ hT₁a
  have hc2 : T₂.edgeFinset.card + Fintype.card T₂.ConnectedComponent = Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using card_edgeFinset_acyclic_eq T₂ hT₂a
  have hcomp_pos1 : 1 ≤ Fintype.card T₁.ConnectedComponent := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact Fintype.card_pos_iff.mpr ⟨T₁.connectedComponentMk v₀⟩
  have hcomp_pos2 : 1 ≤ Fintype.card T₂.ConnectedComponent := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact Fintype.card_pos_iff.mpr ⟨T₂.connectedComponentMk v₀⟩
  have hfull : kMax = 2 * (Fintype.card V - 1) := by
    by_contra hne
    have hlt_full : T₁.edgeFinset.card + T₂.edgeFinset.card < 2 * (Fintype.card V - 1) := by omega
    by_cases hcase1 : ∃ e₀ ∈ G.edgeFinset, e₀ ∉ T₁.edgeSet ∧ e₀ ∉ T₂.edgeSet ∧
        ∃ P, NwtAugPath G T₁ T₂ P ∧ ∃ h : P ≠ [], P.head h = e₀
    · obtain ⟨e₀, _, h01, h02, P, hP, hPne, hPhd⟩ := hcase1
      obtain ⟨T₁', T₂', h1G, h2G, h1a, h2a, hd', hlt⟩ :=
        nwt_case1_augment G T₁ T₂ hT₁G hT₂G hT₁a hT₂a hdisj ⟨P, hP, hPne, hPhd ▸ h01, hPhd ▸ h02⟩
      have hle := hmax T₁' T₂' ⟨h1G, h2G, h1a, h2a, hd'⟩
      have hlt' := hlt
      omega
    · exact nwt_case2_contradiction G T₁ T₂ h4 hT₁G hT₂G hT₁a hT₂a hlt_full
        (fun e₀ heG h01 h02 hex => hcase1 ⟨e₀, heG, h01, h02, hex⟩)
  have h1_eq : Fintype.card T₁.ConnectedComponent = 1 := by omega
  have h2_eq : Fintype.card T₂.ConnectedComponent = 1 := by omega
  have hT₁_conn : T₁.Connected := by
    refine ⟨fun u v => ?_⟩
    have hsub := Fintype.card_le_one_iff_subsingleton.mp h1_eq.le
    exact ConnectedComponent.eq.mp (Subsingleton.elim (T₁.connectedComponentMk u) (T₁.connectedComponentMk v))
  have hT₂_conn : T₂.Connected := by
    refine ⟨fun u v => ?_⟩
    have hsub := Fintype.card_le_one_iff_subsingleton.mp h2_eq.le
    exact ConnectedComponent.eq.mp (Subsingleton.elim (T₂.connectedComponentMk u) (T₂.connectedComponentMk v))
  exact ⟨T₁, T₂, hT₁G, hT₂G, ⟨hT₁_conn, hT₁a⟩, ⟨hT₂_conn, hT₂a⟩, hdisj⟩

/-- **Jaeger's Parity-Forest Theorem (1979):**
Every finite simple graph `G` containing two edge-disjoint spanning trees `T₁, T₂ ≤ G` is
supereulerian! -/
theorem jaeger_supereulerian_of_two_spanning_trees {V : Type*} [Fintype V]
    {G T₁ T₂ : SimpleGraph V} (hT₁G : T₁ ≤ G) (hT₂G : T₂ ≤ G) (hT₁ : T₁.IsTree)
    (hT₂ : T₂.IsTree) (hdisj : Disjoint T₁.edgeSet T₂.edgeSet) : IsSupereulerian G := by
  classical
  let O : Finset V := Finset.univ.filter (fun v : V => Odd (T₁.degree v))
  -- By Handshaking on `T₁`, `O.card` is even!
  have hO_even : Even O.card := by
    have hhs := SimpleGraph.sum_degrees_eq_twice_card_edges (G := T₁)
    have hmod : (∑ v : V, T₁.degree v) % 2 = 0 := by rw [hhs]; omega
    have hsum_mod : (∑ v : V, T₁.degree v) % 2 = O.card % 2 := by
      have h1 : ∀ S : Finset V, (∑ v ∈ S, T₁.degree v) % 2 = (S.filter (fun v => Odd (T₁.degree v))).card % 2 := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.filter_insert]
          by_cases hodd : Odd (T₁.degree a)
          · simp only [hodd, ↓reduceIte, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
            obtain ⟨k, hk⟩ := hodd; omega
          · simp only [hodd, ↓reduceIte]
            have hev : Even (T₁.degree a) := Nat.not_odd_iff_even.mp hodd
            obtain ⟨k, hk⟩ := hev; omega
      exact h1 Finset.univ
    rw [hmod] at hsum_mod
    exact Nat.even_iff.mpr hsum_mod.symm
  -- For any edge `u ~ v` in `T₂`, define the `u`-side component `compSide u v` of `T₂ - {s(u, v)}`.
  let compSide (u v : V) : Finset V :=
    Finset.univ.filter (fun w : V => (T₂.deleteEdges {s(u, v)}).Reachable u w)
  -- Helper: in an acyclic graph `T₂`, deleting any edge `s(u, v)` disconnects `u` and `v`.
  have hnot_reach_del : ∀ {u v : V}, T₂.Adj u v → ¬ (T₂.deleteEdges {s(u, v)}).Reachable u v := by
    intro u v huv
    have hbr := isAcyclic_iff_forall_isBridge.mp hT₂.isAcyclic (e := s(u, v)) huv
    exact isBridge_iff.mp hbr
  -- For `T₂.Adj u v`, `compSide u v` and `compSide v u` partition `Finset.univ`!
  have hcomp_disj : ∀ {u v : V}, T₂.Adj u v → Disjoint (compSide u v) (compSide v u) := by
    intro u v huv
    rw [Finset.disjoint_left]
    intro w hwu hwv
    have h1 : (T₂.deleteEdges {s(u, v)}).Reachable u w := (Finset.mem_filter.mp hwu).2
    have h2 : (T₂.deleteEdges {s(u, v)}).Reachable v w := by
      simpa [Sym2.eq_swap] using (Finset.mem_filter.mp hwv).2
    exact hnot_reach_del huv (h1.trans h2.symm)
  have hcomp_union : ∀ {u v : V}, T₂.Adj u v → compSide u v ∪ compSide v u = Finset.univ := by
    intro u v huv
    ext w
    simp only [Finset.mem_union, compSide, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    obtain ⟨p, hp⟩ := (hT₂.connected u w).exists_isPath
    by_cases huse : s(u, v) ∈ p.edges
    · have hv_supp : v ∈ p.support := p.snd_mem_support_of_mem_edges huse
      let q := p.dropUntil v hv_supp
      have hq_avoid : ∀ e ∈ q.edges, e ∉ ({s(u, v)} : Set (Sym2 V)) := by
        intro e heq he_eq
        rw [Set.mem_singleton_iff] at he_eq; subst he_eq
        have hu_in_q : u ∈ q.support := q.fst_mem_support_of_mem_edges heq
        have hpsplit := Walk.take_spec p hv_supp
        have hsupp_nodup : p.support.Nodup := hp.support_nodup
        have hu_drop : u ∈ (p.takeUntil v hv_supp).support.dropLast := by
          have h1 : (p.takeUntil v hv_supp).support = (p.takeUntil v hv_supp).support.dropLast ++
              [(p.takeUntil v hv_supp).support.getLast (Walk.support_ne_nil _)] :=
            (List.dropLast_append_getLast _).symm
          have hu_in : u ∈ (p.takeUntil v hv_supp).support := Walk.start_mem_support _
          rw [h1, List.mem_append, List.mem_singleton, Walk.getLast_support] at hu_in
          exact hu_in.resolve_right huv.ne
        have hsupp_app : p.support = (p.takeUntil v hv_supp).support.dropLast ++ q.support := by
          have h := congrArg Walk.support hpsplit
          rw [Walk.support_append] at h
          have h1 : (p.takeUntil v hv_supp).support.dropLast ++ [v] = (p.takeUntil v hv_supp).support := by
            have h' := List.dropLast_append_getLast (Walk.support_ne_nil (p.takeUntil v hv_supp))
            rwa [Walk.getLast_support] at h'
          have h2 : v :: q.support.tail = q.support := by
            have h' := List.cons_head_tail (Walk.support_ne_nil q)
            rwa [Walk.head_support] at h'
          calc p.support
              = (p.takeUntil v hv_supp).support ++ q.support.tail := h.symm
            _ = ((p.takeUntil v hv_supp).support.dropLast ++ [v]) ++ q.support.tail :=
                  congrArg (· ++ q.support.tail) h1.symm
            _ = (p.takeUntil v hv_supp).support.dropLast ++ (v :: q.support.tail) := by
                  rw [List.append_assoc, List.singleton_append]
            _ = (p.takeUntil v hv_supp).support.dropLast ++ q.support := by rw [h2]
        rw [hsupp_app, List.nodup_append] at hsupp_nodup
        exact hsupp_nodup.2.2 u hu_drop u hu_in_q rfl
      right
      have : (T₂.deleteEdges {s(v, u)}).Reachable v w := by
        rw [Sym2.eq_swap]; exact ⟨q.toDeleteEdges {s(u, v)} hq_avoid⟩
      exact this
    · left
      exact ⟨p.toDeleteEdges {s(u, v)} (fun e he heq => huse ((Set.mem_singleton_iff.mp heq) ▸ he))⟩
  -- Because `O.card` is even, `Odd (compSide u v ∩ O).card ↔ Odd (compSide v u ∩ O).card`!
  have hodd_symm : ∀ {u v : V}, T₂.Adj u v →
      (Odd (compSide u v ∩ O).card ↔ Odd (compSide v u ∩ O).card) := by
    intro u v huv
    have hdisjO : Disjoint (compSide u v ∩ O) (compSide v u ∩ O) :=
      (hcomp_disj huv).mono Finset.inter_subset_left Finset.inter_subset_left
    have hunionO : (compSide u v ∩ O) ∪ (compSide v u ∩ O) = O := by
      rw [← Finset.union_inter_distrib_right, hcomp_union huv, Finset.univ_inter]
    have hsum : (compSide u v ∩ O).card + (compSide v u ∩ O).card = O.card := by
      rw [← Finset.card_union_of_disjoint hdisjO, hunionO]
    obtain ⟨m, hm⟩ := hO_even
    constructor <;> (rintro ⟨k, hk⟩; exact ⟨m - k - 1, by omega⟩)
  -- Define the parity-repairing forest `F' ≤ T₂`!
  let F' : SimpleGraph V :=
    { Adj := fun u v => T₂.Adj u v ∧ Odd (compSide u v ∩ O).card
      symm := ⟨fun _ _ ⟨huv, hodd⟩ => ⟨huv.symm, (hodd_symm huv).mp hodd⟩⟩
      loopless := ⟨fun v ⟨h, _⟩ => T₂.loopless.irrefl v h⟩ }
  -- Key property of `F'`: for EVERY `v : V`, `Odd (F'.degree v) ↔ Odd (T₁.degree v)`!
  have hF'_parity : ∀ v : V, Odd (F'.degree v) ↔ Odd (T₁.degree v) := by
    intro v
    -- The sets `compSide u v` for `u ∈ T₂.neighborFinset v` partition `Finset.univ.erase v`!
    have hpart_disj : Set.PairwiseDisjoint (T₂.neighborFinset v : Set V) (fun u => compSide u v) := by
      intro u₁ hu₁ u₂ hu₂ hne
      change Disjoint (compSide u₁ v) (compSide u₂ v)
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      have hvu₁ : T₂.Adj v u₁ := (mem_neighborFinset _ _ _).mp hu₁
      have hvu₂ : T₂.Adj v u₂ := (mem_neighborFinset _ _ _).mp hu₂
      obtain ⟨p₁, hp₁⟩ := ((Finset.mem_filter.mp hw1).2).exists_isPath
      obtain ⟨p₂, hp₂⟩ := ((Finset.mem_filter.mp hw2).2).exists_isPath
      have hv_not1 : v ∉ p₁.support := fun hmem =>
        hnot_reach_del hvu₁.symm ⟨p₁.takeUntil v hmem⟩
      have hv_not2 : v ∉ p₂.support := fun hmem =>
        hnot_reach_del hvu₂.symm ⟨p₂.takeUntil v hmem⟩
      let q₁ : T₂.Walk v w := Walk.cons hvu₁ (p₁.mapLe (deleteEdges_le _))
      let q₂ : T₂.Walk v w := Walk.cons hvu₂ (p₂.mapLe (deleteEdges_le _))
      have hq₁_path : q₁.IsPath := Walk.IsPath.cons (hp₁.mapLe (deleteEdges_le _)) (by simpa using hv_not1)
      have hq₂_path : q₂.IsPath := Walk.IsPath.cons (hp₂.mapLe (deleteEdges_le _)) (by simpa using hv_not2)
      have : Subsingleton (T₂.Path v w) := hT₂.isAcyclic.subsingleton_path v w
      have hpeq : q₁ = q₂ := congrArg Subtype.val (Subsingleton.elim (⟨q₁, hq₁_path⟩ : T₂.Path v w) ⟨q₂, hq₂_path⟩)
      have hsnd := congrArg (fun p : T₂.Walk v w => p.getVert 1) hpeq
      simp only [q₁, q₂, Walk.getVert_cons_succ, Walk.getVert_zero] at hsnd
      exact hne hsnd
    have hpart_union : (T₂.neighborFinset v).biUnion (fun u => compSide u v) = Finset.univ.erase v := by
      ext w
      simp only [Finset.mem_biUnion, mem_neighborFinset, compSide, Finset.mem_filter,
        Finset.mem_univ, true_and, and_true, Finset.mem_erase]
      constructor
      · rintro ⟨u, hvu, hreach⟩ rfl
        exact hnot_reach_del hvu.symm hreach
      · intro hwv
        obtain ⟨p, hp⟩ := (hT₂.connected v w).exists_isPath
        cases p with
        | nil => exact absurd rfl hwv
        | @cons _ u _ hvu rest =>
          refine ⟨u, hvu, ?_⟩
          have hrest_avoid : ∀ e ∈ rest.edges, e ∉ ({s(u, v)} : Set (Sym2 V)) := by
            intro e he heq
            rw [Set.mem_singleton_iff] at heq; subst heq
            have hv_in : v ∈ rest.support := rest.snd_mem_support_of_mem_edges he
            have hnod := hp.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnod
            exact hnod.1 hv_in
          exact ⟨rest.toDeleteEdges {s(u, v)} hrest_avoid⟩
    -- Intersect the partition with `O`!
    have hO_part : (O.erase v).card = ∑ u ∈ T₂.neighborFinset v, (compSide u v ∩ O).card := by
      have heq : O.erase v = (T₂.neighborFinset v).biUnion (fun u => compSide u v ∩ O) := by
        ext w
        have hmem : w ∈ Finset.univ.erase v ↔ w ∈ (T₂.neighborFinset v).biUnion (fun u => compSide u v) := by
          rw [hpart_union]
        simp only [Finset.mem_erase, Finset.mem_biUnion, Finset.mem_inter] at hmem ⊢
        constructor
        · rintro ⟨hwv, hwO⟩
          obtain ⟨u, hu, hwu⟩ := hmem.mp ⟨hwv, Finset.mem_univ w⟩
          exact ⟨u, hu, hwu, hwO⟩
        · rintro ⟨u, hu, hwu, hwO⟩
          exact ⟨(hmem.mpr ⟨u, hu, hwu⟩).1, hwO⟩
      rw [heq, Finset.card_biUnion]
      intro u₁ hu₁ u₂ hu₂ hne
      exact (hpart_disj hu₁ hu₂ hne).mono Finset.inter_subset_left Finset.inter_subset_left
    -- Take mod 2 of `hO_part`!
    have hF'_deg : F'.degree v = ((T₂.neighborFinset v).filter (fun u => Odd (compSide u v ∩ O).card)).card := by
      unfold SimpleGraph.degree
      congr 1; ext u
      simp only [mem_neighborFinset, Finset.mem_filter, F']
      exact ⟨fun ⟨hvu, hodd⟩ => ⟨hvu, (hodd_symm hvu).mp hodd⟩,
             fun ⟨hvu, hodd⟩ => ⟨hvu, (hodd_symm hvu).mpr hodd⟩⟩
    have hsum_mod : (∑ u ∈ T₂.neighborFinset v, (compSide u v ∩ O).card) % 2 =
        ((T₂.neighborFinset v).filter (fun u => Odd (compSide u v ∩ O).card)).card % 2 := by
      have h1 : ∀ S : Finset V, (∑ u ∈ S, (compSide u v ∩ O).card) % 2 =
          (S.filter (fun u => Odd (compSide u v ∩ O).card)).card % 2 := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.filter_insert]
          by_cases hodd : Odd (compSide a v ∩ O).card
          · simp only [hodd, ↓reduceIte, Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.mp h).1)]
            obtain ⟨k, hk⟩ := hodd; omega
          · simp only [hodd, ↓reduceIte]
            have hev : Even (compSide a v ∩ O).card := Nat.not_odd_iff_even.mp hodd
            obtain ⟨k, hk⟩ := hev; omega
      exact h1 (T₂.neighborFinset v)
    rw [← hF'_deg, ← hO_part] at hsum_mod
    have hO_er_mod : (O.erase v).card % 2 = if v ∈ O then 1 else 0 := by
      obtain ⟨m, hm⟩ := hO_even
      by_cases hvO : v ∈ O
      · simp only [hvO, ↓reduceIte, Finset.card_erase_of_mem hvO]
        have hpos : 1 ≤ O.card := Finset.card_pos.mpr ⟨v, hvO⟩
        omega
      · simp only [hvO, ↓reduceIte, Finset.erase_eq_of_notMem hvO]; omega
    rw [hO_er_mod] at hsum_mod
    rw [Nat.odd_iff, ← hsum_mod]
    by_cases hvO : v ∈ O
    · simp only [hvO, ↓reduceIte, true_iff]; exact (Finset.mem_filter.mp hvO).2
    · simp only [hvO, ↓reduceIte, zero_ne_one, false_iff]
      intro hodd; exact hvO (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hodd⟩)
  -- Set `H := T₁ ⊔ F'`: `H ≤ G`, `H.Connected`, and every vertex has even degree!
  let H := T₁ ⊔ F'
  have hF'_le_T₂ : F' ≤ T₂ := fun _ _ h => h.1
  refine ⟨H, sup_le hT₁G (hF'_le_T₂.trans hT₂G), hT₁.connected.mono le_sup_left, ?_⟩
  rw [allEvenDegree_iff]
  intro v
  have hdisj_nbr : Disjoint (T₁.neighborFinset v) (F'.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [mem_neighborFinset] at hw1 hw2
    exact Set.disjoint_left.mp hdisj (show s(v, w) ∈ T₁.edgeSet from hw1)
      (show s(v, w) ∈ T₂.edgeSet from hF'_le_T₂ hw2)
  have hunion_nbr : H.neighborFinset v = T₁.neighborFinset v ∪ F'.neighborFinset v := by
    ext w; simp [H, mem_neighborFinset]
  have hdeg_add : H.degree v = T₁.degree v + F'.degree v := by
    rw [SimpleGraph.degree, SimpleGraph.degree, SimpleGraph.degree, hunion_nbr,
      Finset.card_union_of_disjoint hdisj_nbr]
  rw [hdeg_add]
  by_cases hodd : Odd (T₁.degree v)
  · obtain ⟨b, hb⟩ := (hF'_parity v).mpr hodd
    obtain ⟨a, ha⟩ := hodd
    exact ⟨a + b + 1, by omega⟩
  · have hev1 : Even (T₁.degree v) := Nat.not_odd_iff_even.mp hodd
    have hev2 : Even (F'.degree v) := Nat.not_odd_iff_even.mp (fun h => hodd ((hF'_parity v).mp h))
    obtain ⟨a, ha⟩ := hev1; obtain ⟨b, hb⟩ := hev2
    exact ⟨a + b, by omega⟩

/-- **Theorem 2B(3) (Unconditional Connected Vertex-Transitive `d ≥ 4` Clique-Replacement Healing):**
For EVERY finite connected vertex-transitive simple graph `G` of valency `d ≥ 4` (even or odd!),
its `d`-clique replacement `CliqueReplacement G` is **unconditionally Hamiltonian**! -/
theorem vt_deg_ge_four_cliqueReplacement_hamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 4 ≤ d)
    (hconn : G.Connected) (hvt : IsVertexTransitive G) (hreg : IsKRegular G d) :
    IsHamiltonian (CliqueReplacement G) := by
  have : Nonempty V := hconn.nonempty
  have hn : 2 ≤ Fintype.card V := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hcard : (G.neighborFinset v₀).card = d := hreg v₀
    have hle := Finset.card_le_univ (G.neighborFinset v₀)
    omega
  rw [cliqueReplacement_hamiltonian_iff_supereulerian (by omega) hreg hn]
  -- By Mader's Theorem, `G` is `d`-edge-cut-connected, hence `4`-edge-cut-connected!
  have hd_cut : IsKEdgeCutConnected G d := mader_vt_edge_connectivity hconn hvt hreg
  have h4_cut : IsKEdgeCutConnected G 4 := fun A hne hpr => hd.trans (hd_cut A hne hpr)
  -- By Nash-Williams–Tutte (`k = 2`), `G` has two edge-disjoint spanning trees `T₁, T₂`!
  obtain ⟨T₁, T₂, hT₁G, hT₂G, hT₁, hT₂, hdisj⟩ := exists_two_edge_disjoint_spanning_trees G h4_cut
  -- By Jaeger's Parity-Forest Theorem, `G` is supereulerian!
  exact jaeger_supereulerian_of_two_spanning_trees hT₁G hT₂G hT₁ hT₂ hdisj

end LovaszVT
