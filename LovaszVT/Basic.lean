/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LovaszVT.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Rotate
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.SetTheory.Cardinal.Finite

public import Mathlib.Tactic.Conv
public import Mathlib.Tactic.Convert

/-!
# Core `SimpleGraph` Foundations for `LovaszVT`

Generated and checked by AI systems.

Foundational definitions and structural lemmas directly over Mathlib `SimpleGraph V`:
- Vertex-transitivity (`IsVertexTransitive G`) via graph automorphisms `G ≃g G`
- Regularity (`IsKRegular G d`, `IsCubic G`)
- Simple cycles (`IsSimpleCycle G L`), simple paths (`IsSimplePath G L`), exact circumference
  (`circumference G`), longest path vertex order (`longestPathOrder G`), Hamiltonicity
  (`IsHamiltonian G`), and traceability (`IsTraceable G`)
- Isomorphisms and reversal preserve simple paths and cycles. Cyclic rotation preserves simple cycles.
- Bridges between `List V` simple paths/cycles and Mathlib `SimpleGraph.Walk`
- Elementary structural lemmas: vertex-transitivity implies regularity; connected vertex-transitive
  graphs on `n ≥ 3` vertices have valency `d ≥ 2`; every finite nonempty graph of
  minimum degree `≥ 2` has circumference `≥ 3`;
  connected `2`-regular graphs on `n ≥ 3` vertices are Hamiltonian (`c(G) = n`); deleting at most
  one vertex from a simple cycle leaves its remaining vertices pairwise reachable.
-/

@[expose] public section

namespace LovaszVT

open Finset SimpleGraph

section BasicLemmas

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

theorem isKRegular_iff_isRegularOfDegree [Fintype V] [DecidableRel G.Adj] {d : ℕ} :
    IsKRegular G d ↔ G.IsRegularOfDegree d :=
  Iff.rfl

/-- Every graph isomorphism preserves vertex degrees. -/
theorem degree_map_iso [Fintype V] [Fintype W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    (σ : G ≃g H) (v : V) : H.degree (σ v) = G.degree v := by
  classical
  have heq : (H.neighborFinset (σ v)).card = (G.neighborFinset v).card := by
    refine Finset.card_bij (fun w _ => σ.symm w) ?_ ?_ ?_
    · intro w hw
      rw [mem_neighborFinset] at hw ⊢
      have := σ.symm.map_adj_iff.mpr hw
      simpa using this
    · intro w₁ _ w₂ _ h
      exact σ.symm.injective h
    · intro u hu
      rw [mem_neighborFinset] at hu
      exact ⟨σ u, (mem_neighborFinset _ _ _).mpr (σ.map_adj_iff.mpr hu), σ.symm_apply_apply u⟩
  exact heq

/-- Any two vertices in a vertex-transitive graph have the same degree. -/
theorem IsVertexTransitive.degree_eq [Fintype V] [DecidableRel G.Adj]
    (hvt : IsVertexTransitive G) (u v : V) : G.degree u = G.degree v := by
  obtain ⟨σ, rfl⟩ := hvt u v
  exact (degree_map_iso σ u).symm

/-- Every nonempty finite vertex-transitive graph is `d`-regular for some `d`. -/
theorem IsVertexTransitive.exists_isKRegular [Fintype V] [Nonempty V] [DecidableRel G.Adj]
    (hvt : IsVertexTransitive G) : ∃ d : ℕ, IsKRegular G d := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact ⟨G.degree v₀, fun v => hvt.degree_eq v v₀⟩

/-- A simple cycle is also a simple path on the same vertex list. -/
theorem IsSimpleCycle.toSimplePath {L : List V} (h : IsSimpleCycle G L) : IsSimplePath G L := by
  refine ⟨?_, h.2.1, ?_⟩
  · intro hnil
    have h3 := h.1
    simp [hnil] at h3
  · intro i hi
    have hlt : i < L.length := by omega
    have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt hi
    simpa [hmod] using h.2.2 ⟨i, hlt⟩

/-- The length of a simple path is at most `Fintype.card V`. -/
theorem IsSimplePath.length_le_card [Fintype V] {L : List V} (h : IsSimplePath G L) :
    L.length ≤ Fintype.card V := by
  classical
  have hlen : L.length = L.toFinset.card := (List.toFinset_card_of_nodup h.2.1).symm
  rw [hlen]
  exact Finset.card_le_univ _

/-- The length of a simple cycle is at most `Fintype.card V`. -/
theorem IsSimpleCycle.length_le_card [Fintype V] {L : List V} (h : IsSimpleCycle G L) :
    L.length ≤ Fintype.card V :=
  h.toSimplePath.length_le_card

/-- A graph isomorphism pushes forward any simple cycle preserving its length. -/
theorem IsSimpleCycle.map_iso {L : List V} (σ : G ≃g H) (h : IsSimpleCycle G L) :
    IsSimpleCycle H (L.map σ) := by
  refine ⟨by simpa using h.1, h.2.1.map σ.injective, ?_⟩
  intro i
  have hi : i.1 < L.length := by simpa using i.2
  have hmod : (i.1 + 1) % (L.map σ).length = (i.1 + 1) % L.length := by simp
  have hmod_lt : (i.1 + 1) % L.length < L.length := Nat.mod_lt _ (by omega)
  simp only [List.getElem_map, hmod]
  exact σ.map_adj_iff.mpr (h.2.2 ⟨i.1, hi⟩)

/-- A graph isomorphism pushes forward any simple path preserving its length. -/
theorem IsSimplePath.map_iso {L : List V} (σ : G ≃g H) (h : IsSimplePath G L) :
    IsSimplePath H (L.map σ) := by
  refine ⟨by simpa using h.1, h.2.1.map σ.injective, ?_⟩
  intro i hi
  have hi' : i + 1 < L.length := by simpa using hi
  simp only [List.getElem_map]
  exact σ.map_adj_iff.mpr (h.2.2 i hi')

/-- Monotonicity of simple cycles along `G ≤ G'`. -/
theorem IsSimpleCycle.mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {L : List V}
    (h : IsSimpleCycle G₁ L) : IsSimpleCycle G₂ L :=
  ⟨h.1, h.2.1, fun i => hle (h.2.2 i)⟩

/-- Monotonicity of simple paths along `G ≤ G'`. -/
theorem IsSimplePath.mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {L : List V}
    (h : IsSimplePath G₁ L) : IsSimplePath G₂ L :=
  ⟨h.1, h.2.1, fun i hi => hle (h.2.2 i hi)⟩

/-- Cyclic rotation preserves `IsSimpleCycle`. -/
theorem IsSimpleCycle.rotate {L : List V} (h : IsSimpleCycle G L) (r : ℕ) :
    IsSimpleCycle G (L.rotate r) := by
  have hpos : 0 < L.length := by have := h.1; omega
  refine ⟨by simpa using h.1, List.nodup_rotate.mpr h.2.1, ?_⟩
  intro i
  have hi : i.1 < L.length := by simpa using i.2
  have h1 : (L.rotate r)[i.1]'i.2 = L[(i.1 + r) % L.length]'(Nat.mod_lt _ hpos) :=
    List.getElem_rotate L r i.1 i.2
  have hnext_lt : (i.1 + 1) % (L.rotate r).length < (L.rotate r).length :=
    Nat.mod_lt _ (by simpa using hpos)
  have h2 : (L.rotate r)[(i.1 + 1) % (L.rotate r).length]'hnext_lt =
      L[((i.1 + 1) % (L.rotate r).length + r) % L.length]'(Nat.mod_lt _ hpos) :=
    List.getElem_rotate L r _ hnext_lt
  rw [h1, h2]
  have hidx : ((i.1 + 1) % (L.rotate r).length + r) % L.length =
      (((i.1 + r) % L.length) + 1) % L.length := by
    simp only [List.length_rotate]
    conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1
    omega
  simp only [hidx]
  exact h.2.2 ⟨(i.1 + r) % L.length, Nat.mod_lt _ hpos⟩

/-- Reversal preserves `IsSimplePath`. -/
theorem IsSimplePath.reverse {L : List V} (h : IsSimplePath G L) :
    IsSimplePath G L.reverse := by
  refine ⟨by simpa using h.1, List.nodup_reverse.mpr h.2.1, ?_⟩
  intro i hi
  have hi' : i + 1 < L.length := by simpa using hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have hidx : L.length - 1 - i = (L.length - 1 - (i + 1)) + 1 := by omega
  have hlt : (L.length - 1 - (i + 1)) + 1 < L.length := by omega
  have hadj := h.2.2 (L.length - 1 - (i + 1)) hlt
  have hadj' : G.Adj L[L.length - 1 - (i + 1)] L[L.length - 1 - i] := by
    simpa [hidx] using hadj
  exact hadj'.symm

/-- Reversal preserves `IsSimpleCycle`. -/
theorem IsSimpleCycle.reverse {L : List V} (h : IsSimpleCycle G L) :
    IsSimpleCycle G L.reverse := by
  have hpos : 0 < L.length := by have := h.1; omega
  refine ⟨by simpa using h.1, List.nodup_reverse.mpr h.2.1, ?_⟩
  intro i
  have hi : i.1 < L.length := by simpa using i.2
  rw [List.getElem_reverse, List.getElem_reverse]
  by_cases hlast : i.1 + 1 < L.length
  · have hmod : (i.1 + 1) % L.reverse.length = i.1 + 1 := by
      simpa using Nat.mod_eq_of_lt hlast
    simp only [hmod]
    have hidx : L.length - 1 - i.1 = (L.length - 1 - (i.1 + 1)) + 1 := by omega
    have hlt : L.length - 1 - (i.1 + 1) < L.length := by omega
    have hstep := h.2.2 ⟨L.length - 1 - (i.1 + 1), hlt⟩
    have hmod2 : (L.length - 1 - (i.1 + 1) + 1) % L.length = L.length - 1 - i.1 := by
      rw [← hidx]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [hmod2] at hstep
    exact hstep.symm
  · have heq : i.1 + 1 = L.length := by omega
    have hmod : (i.1 + 1) % L.reverse.length = 0 := by
      simp [heq]
    have h0 : L.length - 1 - i.1 = 0 := by omega
    simp only [hmod, h0, Nat.sub_zero]
    have hstep := h.2.2 ⟨L.length - 1, by omega⟩
    have hmod2 : (L.length - 1 + 1) % L.length = 0 := by
      have : L.length - 1 + 1 = L.length := by omega
      simp [this]
    simp only [hmod2] at hstep
    exact hstep.symm

/-- Taking a prefix with `k > 0` preserves a simple path. Combine this with `IsSimplePath.drop`
for other nonempty slices. -/
theorem IsSimplePath.take {L : List V} (h : IsSimplePath G L) {k : ℕ} (hk : 0 < k) :
    IsSimplePath G (L.take k) := by
  have hne : L.take k ≠ [] := by
    intro hnil
    have hlen : (L.take k).length = 0 := by simp [hnil]
    rw [List.length_take] at hlen
    have : L.length ≠ 0 := List.length_pos_of_ne_nil h.1 |>.ne'
    omega
  refine ⟨hne, h.2.1.sublist (List.take_sublist k L), ?_⟩
  intro i hi
  have hlt : i + 1 < L.length := by
    rw [List.length_take] at hi
    omega
  simp only [List.getElem_take]
  exact h.2.2 i hlt

theorem IsSimplePath.drop {L : List V} (h : IsSimplePath G L) {k : ℕ} (hk : k < L.length) :
    IsSimplePath G (L.drop k) := by
  have hne : L.drop k ≠ [] := by
    intro hnil
    have hlen : (L.drop k).length = 0 := by simp [hnil]
    rw [List.length_drop] at hlen
    omega
  refine ⟨hne, h.2.1.sublist (List.drop_sublist k L), ?_⟩
  intro i hi
  have hlt : k + i + 1 < L.length := by
    rw [List.length_drop] at hi
    omega
  simp only [List.getElem_drop]
  have hadd : k + (i + 1) = k + i + 1 := by omega
  simpa [hadd] using h.2.2 (k + i) hlt

end BasicLemmas

section CircumferenceAndPathOrder

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem circumference_le_card (G : SimpleGraph V) : circumference G ≤ Fintype.card V := by
  classical
  unfold circumference
  refine Finset.sup_le ?_
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_range] at hk
  change k ≤ Fintype.card V
  omega

theorem HasCycleOfLength.le_circumference {k : ℕ} (h : HasCycleOfLength G k) :
    k ≤ circumference G := by
  classical
  obtain ⟨L, hL, rfl⟩ := h
  have hle := hL.length_le_card
  unfold circumference
  refine Finset.le_sup (f := id) ?_
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, L, hL, rfl⟩

theorem IsSimpleCycle.length_le_circumference {L : List V} (h : IsSimpleCycle G L) :
    L.length ≤ circumference G :=
  HasCycleOfLength.le_circumference ⟨L, h, rfl⟩

theorem circumference_le_iff {m : ℕ} :
    circumference G ≤ m ↔ ∀ L : List V, IsSimpleCycle G L → L.length ≤ m := by
  constructor
  · intro h L hL
    exact hL.length_le_circumference.trans h
  · intro h
    classical
    unfold circumference
    refine Finset.sup_le ?_
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨L, hL, rfl⟩ := hk.2
    exact h L hL

/-- Whenever `circumference G > 0`, `G` actually contains a simple cycle of exact length
`circumference G` (which therefore satisfies `3 ≤ circumference G`). -/
theorem hasCycleOfLength_circumference (hpos : 0 < circumference G) :
    HasCycleOfLength G (circumference G) := by
  classical
  let S := (Finset.range (Fintype.card V + 1)).filter (HasCycleOfLength G)
  have hne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hc : circumference G = 0 := by
      unfold circumference
      convert Finset.sup_empty
    omega
  obtain ⟨k, hkS, hksup⟩ := Finset.exists_mem_eq_sup S hne id
  have hkeq : circumference G = k := by
    simpa [circumference, S] using hksup
  rw [hkeq]
  exact (Finset.mem_filter.mp hkS).2

theorem three_le_circumference_of_pos (hpos : 0 < circumference G) :
    3 ≤ circumference G := by
  obtain ⟨L, hL, hlen⟩ := hasCycleOfLength_circumference hpos
  have := hL.1
  omega

theorem isHamiltonian_iff_circumference_eq_card (hn : 3 ≤ Fintype.card V) :
    IsHamiltonian G ↔ circumference G = Fintype.card V := by
  constructor
  · intro h
    exact le_antisymm (circumference_le_card G) h.le_circumference
  · intro h
    have hpos : 0 < circumference G := by omega
    have hcyc := hasCycleOfLength_circumference hpos
    rwa [h] at hcyc

theorem longestPathOrder_le_card (G : SimpleGraph V) :
    longestPathOrder G ≤ Fintype.card V := by
  classical
  unfold longestPathOrder
  refine Finset.sup_le ?_
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_range] at hk
  change k ≤ Fintype.card V
  omega

theorem HasPathOfLength.le_longestPathOrder {k : ℕ} (h : HasPathOfLength G k) :
    k ≤ longestPathOrder G := by
  classical
  obtain ⟨L, hL, rfl⟩ := h
  have hle := hL.length_le_card
  unfold longestPathOrder
  refine Finset.le_sup (f := id) ?_
  simp only [Finset.mem_filter, Finset.mem_range]
  exact ⟨by omega, L, hL, rfl⟩

theorem IsSimplePath.length_le_longestPathOrder {L : List V} (h : IsSimplePath G L) :
    L.length ≤ longestPathOrder G :=
  HasPathOfLength.le_longestPathOrder ⟨L, h, rfl⟩

theorem longestPathOrder_le_iff {m : ℕ} :
    longestPathOrder G ≤ m ↔ ∀ L : List V, IsSimplePath G L → L.length ≤ m := by
  constructor
  · intro h L hL
    exact hL.length_le_longestPathOrder.trans h
  · intro h
    classical
    unfold longestPathOrder
    refine Finset.sup_le ?_
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨L, hL, rfl⟩ := hk.2
    exact h L hL

theorem one_le_longestPathOrder [Nonempty V] (G : SimpleGraph V) :
    1 ≤ longestPathOrder G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hp : IsSimplePath G [v] := ⟨by simp, by simp, fun i hi => by simp at hi⟩
  exact hp.length_le_longestPathOrder

theorem hasPathOfLength_longestPathOrder [Nonempty V] (G : SimpleGraph V) :
    HasPathOfLength G (longestPathOrder G) := by
  classical
  let S := (Finset.range (Fintype.card V + 1)).filter (HasPathOfLength G)
  have hne : S.Nonempty := by
    obtain ⟨v⟩ := ‹Nonempty V›
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, [v], ?_, rfl⟩⟩
    · have := Fintype.card_pos (α := V); omega
    · exact ⟨by simp, by simp, fun i hi => by simp at hi⟩
  obtain ⟨k, hkS, hksup⟩ := Finset.exists_mem_eq_sup S hne id
  have hkeq : longestPathOrder G = k := by
    simpa [longestPathOrder, S] using hksup
  rw [hkeq]
  exact (Finset.mem_filter.mp hkS).2

theorem circumference_le_longestPathOrder (G : SimpleGraph V) :
    circumference G ≤ longestPathOrder G := by
  rw [circumference_le_iff]
  intro L hL
  exact hL.toSimplePath.length_le_longestPathOrder

theorem isTraceable_iff_longestPathOrder_eq_card [Nonempty V] :
    IsTraceable G ↔ longestPathOrder G = Fintype.card V := by
  constructor
  · intro h
    exact le_antisymm (longestPathOrder_le_card G) h.le_longestPathOrder
  · intro h
    have hp := hasPathOfLength_longestPathOrder G
    rwa [h] at hp

end CircumferenceAndPathOrder

section WalkBridges

variable {V : Type*} {G : SimpleGraph V}

/-- Build a `G.Walk` from any nonempty list with consecutive adjacent vertices. -/
def listToWalk : ∀ (L : List V) (hne : L ≠ [])
    (_hadj : ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]),
    G.Walk (L.head hne) (L.getLast hne)
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => Walk.nil
  | u :: v :: rest, _, hadj =>
    let h0 : G.Adj u v := hadj 0 (by simp)
    let w := listToWalk (v :: rest) (List.cons_ne_nil v rest)
      (fun i hi => hadj (i + 1) (by simpa using hi))
    Walk.cons h0 w

theorem listToWalk_support : ∀ (L : List V) (hne : L ≠ [])
    (hadj : ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj L[i] L[i + 1]),
    (listToWalk (G := G) L hne hadj).support = L
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => rfl
  | u :: v :: rest, _, hadj => by
    let h0 : G.Adj u v := hadj 0 (by simp)
    let w : G.Walk v ((v :: rest).getLast (List.cons_ne_nil v rest)) :=
      listToWalk (v :: rest) (List.cons_ne_nil v rest)
        (fun i hi => hadj (i + 1) (by simpa using hi))
    change (Walk.cons h0 w).support = u :: v :: rest
    rw [Walk.support_cons]
    congr 1
    exact listToWalk_support (v :: rest) (List.cons_ne_nil v rest) _

/-- Any simple path yields a Mathlib `G.Walk` between its endpoints whose support is `L`. -/
theorem IsSimplePath.exists_walk_isPath {L : List V} (h : IsSimplePath G L) :
    ∃ p : G.Walk (L.head h.1) (L.getLast h.1), p.IsPath ∧ p.support = L := by
  refine ⟨listToWalk L h.1 h.2.2, ?_, listToWalk_support L h.1 h.2.2⟩
  exact Walk.IsPath.mk' (by rw [listToWalk_support]; exact h.2.1)

/-- Any two vertices in a simple path are reachable in `G` via a walk staying inside `L`. -/
theorem IsSimplePath.reachable_induce {L : List V} (h : IsSimplePath G L)
    {S : Set V} (hsub : ∀ v ∈ L, v ∈ S) {u v : V} (hu : u ∈ L) (hv : v ∈ L) :
    (G.induce S).Reachable ⟨u, hsub u hu⟩ ⟨v, hsub v hv⟩ := by
  have h1 : ∀ (M : List V) (hne : M ≠ [])
      (hadj : ∀ (i : ℕ) (hi : i + 1 < M.length), G.Adj M[i] M[i + 1])
      (hM : ∀ x ∈ M, x ∈ S) {a : V} (ha : a ∈ M),
      (G.induce S).Reachable ⟨M.head hne, hM _ (List.head_mem hne)⟩ ⟨a, hM a ha⟩ := by
    intro M
    induction M with
    | nil => intro hne; exact absurd rfl hne
    | cons x rest ih =>
      intro hne hadj hM a ha
      rcases List.mem_cons.mp ha with rfl | ha_rest
      · exact Reachable.refl _
      · cases rest with
        | nil => simp at ha_rest
        | cons y tail =>
          have hxy : (G.induce S).Adj ⟨x, hM x (by simp)⟩ ⟨y, hM y (by simp)⟩ :=
            hadj 0 (by simp)
          have hreach := ih (List.cons_ne_nil y tail)
            (fun i hi => hadj (i + 1) (by simpa using hi))
            (fun z hz => hM z (List.mem_cons_of_mem x hz)) ha_rest
          exact hxy.reachable.trans hreach
  have hu' := h1 L h.1 h.2.2 hsub hu
  have hv' := h1 L h.1 h.2.2 hsub hv
  exact hu'.symm.trans hv'

/-- Any Mathlib `Walk.IsPath` gives an `IsSimplePath` on its support list. -/
theorem Walk.IsPath.toSimplePath {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    IsSimplePath G p.support := by
  refine ⟨Walk.support_ne_nil p, hp.support_nodup, ?_⟩
  intro i hi
  have hlen : i < p.length := by
    rw [Walk.length_support] at hi
    omega
  have h1 : p.support[i]'(by omega) = p.getVert i :=
    (Walk.getVert_eq_support_getElem p (by omega)).symm
  have h2 : p.support[i + 1]'hi = p.getVert (i + 1) :=
    (Walk.getVert_eq_support_getElem p (by omega)).symm
  rw [h1, h2]
  exact p.adj_getVert_succ hlen

/-- Removing at most one vertex from a simple cycle leaves all remaining cycle vertices pairwise
reachable inside the complement `G.induce Sᶜ`. -/
theorem IsSimpleCycle.reachable_compl_of_inter_le_one [DecidableEq V]
    {L : List V} (h : IsSimpleCycle G L) {B : Finset V}
    (hcard : (B ∩ L.toFinset).card ≤ 1)
    {u v : V} (hu : u ∈ L) (hv : v ∈ L) (huB : u ∉ B) (hvB : v ∉ B) :
    (G.induce (Bᶜ : Set V)).Reachable ⟨u, huB⟩ ⟨v, hvB⟩ := by
  by_cases hempty : (B ∩ L.toFinset) = ∅
  · have hsub : ∀ x ∈ L, x ∈ (Bᶜ : Set V) := by
      intro x hx hxB
      have : x ∈ B ∩ L.toFinset := Finset.mem_inter.mpr ⟨hxB, List.mem_toFinset.mpr hx⟩
      rw [hempty] at this
      exact Finset.notMem_empty _ this
    exact h.toSimplePath.reachable_induce hsub hu hv
  · obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hsingleton : B ∩ L.toFinset = {w} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨hw, fun y hy => ?_⟩
      by_contra hne
      have h2 : ({w, y} : Finset V) ⊆ B ∩ L.toFinset := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have hcard2 : 2 ≤ (B ∩ L.toFinset).card := by
        have := Finset.card_le_card h2
        rwa [Finset.card_pair (Ne.symm hne)] at this
      omega
    have hwL : w ∈ L := List.mem_toFinset.mp (Finset.mem_inter.mp hw).2
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hwL
    let R := L.rotate idx
    have hR : IsSimpleCycle G R := h.rotate idx
    have hR0 : R[0]'(by have := hR.1; omega) = w := by
      have hpos : 0 < L.length := by have := h.1; omega
      have hget : R[0]'(by have := hR.1; omega) = L[(0 + idx) % L.length]'(Nat.mod_lt _ hpos) :=
        List.getElem_rotate L idx 0 (by simp [List.length_rotate]; omega)
      simpa [Nat.mod_eq_of_lt hidx_lt, hidx_eq] using hget
    let P := R.drop 1
    have hP : IsSimplePath G P := hR.toSimplePath.drop (by have := hR.1; omega)
    have hRcons : R = w :: P := by
      cases hReq : R with
      | nil => have := hR.1; simp [hReq] at this
      | cons a tl =>
        have ha : a = w := by
          have := hR0
          simp [hReq] at this
          exact this
        have hPeq : P = tl := by simp [P, hReq]
        rw [ha, hPeq]
    have hPsub : ∀ x ∈ P, x ∈ (Bᶜ : Set V) := by
      intro x hx hxB
      have hxR : x ∈ R := List.mem_of_mem_drop hx
      have hxL : x ∈ L := (List.mem_rotate.mp hxR)
      have hxInter : x ∈ B ∩ L.toFinset := Finset.mem_inter.mpr ⟨hxB, List.mem_toFinset.mpr hxL⟩
      rw [hsingleton, Finset.mem_singleton] at hxInter
      subst hxInter
      have hnodup := hR.2.1
      rw [hRcons, List.nodup_cons] at hnodup
      exact hnodup.1 hx
    have hmemP : ∀ x ∈ L, x ∉ B → x ∈ P := by
      intro x hxL hxB
      have hxR : x ∈ R := List.mem_rotate.mpr hxL
      rw [hRcons, List.mem_cons] at hxR
      rcases hxR with rfl | hxP
      · exact absurd (Finset.mem_inter.mp hw).1 hxB
      · exact hxP
    exact hP.reachable_induce hPsub (hmemP u hu huB) (hmemP v hv hvB)

end WalkBridges

section StructuralTheorems

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Every finite nonempty graph with minimum degree `≥ 2` contains a simple cycle (hence
`3 ≤ circumference G`). -/
theorem exists_simpleCycle_of_min_degree_ge_two [Nonempty V]
    (hdeg : ∀ v : V, 2 ≤ G.degree v) : ∃ L : List V, IsSimpleCycle G L := by
  obtain ⟨L, hL, hLlen⟩ := hasPathOfLength_longestPathOrder G
  have hLmax : ∀ M : List V, IsSimplePath G M → M.length ≤ L.length := by
    intro M hM
    rw [hLlen]
    exact hM.length_le_longestPathOrder
  let v := L.getLast hL.1
  -- Every neighbor of `v` must lie in `L`, else extending `L` contradicts maximality.
  have hnbr_mem : ∀ w, G.Adj v w → w ∈ L := by
    intro w hadj
    by_contra hnot
    have hL' : IsSimplePath G (L ++ [w]) := by
      refine ⟨by simp, ?_, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hL.2.1, List.nodup_singleton w, ?_⟩
        intro a ha b hb hab
        simp only [List.mem_singleton] at hb
        subst hb; subst hab
        exact hnot ha
      · intro i hi
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i + 1 < L.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
          exact hL.2.2 i hlt
        · have hi_eq : i = L.length - 1 := by omega
          have hLpos : 0 < L.length := List.length_pos_of_ne_nil hL.1
          have h1 : (L ++ [w])[i]'(by simp; omega) = v := by
            rw [List.getElem_append_left (by omega)]
            simp [v, List.getLast_eq_getElem, hi_eq]
          have h2 : (L ++ [w])[i + 1]'(by simp; omega) = w := by
            have heq : i + 1 = L.length := by omega
            simp [heq]
          rw [h1, h2]
          exact hadj
    have hle := hLmax (L ++ [w]) hL'
    simp at hle
  -- Since `deg(v) ≥ 2`, `v` has at least two distinct neighbors in `L`, hence one at index
  -- `j < L.length - 2` (since the penultimate vertex is at most one neighbor, and `v` is not
  -- adjacent to itself).
  have h2 : 2 ≤ (G.neighborFinset v).card := hdeg v
  have hLlen_ge2 : 2 ≤ L.length := by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v).card)
    have hadj : G.Adj v w := (mem_neighborFinset _ _ _).mp hw
    have hwL : w ∈ L := hnbr_mem w hadj
    have hne : w ≠ v := hadj.ne.symm
    have hcard : 2 ≤ L.toFinset.card := by
      have hsub : ({v, w} : Finset V) ⊆ L.toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact List.mem_toFinset.mpr (List.getLast_mem hL.1)
        · exact List.mem_toFinset.mpr hwL
      have := Finset.card_le_card hsub
      rwa [Finset.card_pair hne.symm] at this
    rw [List.toFinset_card_of_nodup hL.2.1] at hcard
    exact hcard
  let pen := L[L.length - 2]'(by omega)
  have hex : ∃ w ∈ G.neighborFinset v, w ≠ pen := by
    have hcard_erase : 0 < ((G.neighborFinset v).erase pen).card := by
      have := Finset.card_erase_le (s := G.neighborFinset v) (a := pen)
      have h2' := Finset.pred_card_le_card_erase (s := G.neighborFinset v) (a := pen)
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_erase
    exact ⟨w, (Finset.mem_erase.mp hw).2, (Finset.mem_erase.mp hw).1⟩
  obtain ⟨w, hwN, hw_ne_pen⟩ := hex
  have hvw : G.Adj v w := (mem_neighborFinset _ _ _).mp hwN
  have hwL : w ∈ L := hnbr_mem w hvw
  obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hwL
  have hj_ne_last : j ≠ L.length - 1 := by
    intro hEq
    have hvw_eq : w = v := by
      rw [← hj_eq]
      simp [v, List.getLast_eq_getElem, hEq]
    exact hvw.ne hvw_eq.symm
  have hj_ne_pen : j ≠ L.length - 2 := by
    intro hEq
    apply hw_ne_pen
    rw [← hj_eq]
    simp [pen, hEq]
  have hj_le : j + 2 < L.length := by omega
  let C := L.drop j
  have hCpath : IsSimplePath G C := hL.drop hj_lt
  refine ⟨C, ?_, hCpath.2.1, ?_⟩
  · simp only [C, List.length_drop]
    omega
  · intro i
    have hi : i.1 < C.length := i.2
    by_cases hlt : i.1 + 1 < C.length
    · have hmod : (i.1 + 1) % C.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
      simp only [hmod]
      exact hCpath.2.2 i.1 hlt
    · have hi_eq : i.1 = C.length - 1 := by omega
      have hmod : (i.1 + 1) % C.length = 0 := by
        have : i.1 + 1 = C.length := by omega
        simp [this]
      simp only [hmod]
      have h1 : C[i.1]'hi = v := by
        simp only [C, List.getElem_drop, List.length_drop] at hi_eq ⊢
        have hidx : j + i.1 = L.length - 1 := by omega
        simp [v, List.getLast_eq_getElem, hidx]
      have h2 : C[0]'(by have := hCpath.1; exact List.length_pos_of_ne_nil this) = w := by
        simp [C, hj_eq]
      rw [h1, h2]
      exact hvw

theorem three_le_circumference_of_min_degree_ge_two [Nonempty V]
    (hdeg : ∀ v : V, 2 ≤ G.degree v) : 3 ≤ circumference G := by
  obtain ⟨L, hL⟩ := exists_simpleCycle_of_min_degree_ge_two hdeg
  exact hL.1.trans hL.length_le_circumference

/-- A connected vertex-transitive graph on `n ≥ 3` vertices has valency `d ≥ 2`. -/
theorem IsVertexTransitive.two_le_degree_of_connected
    (hconn : G.Connected) (hvt : IsVertexTransitive G) (hn : 3 ≤ Fintype.card V) :
    ∀ v : V, 2 ≤ G.degree v := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨d, hreg⟩ := hvt.exists_isKRegular
  have hd_ge2 : 2 ≤ d := by
    by_contra hlt
    have hd_cases : d = 0 ∨ d = 1 := by omega
    rcases hd_cases with rfl | rfl
    · obtain ⟨u⟩ := ‹Nonempty V›
      have hcard_gt1 : 1 < Fintype.card V := by omega
      obtain ⟨v, huv⟩ := Fintype.exists_ne_of_one_lt_card hcard_gt1 u
      obtain ⟨p⟩ := hconn u v
      cases p with
      | nil => exact huv rfl
      | @cons _ w _ hadj _ =>
        have hpos : 0 < G.degree u :=
          Finset.card_pos.mpr ⟨w, (mem_neighborFinset _ _ _).mpr hadj⟩
        have := hreg u
        omega
    · -- `d = 1`: every vertex has a unique neighbor, so components have size 2, contradicting `n ≥ 3`.
      obtain ⟨u⟩ := ‹Nonempty V›
      have hu1 : (G.neighborFinset u).card = 1 := hreg u
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hu1
      have huv : G.Adj u v := (mem_neighborFinset _ _ _).mp (by rw [hv]; exact Finset.mem_singleton_self v)
      have hv1 : (G.neighborFinset v).card = 1 := hreg v
      have hu_in_v : u ∈ G.neighborFinset v := (mem_neighborFinset _ _ _).mpr huv.symm
      have hv_eq : G.neighborFinset v = {u} := by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hv1
        rw [hx] at hu_in_v
        rw [hx, Finset.mem_singleton.mp hu_in_v]
      have hthird : ∃ w : V, w ≠ u ∧ w ≠ v := by
        have hlt2 : ({u, v} : Finset V).card < (Finset.univ : Finset V).card := by
          have := Finset.card_le_two (a := u) (b := v)
          rw [Finset.card_univ]
          omega
        obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        exact ⟨w, hw.1, hw.2⟩
      obtain ⟨w, hwu, hwv⟩ := hthird
      obtain ⟨p⟩ := hconn u w
      have hstay : ∀ {a b : V} (q : G.Walk a b), (a = u ∨ a = v) → (b = u ∨ b = v) := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons a b c hab _ ih =>
          intro ha
          apply ih
          rcases ha with ha_eq | ha_eq
          · right
            rw [ha_eq] at hab
            have : b ∈ G.neighborFinset u := (mem_neighborFinset _ _ _).mpr hab
            rw [hv, Finset.mem_singleton] at this
            exact this
          · left
            rw [ha_eq] at hab
            have : b ∈ G.neighborFinset v := (mem_neighborFinset _ _ _).mpr hab
            rw [hv_eq, Finset.mem_singleton] at this
            exact this
      rcases hstay p (Or.inl rfl) with rfl | rfl
      · exact hwu rfl
      · exact hwv rfl
  intro v
  rw [hreg v]
  exact hd_ge2

omit [DecidableEq V] in
/-- Every finite connected `2`-regular graph on `n ≥ 3` vertices is Hamiltonian
(`circumference G = Fintype.card V`). -/
theorem isHamiltonian_of_connected_two_regular
    (hconn : G.Connected) (hreg : IsKRegular G 2) (hn : 3 ≤ Fintype.card V) :
    IsHamiltonian G := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨L, hL⟩ := exists_simpleCycle_of_min_degree_ge_two (fun v => by rw [hreg v])
  -- Every vertex `x ∈ L` already has 2 distinct neighbors inside `L`, so all neighbors of `x`
  -- lie in `L` (since `G.degree x = 2`).
  have hclosed : ∀ x ∈ L, ∀ y, G.Adj x y → y ∈ L := by
    intro x hx y hxy
    obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hx
    let n := L.length
    have hn3 : 3 ≤ n := hL.1
    let iNext := (i + 1) % n
    let iPrev := (i + n - 1) % n
    have hiNext_lt : iNext < n := Nat.mod_lt _ (by omega)
    have hiPrev_lt : iPrev < n := Nat.mod_lt _ (by omega)
    have hiNext_ne_iPrev : iNext ≠ iPrev := by
      simp only [iNext, iPrev]
      intro heq
      have h1 : (i + 1) % n = (i + n - 1) % n := heq
      by_cases h0 : i = 0
      · subst h0
        rw [Nat.mod_eq_of_lt (by omega : 1 < n)] at h1
        have h2 : (0 + n - 1) % n = n - 1 := by
          simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        omega
      · have h2 : (i + n - 1) % n = i - 1 := by
          have : i + n - 1 = (i - 1) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        by_cases hlast : i + 1 < n
        · rw [Nat.mod_eq_of_lt hlast, h2] at h1; omega
        · have : i + 1 = n := by omega
          rw [this, Nat.mod_self, h2] at h1; omega
    have hadj_next : G.Adj x L[iNext] := by
      rw [← hi_eq]
      exact hL.2.2 ⟨i, hi_lt⟩
    have hadj_prev : G.Adj x L[iPrev] := by
      have hstep := hL.2.2 ⟨iPrev, hiPrev_lt⟩
      have hmod : (iPrev + 1) % L.length = i := by
        change (iPrev + 1) % n = i
        simp only [iPrev]
        by_cases h0 : i = 0
        · subst h0
          have h1 : (0 + n - 1) % n = n - 1 := by
            simp only [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have h2 : n - 1 + 1 = n := by omega
          simp [h2]
        · have h1 : (i + n - 1) % n = i - 1 := by
            have : i + n - 1 = (i - 1) + n := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have h2 : i - 1 + 1 = i := by omega
          rw [h2, Nat.mod_eq_of_lt hi_lt]
      have hget_eq : L[(iPrev + 1) % L.length]'(Nat.mod_lt _ (by omega)) = x := by
        simpa [hmod] using hi_eq
      rw [hget_eq] at hstep
      exact hstep.symm
    have hne_verts : L[iNext] ≠ L[iPrev] := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hL.2.1).mp heq
      exact hiNext_ne_iPrev this
    have hpair_sub : ({L[iNext], L[iPrev]} : Finset V) ⊆ G.neighborFinset x := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (mem_neighborFinset _ _ _).mpr hadj_next
      · exact (mem_neighborFinset _ _ _).mpr hadj_prev
    have hpair_eq : ({L[iNext], L[iPrev]} : Finset V) = G.neighborFinset x := by
      apply Finset.eq_of_subset_of_card_le hpair_sub
      rw [Finset.card_pair hne_verts]
      exact (hreg x).le
    have hy_in : y ∈ ({L[iNext], L[iPrev]} : Finset V) := by
      rw [hpair_eq]
      exact (mem_neighborFinset _ _ _).mpr hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
    rcases hy_in with rfl | rfl <;> exact List.getElem_mem _
  -- By connectedness, every vertex of `V` lies in `L`.
  have hall : ∀ v : V, v ∈ L := by
    have hLne : L ≠ [] := hL.toSimplePath.1
    let u₀ := L.head hLne
    have hu₀ : u₀ ∈ L := List.head_mem hLne
    intro v
    obtain ⟨p⟩ := hconn u₀ v
    have hwalk : ∀ {a b : V} (q : G.Walk a b), a ∈ L → b ∈ L := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a b c hab _ ih => intro ha; exact ih (hclosed a ha b hab)
    exact hwalk p hu₀
  have hlen : L.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hL.2.1]
    have huniv : L.toFinset = Finset.univ := by
      ext v
      simp [hall v]
    rw [huniv, Finset.card_univ]
  exact ⟨L, hL, hlen⟩

end StructuralTheorems

/-- For finite nonempty `V`, `IsCayleyGraph G` yields a regular subgroup of order
`Fintype.card V`. -/
theorem IsCayleyGraph.exists_subgroup_card_eq {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} (hcay : IsCayleyGraph G) :
    ∃ R : Subgroup (AutGroup G),
      Nat.card R = Fintype.card V ∧
      (∀ u v : V, ∃ σ ∈ R, σ.1 u = v) ∧
      (∀ σ ∈ R, σ ≠ 1 → ∀ u : V, σ.1 u ≠ u) := by
  obtain ⟨R, htrans, hfree⟩ := hcay
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let eval : R → V := fun g => g.1.1 v₀
  have hinj : Function.Injective eval := by
    intro g₁ g₂ heq
    apply Subtype.ext
    by_contra hne
    have hdiff_ne : g₂.1⁻¹ * g₁.1 ≠ 1 := by
      intro h1
      exact hne (eq_of_inv_mul_eq_one h1).symm
    have hdiff_mem : g₂.1⁻¹ * g₁.1 ∈ R := R.mul_mem (R.inv_mem g₂.2) g₁.2
    have hfix : (g₂.1⁻¹ * g₁.1).1 v₀ = v₀ := by
      change g₂.1.1⁻¹ (g₁.1.1 v₀) = v₀
      rw [show g₁.1.1 v₀ = g₂.1.1 v₀ from heq]
      exact g₂.1.1.symm_apply_apply v₀
    exact hfree _ hdiff_mem hdiff_ne v₀ hfix
  have hsurj : Function.Surjective eval := by
    intro v
    obtain ⟨σ, hσ, hσv⟩ := htrans v₀ v
    exact ⟨⟨σ, hσ⟩, hσv⟩
  have hcard : Nat.card R = Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.ofBijective eval ⟨hinj, hsurj⟩)
  exact ⟨R, hcard, htrans, hfree⟩

/-- **Chvátal Scattering / Path-Toughness Bound (Intersection Form):**
If `S : Finset V` separates `V \ S` into blocks labeled by `block : V → Fin m` (no edge of `G`
joins vertices of distinct blocks outside `S`), and a simple path `P` visits every block `b : Fin m`
at some vertex outside `S`, then `m ≤ (P.toFinset ∩ S).card + 1`. -/
theorem path_blocks_le_inter_cut_card_add_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {m : ℕ} (block : V → Fin m)
    (hsep : ∀ u v : V, u ∉ S → v ∉ S → G.Adj u v → block u = block v)
    {P : List V} (hP : IsSimplePath G P)
    (hvis : ∀ b : Fin m, ∃ v ∈ P, v ∉ S ∧ block v = b) :
    m ≤ (P.toFinset ∩ S).card + 1 := by
  classical
  by_cases hm0 : m = 0
  · omega
  · have hconst : ∀ (i j : ℕ) (hi : i < P.length) (hj : j < P.length),
        i ≤ j → (∀ k (hk : k < P.length), i ≤ k → k ≤ j → P[k]'hk ∉ S) →
        block (P[i]'hi) = block (P[j]'hj) := by
      intro i j
      induction j with
      | zero =>
        intro hi hj hij _
        have hi0 : i = 0 := by omega
        subst hi0; rfl
      | succ j ih =>
        intro hi hj hij hout
        by_cases hEq : i = j + 1
        · subst hEq; rfl
        · have hij' : i ≤ j := by omega
          have hj' : j < P.length := by omega
          have h1 := ih hi hj' hij' (fun k hk hki hkj => hout k hk hki (by omega))
          have hadj : G.Adj (P[j]'hj') (P[j + 1]'hj) := hP.2.2 j hj
          have h2 : block (P[j]'hj') = block (P[j + 1]'hj) :=
            hsep _ _ (hout j hj' hij' (by omega)) (hout (j + 1) hj hij le_rfl) hadj
          exact h1.trans h2
    have hex_idx : ∀ b : Fin m, ∃ i : Fin P.length, P[i.1]'i.2 ∉ S ∧ block (P[i.1]'i.2) = b := by
      intro b
      obtain ⟨v, hvP, hvS, hvb⟩ := hvis b
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvP
      exact ⟨⟨i, hi⟩, hvS, hvb⟩
    let idx : Fin m → Fin P.length := fun b => Classical.choose (hex_idx b)
    have hidx : ∀ b : Fin m, P[(idx b).1]'(idx b).2 ∉ S ∧ block (P[(idx b).1]'(idx b).2) = b :=
      fun b => Classical.choose_spec (hex_idx b)
    have hne_m : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let Iset : Finset ℕ := Finset.univ.image (fun b : Fin m => (idx b).1)
    have hIset_ne : Iset.Nonempty := hne_m.image _
    obtain ⟨b₀, _, hb₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem Iset hIset_ne)
    have hb₀_min : ∀ b : Fin m, (idx b₀).1 ≤ (idx b).1 := fun b => by
      rw [hb₀_eq]
      exact Finset.min'_le Iset (idx b).1 (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩)
    let cuts (b : Fin m) : Finset ℕ :=
      (Finset.range (idx b).1).filter (fun j => ∃ hj : j < P.length, P[j]'hj ∈ S)
    have hcuts_ne : ∀ b : Fin m, b ≠ b₀ → (cuts b).Nonempty := by
      intro b hb
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hlt : (idx b₀).1 ≤ (idx b).1 := hb₀_min b
      have hout : ∀ k (hk : k < P.length), (idx b₀).1 ≤ k → k ≤ (idx b).1 → P[k]'hk ∉ S := by
        intro k hk hlo hhi hmemS
        by_cases hkeq : k = (idx b).1
        · subst hkeq; exact (hidx b).1 hmemS
        · have hk_in : k ∈ cuts b :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk, hmemS⟩
          rw [hempty] at hk_in
          exact Finset.notMem_empty k hk_in
      have heq_b : block (P[(idx b₀).1]'(idx b₀).2) = block (P[(idx b).1]'(idx b).2) :=
        hconst (idx b₀).1 (idx b).1 (idx b₀).2 (idx b).2 hlt hout
      rw [(hidx b₀).2, (hidx b).2] at heq_b
      exact hb heq_b.symm
    let cutIdx (b : Fin m) : ℕ :=
      if h : b ≠ b₀ then (cuts b).max' (hcuts_ne b h) else 0
    have hcutIdx_mem : ∀ b : Fin m, b ≠ b₀ → cutIdx b ∈ cuts b := by
      intro b hb
      dsimp only [cutIdx]
      rw [dite_eq_left hb]
      exact Finset.max'_mem (cuts b) (hcuts_ne b hb)
    have hcutIdx_lt : ∀ b : Fin m, b ≠ b₀ → cutIdx b < (idx b).1 := fun b hb =>
      Finset.mem_range.mp (Finset.mem_filter.mp (hcutIdx_mem b hb)).1
    have hcutIdx_inS : ∀ b : Fin m, (hb : b ≠ b₀) →
        P[cutIdx b]'(lt_trans (hcutIdx_lt b hb) (idx b).2) ∈ S := by
      intro b hb
      obtain ⟨_, hmem⟩ := (Finset.mem_filter.mp (hcutIdx_mem b hb)).2
      exact hmem
    have hcutIdx_max : ∀ b : Fin m, (hb : b ≠ b₀) →
        ∀ k (hk : k < P.length), cutIdx b < k → k ≤ (idx b).1 → P[k]'hk ∉ S := by
      intro b hb k hk hgt hle hmemS
      by_cases hkeq : k = (idx b).1
      · subst hkeq; exact (hidx b).1 hmemS
      · have hk_in : k ∈ cuts b :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk, hmemS⟩
        have hle_max : k ≤ cutIdx b := by
          dsimp only [cutIdx]
          rw [dite_eq_left hb]
          exact Finset.le_max' (cuts b) k hk_in
        omega
    have hcard_le : ((Finset.univ : Finset (Fin m)).erase b₀).card ≤ (P.toFinset ∩ S).card := by
      refine Finset.card_le_card_of_injOn
        (fun b => if hb : b ≠ b₀ then P[cutIdx b]'(lt_trans (hcutIdx_lt b hb) (idx b).2)
          else P[(idx b₀).1]'(idx b₀).2) ?_ ?_
      · intro b hb
        have hbne : b ≠ b₀ := (Finset.mem_erase.mp (Finset.mem_coe.mp hb)).1
        dsimp only
        rw [dite_eq_left hbne]
        exact Finset.mem_coe.mpr (Finset.mem_inter.mpr
          ⟨List.mem_toFinset.mpr (List.getElem_mem _), hcutIdx_inS b hbne⟩)
      · intro b₁ hb₁ b₂ hb₂ heq
        have h1 : b₁ ≠ b₀ := (Finset.mem_erase.mp (Finset.mem_coe.mp hb₁)).1
        have h2 : b₂ ≠ b₀ := (Finset.mem_erase.mp (Finset.mem_coe.mp hb₂)).1
        dsimp only at heq
        rw [dite_eq_left h1, dite_eq_left h2] at heq
        have hidx_eq : cutIdx b₁ = cutIdx b₂ := (List.Nodup.getElem_inj_iff hP.2.1).mp heq
        rcases le_total (idx b₁).1 (idx b₂).1 with hle | hle
        · have hout : ∀ k (hk : k < P.length), (idx b₁).1 ≤ k → k ≤ (idx b₂).1 → P[k]'hk ∉ S :=
            fun k hk hlo hhi =>
              hcutIdx_max b₂ h2 k hk (by have := hcutIdx_lt b₁ h1; omega) hhi
          have hbe := hconst (idx b₁).1 (idx b₂).1 (idx b₁).2 (idx b₂).2 hle hout
          rw [(hidx b₁).2, (hidx b₂).2] at hbe
          exact hbe
        · have hout : ∀ k (hk : k < P.length), (idx b₂).1 ≤ k → k ≤ (idx b₁).1 → P[k]'hk ∉ S :=
            fun k hk hlo hhi =>
              hcutIdx_max b₁ h1 k hk (by have := hcutIdx_lt b₂ h2; omega) hhi
          have hbe := hconst (idx b₂).1 (idx b₁).1 (idx b₂).2 (idx b₁).2 hle hout
          rw [(hidx b₂).2, (hidx b₁).2] at hbe
          exact hbe.symm
    have her : ((Finset.univ : Finset (Fin m)).erase b₀).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ b₀), Finset.card_univ, Fintype.card_fin]
    omega

/-- **Chvátal Path-Toughness Bound:**
If deleting `S` leaves at least `m` pairwise-disconnected blocks all visited by a simple path `P`,
then `m ≤ S.card + 1`. -/
theorem path_blocks_le_cut_card_add_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {m : ℕ} (block : V → Fin m)
    (hsep : ∀ u v : V, u ∉ S → v ∉ S → G.Adj u v → block u = block v)
    {P : List V} (hP : IsSimplePath G P)
    (hvis : ∀ b : Fin m, ∃ v ∈ P, v ∉ S ∧ block v = b) :
    m ≤ S.card + 1 := by
  have h1 := path_blocks_le_inter_cut_card_add_one block hsep hP hvis
  have h2 : (P.toFinset ∩ S).card ≤ S.card := Finset.card_le_card Finset.inter_subset_right
  omega

/-- **Chvátal 1-Toughness Bound for Simple Cycles:**
If deleting `S` separates `V \ S` into `m ≥ 2` pairwise-disconnected blocks all visited by a simple
cycle `C`, then `m ≤ S.card`. -/
theorem cycle_blocks_le_cut_card {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {m : ℕ} (hm : 2 ≤ m) (block : V → Fin m)
    (hsep : ∀ u v : V, u ∉ S → v ∉ S → G.Adj u v → block u = block v)
    {C : List V} (hC : IsSimpleCycle G C)
    (hvis : ∀ b : Fin m, ∃ v ∈ C, v ∉ S ∧ block v = b) :
    m ≤ S.card := by
  have hne_inter : (C.toFinset ∩ S).Nonempty := by
    have h1 := path_blocks_le_inter_cut_card_add_one block hsep hC.toSimplePath hvis
    exact Finset.card_pos.mp (by omega)
  obtain ⟨s₀, hs₀⟩ := hne_inter
  obtain ⟨hs₀C, hs₀S⟩ := Finset.mem_inter.mp hs₀
  obtain ⟨r, hr, hs₀_eq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hs₀C)
  let C' := C.rotate r
  have hC' : IsSimpleCycle G C' := hC.rotate r
  have hpos : 0 < (C.rotate r).length := by rw [List.length_rotate]; have := hC.1; omega
  have hC'0 : C'[0]'(by have := hC'.1; omega) = s₀ := by
    change (C.rotate r)[0]'hpos = s₀
    rw [List.getElem_rotate]
    simpa [Nat.mod_eq_of_lt hr] using hs₀_eq
  let P := C'.drop 1
  have hP : IsSimplePath G P := hC'.toSimplePath.drop (by have := hC'.1; omega)
  have hs₀_notP : s₀ ∉ P := by
    cases hC'cons : C' with
    | nil => have := hC'.1; simp [hC'cons] at this
    | cons a tl =>
      have ha : a = s₀ := by
        have h0 := hC'0
        simp only [hC'cons, List.getElem_cons_zero] at h0
        exact h0
      have hnd := hC'.2.1
      rw [hC'cons, List.nodup_cons] at hnd
      have hPeq : P = tl := by simp [P, hC'cons]
      rw [hPeq, ← ha]
      exact hnd.1
  have hvisP : ∀ b : Fin m, ∃ v ∈ P, v ∉ S ∧ block v = b := by
    intro b
    obtain ⟨v, hvC, hvS, hvb⟩ := hvis b
    have hvC' : v ∈ C' := List.mem_rotate.mpr hvC
    have hvP : v ∈ P := by
      cases hC'cons : C' with
      | nil => simp [hC'cons] at hvC'
      | cons a tl =>
        have ha : a = s₀ := by
          have h0 := hC'0
          simp only [hC'cons, List.getElem_cons_zero] at h0
          exact h0
        rw [hC'cons] at hvC'
        rcases List.mem_cons.mp hvC' with rfl | htl
        · exact absurd (ha ▸ hs₀S) hvS
        · simpa [P, hC'cons] using htl
    exact ⟨v, hvP, hvS, hvb⟩
  have hbound := path_blocks_le_inter_cut_card_add_one block hsep hP hvisP
  have hsub : P.toFinset ∩ S ⊆ S.erase s₀ := by
    intro x hx
    obtain ⟨hxP, hxS⟩ := Finset.mem_inter.mp hx
    refine Finset.mem_erase.mpr ⟨?_, hxS⟩
    intro hxs
    subst hxs
    exact hs₀_notP (List.mem_toFinset.mp hxP)
  have hle_er : (P.toFinset ∩ S).card ≤ S.card - 1 := by
    have := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem hs₀S] at this
  have hSpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨s₀, hs₀S⟩
  omega

end LovaszVT
