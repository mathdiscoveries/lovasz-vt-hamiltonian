/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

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
public import Mathlib.Combinatorics.SimpleGraph.Trails
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Rotate
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.Sylow
public import Mathlib.SetTheory.Cardinal.Finite

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Frozen Palomar Statement Specification (`Challenge.lean`) for `LovaszVT`

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Defines the graph-theoretic predicates, invariants, operations, and concrete witness graphs over
Mathlib `SimpleGraph` only, and states all `49` compared theorems (Comparator ledger IDs `C1`–`C49`,
covering Paper Claims `1`–`21` of `22` audited paper claims, including all `13` general theorems
across Prongs 1, 2A, 2B, and 2C(2)).
Every definition below is copied verbatim from `LovaszVT`, with zero tactic blocks inside
definitions. `Solution.lean` re-exports `LovaszVT` with zero `sorry`, zero `native_decide`, and
standard Lean 4 axioms only.
-/

@[expose] public section

namespace LovaszVT

open Finset SimpleGraph

/-! ## Core Definitions (`LovaszVT.Basic`) -/

section Definitions

variable {V : Type*} (G : SimpleGraph V)

/-- A graph `G` is vertex-transitive if its automorphism group `G ≃g G` acts transitively on `V`. -/
def IsVertexTransitive : Prop :=
  ∀ u v : V, ∃ σ : G ≃g G, σ u = v

/-- A finite graph `G` is `d`-regular if every vertex has degree `d`. -/
def IsKRegular [Fintype V] [DecidableRel G.Adj] (d : ℕ) : Prop :=
  ∀ v : V, G.degree v = d

/-- A finite graph `G` is cubic if it is `3`-regular. -/
def IsCubic [Fintype V] [DecidableRel G.Adj] : Prop :=
  IsKRegular G 3

/-- A simple cycle in `G`, represented as its cyclic list of distinct vertices of length `≥ 3`. -/
def IsSimpleCycle (L : List V) : Prop :=
  3 ≤ L.length ∧ L.Nodup ∧
    ∀ i : Fin L.length, G.Adj (L[i.1]'i.2) (L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)))

/-- A simple path in `G`, represented as its nonempty list of distinct vertices. -/
def IsSimplePath (L : List V) : Prop :=
  L ≠ [] ∧ L.Nodup ∧
    ∀ (i : ℕ) (hi : i + 1 < L.length), G.Adj (L[i]'(Nat.lt_of_succ_lt hi)) (L[i + 1]'hi)

/-- `G` has a simple cycle of exact length `k`. -/
def HasCycleOfLength (k : ℕ) : Prop :=
  ∃ L : List V, IsSimpleCycle G L ∧ L.length = k

/-- `G` has a simple path on exactly `k` vertices. -/
def HasPathOfLength (k : ℕ) : Prop :=
  ∃ L : List V, IsSimplePath G L ∧ L.length = k

open Classical in
/-- The circumference `c(G)` of a finite graph `G`: maximum length of a simple cycle (`0` if
acyclic). -/
noncomputable def circumference [Fintype V] : ℕ :=
  ((Finset.range (Fintype.card V + 1)).filter (HasCycleOfLength G)).sup id

open Classical in
/-- The maximum number of vertices `lp_V(G)` on a simple path in a finite graph `G`. -/
noncomputable def longestPathOrder [Fintype V] : ℕ :=
  ((Finset.range (Fintype.card V + 1)).filter (HasPathOfLength G)).sup id

/-- A finite graph `G` is Hamiltonian if it has a spanning simple cycle of length `|V|`. -/
def IsHamiltonian [Fintype V] : Prop :=
  HasCycleOfLength G (Fintype.card V)

/-- A finite graph `G` is traceable if it has a spanning simple path on `|V|` vertices. -/
def IsTraceable [Fintype V] : Prop :=
  HasPathOfLength G (Fintype.card V)

/-- The automorphism group `Aut(G)` realized as a subgroup of `Equiv.Perm V`. -/
def AutGroup : Subgroup (Equiv.Perm V) where
  carrier := {σ : Equiv.Perm V | ∀ u v : V, G.Adj (σ u) (σ v) ↔ G.Adj u v}
  mul_mem' := fun hσ hτ u v => (hσ _ _).trans (hτ u v)
  one_mem' := fun _ _ => Iff.rfl
  inv_mem' := fun {σ} hσ u v =>
    Iff.intro
      (fun h =>
        Eq.mp (congr (congrArg G.Adj (σ.apply_symm_apply u)) (σ.apply_symm_apply v))
          ((hσ (σ⁻¹ u) (σ⁻¹ v)).mpr h))
      (fun h =>
        (hσ (σ⁻¹ u) (σ⁻¹ v)).mp
          (Eq.mpr (congr (congrArg G.Adj (σ.apply_symm_apply u)) (σ.apply_symm_apply v)) h))

/-- A graph `G` is arc-transitive if its automorphism group acts transitively on directed edges
(darts). -/
def IsArcTransitive : Prop :=
  ∀ d₁ d₂ : G.Dart, ∃ σ : G ≃g G, σ d₁.fst = d₂.fst ∧ σ d₁.snd = d₂.snd

/-- For nonempty `V` this is Sabidussi’s characterization of Cayley graphs by a regular subgroup
of `Aut(G)`. On the empty type the two action conditions below are vacuous. -/
def IsCayleyGraph : Prop :=
  ∃ R : Subgroup (AutGroup G),
    (∀ u v : V, ∃ σ ∈ R, σ.1 u = v) ∧
    (∀ σ ∈ R, σ ≠ 1 → ∀ u : V, σ.1 u ≠ u)

/-- Undirected edge-set `Finset (Sym2 V)` of a cyclic vertex list `C`. -/
def cycleEdgeFinset [DecidableEq V] (C : List V) : Finset (Sym2 V) :=
  (Finset.univ : Finset (Fin C.length)).image fun i =>
    s(C[i.1]'i.2, C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)))

end Definitions

/-! ## Menger Definitions (`LovaszVT.Menger`) -/

section ABPathsAndSeparators

variable {V : Type*} (G : SimpleGraph V) (A B : Finset V)

/-- A simple `(A, B)`-path in `G`: a simple path starting in `A` and ending in `B`. -/
def IsABPath (P : List V) : Prop :=
  IsSimplePath G P ∧ ∃ h : P ≠ [], P.head h ∈ A ∧ P.getLast h ∈ B

/-- An `(A, B)`-vertex-separator in `G`: a vertex set intersecting every `(A, B)`-path. -/
def IsABSeparator (S : Finset V) : Prop :=
  ∀ P : List V, IsABPath G A B P → ∃ v ∈ P, v ∈ S

end ABPathsAndSeparators

/-! ## Connectivity & Envelope Definitions (`LovaszVT.LongestCycleLaw`) -/

section LongestCycleDefs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A finite simple graph `G` is `k`-vertex-connected if `k < |V|` and deleting any `< k`
vertices leaves a preconnected induced subgraph. -/
def IsKVertexConnected (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce (Sᶜ : Set V)).Preconnected

end LongestCycleDefs

/-- The elementary separator upper bound `s_elem(k)` of Theorem 1:
`s_elem 3 = 9`, `s_elem 4 = 18`, and `s_elem k = k * (k + 1)` for `k ≥ 5`. -/
def sElem (k : ℕ) : ℕ :=
  if k = 3 then 9
  else if k = 4 then 18
  else k * (k + 1)

/-- Exact integer ceiling of `√m`: smallest `c : ℕ` with `m ≤ c^2`. -/
def ceilSqrt (m : ℕ) : ℕ :=
  if m = 0 then 0 else Nat.sqrt (m - 1) + 1

/-- Exact integer ceiling of `a / b` (for `b > 0`). -/
def ceilDiv (a b : ℕ) : ℕ :=
  (a + b - 1) / b

/-- Babai's (1979) universal vertex-transitive longest-cycle bound `min(n, ⌈√(3n)⌉)`. -/
def babaiBound (n : ℕ) : ℕ :=
  min n (ceilSqrt (3 * n))

/-- Single-`k` candidate for the Theorem 1 envelope `B_new(n)`. -/
def newCand (n k : ℕ) : ℕ :=
  max (ceilSqrt (k * n)) (ceilDiv (2 * n) (sElem k))

/-- Single-`k` candidate for DeVos's (2023) elementary envelope. -/
def devosCand (n k : ℕ) : ℕ :=
  max (ceilSqrt (k * n)) (ceilDiv n (k * (k + 1)))

/-- Theorem 1's sharpened finite-`n` universal envelope `B_new(n)`. -/
def bNew (n : ℕ) : ℕ :=
  ((Finset.Icc 3 (n + 3)).image (newCand n)).fold min n id

/-- DeVos's (2023) elementary finite-`n` envelope. -/
def bDevos (n : ℕ) : ℕ :=
  ((Finset.Icc 3 (n + 3)).image (devosCand n)).fold min n id

/-! ## Clique Replacement & Supereulerian Definitions (`LovaszVT.CubicTruncation`, `LovaszVT.CliqueReplacement`) -/

section CliqueReplacementDef

variable {V : Type*} (G : SimpleGraph V)

/-- The canonical `d`-clique replacement `K(G)` on the darts (incidences / flags) of `G`. -/
def CliqueReplacement : SimpleGraph G.Dart where
  Adj d₁ d₂ := d₁ ≠ d₂ ∧ (d₁.fst = d₂.fst ∨ d₁ = d₂.symm)
  symm := ⟨fun _ d₂ h =>
    ⟨h.1.symm, h.2.elim (fun he => Or.inl he.symm)
      (fun hs => Or.inr ((congrArg (fun d : G.Dart => d.symm) hs).trans (Dart.symm_symm d₂)).symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- For cubic graphs, `TriangleTruncation G` is the `3`-clique replacement `CliqueReplacement G`. -/
abbrev TriangleTruncation : SimpleGraph G.Dart := CliqueReplacement G

instance instDecidableRelCliqueReplacement [DecidableEq V] :
    DecidableRel (CliqueReplacement G).Adj :=
  fun d₁ d₂ => inferInstanceAs (Decidable (d₁ ≠ d₂ ∧ (d₁.fst = d₂.fst ∨ d₁ = d₂.symm)))

end CliqueReplacementDef

section SupereulerianDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- Every vertex of `H` has even degree. -/
def AllEvenDegree (H : SimpleGraph V) : Prop :=
  ∀ v : V, Even (H.degree v)

/-- A graph `G` is supereulerian if it contains a connected spanning subgraph `H ≤ G` in which
every vertex has even degree. -/
def IsSupereulerian (G : SimpleGraph V) : Prop :=
  ∃ H : SimpleGraph V, H ≤ G ∧ H.Connected ∧ AllEvenDegree H

end SupereulerianDefs

section EdgeCutDefs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The edge boundary `∂_G(A)` of a vertex subset `A`. -/
def edgeBoundary (A : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∃ u ∈ A, ∃ v ∉ A, e = s(u, v))

/-- A finite simple graph `G` is `k`-edge-cut-connected if every nonempty proper cut has at least
`k` crossing edges. -/
def IsKEdgeCutConnected (k : ℕ) : Prop :=
  ∀ A : Finset V, A.Nonempty → A ≠ Finset.univ → k ≤ (edgeBoundary G A).card

end EdgeCutDefs

/-! ## Concrete Witness Graph Definitions (`LovaszVT.NonCayleyExtremals`, `LovaszVT.Hardening`) -/

/-- Boolean adjacency of the Generalized Petersen graph `GP(n, k)` on `Fin (2 * n)`. -/
def gpAdjBool (n k : ℕ) (u v : Fin (2 * n)) : Bool :=
  if u.1 == v.1 then false
  else if u.1 < n && v.1 < n then
    ((u.1 + 1) % n == v.1) || ((v.1 + 1) % n == u.1)
  else if u.1 < n && n ≤ v.1 then
    u.1 + n == v.1
  else if n ≤ u.1 && v.1 < n then
    v.1 + n == u.1
  else
    let a := u.1 - n
    let b := v.1 - n
    ((a + k) % n == b) || ((b + k) % n == a)

/-- The Generalized Petersen graph `GP(n, k)` as a Mathlib `SimpleGraph (Fin (2 * n))`. -/
def GenPetersen (n k : ℕ) : SimpleGraph (Fin (2 * n)) where
  Adj u v := u ≠ v ∧ (gpAdjBool n k u v = true ∨ gpAdjBool n k v u = true)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelGenPetersen (n k : ℕ) : DecidableRel (GenPetersen n k).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ (gpAdjBool n k u v = true ∨ gpAdjBool n k v u = true)))

/-- The Petersen graph `GP(5, 2)` on `Fin 10`. -/
abbrev Petersen : SimpleGraph (Fin 10) := GenPetersen 5 2

/-- The 15 edges of the Petersen graph in lexicographic order. -/
def petersenEdgeList : Fin 15 → Fin 10 × Fin 10 :=
  ![(0, 1), (0, 4), (0, 5), (1, 2), (1, 6), (2, 3), (2, 7), (3, 4), (3, 8), (4, 9),
    (5, 7), (5, 8), (6, 8), (6, 9), (7, 9)]

/-- Boolean adjacency of `LinePetersen`: two distinct edges of Petersen sharing an endpoint. -/
def lpAdjBool (i j : Fin 15) : Bool :=
  if i == j then false
  else
    let e1 := petersenEdgeList i
    let e2 := petersenEdgeList j
    (e1.1 == e2.1) || (e1.1 == e2.2) || (e1.2 == e2.1) || (e1.2 == e2.2)

/-- The Line Graph of the Petersen graph on `Fin 15` (`n = 15, d = 4`, non-Cayley VT). -/
def LinePetersen : SimpleGraph (Fin 15) where
  Adj i j := i ≠ j ∧ (lpAdjBool i j = true ∨ lpAdjBool j i = true)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelLinePetersen : DecidableRel LinePetersen.Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ (lpAdjBool i j = true ∨ lpAdjBool j i = true)))

/-- Boolean adjacency for the Coxeter graph on `Fin 28`. -/
def coxeterAdjBool (u v : Fin 28) : Bool :=
  if u.1 == v.1 then false
  else if u.1 < 21 && v.1 < 21 then
    let ru := u.1 / 7
    let rv := v.1 / 7
    if ru == rv then
      let step := ru + 1
      let iu := u.1 % 7
      let iv := v.1 % 7
      ((iu + step) % 7 == iv) || ((iv + step) % 7 == iu)
    else false
  else if u.1 < 21 && 21 ≤ v.1 then
    u.1 % 7 == v.1 - 21
  else if 21 ≤ u.1 && v.1 < 21 then
    v.1 % 7 == u.1 - 21
  else false

/-- The Coxeter graph on `Fin 28` (`3`-regular, girth `7`, `c = 27`). -/
def Coxeter : SimpleGraph (Fin 28) where
  Adj u v := u ≠ v ∧ (coxeterAdjBool u v = true ∨ coxeterAdjBool v u = true)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelCoxeter : DecidableRel Coxeter.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ (coxeterAdjBool u v = true ∨ coxeterAdjBool v u = true)))

/-- Boolean adjacency of `G17`: connected `4`-regular non-Hamiltonian graph on `Fin 17`. -/
def g17AdjBool (u v : Fin 17) : Bool :=
  if u.1 == v.1 then false
  else if (u.1 == 0 && v.1 == 1) || (u.1 == 1 && v.1 == 0) then true
  else if u.1 == 0 then v.1 == 2 || v.1 == 7 || v.1 == 12
  else if v.1 == 0 then u.1 == 2 || u.1 == 7 || u.1 == 12
  else if u.1 == 1 then v.1 == 3 || v.1 == 8 || v.1 == 13
  else if v.1 == 1 then u.1 == 3 || u.1 == 8 || u.1 == 13
  else
    let lu := (u.1 - 2) / 5
    let lv := (v.1 - 2) / 5
    let ou := (u.1 - 2) % 5
    let ov := (v.1 - 2) % 5
    (lu == lv) && !((ou == 0 && ov == 1) || (ou == 1 && ov == 0))

/-- Connected `4`-regular non-Hamiltonian graph `G17` on `Fin 17`. -/
def G17 : SimpleGraph (Fin 17) where
  Adj u v := u ≠ v ∧ (g17AdjBool u v = true ∨ g17AdjBool v u = true)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelG17 : DecidableRel G17.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ (g17AdjBool u v = true ∨ g17AdjBool v u = true)))

/-- Boolean adjacency of `B14`: connected `5`-regular bridged graph on `Fin 14`. -/
def b14AdjBool (u v : Fin 14) : Bool :=
  if u.1 == v.1 then false
  else if (u.1 == 0 && v.1 == 7) || (u.1 == 7 && v.1 == 0) then true
  else
    let su := u.1 / 7
    let sv := v.1 / 7
    let ou := u.1 % 7
    let ov := v.1 % 7
    (su == sv) &&
      !((ou == 0 && ov == 1) || (ou == 1 && ov == 0) ||
        (ou == 0 && ov == 2) || (ou == 2 && ov == 0) ||
        (ou == 3 && ov == 4) || (ou == 4 && ov == 3) ||
        (ou == 5 && ov == 6) || (ou == 6 && ov == 5))

/-- Connected `5`-regular bridged graph `B14` on `Fin 14`. -/
def B14 : SimpleGraph (Fin 14) where
  Adj u v := u ≠ v ∧ (b14AdjBool u v = true ∨ b14AdjBool v u = true)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelB14 : DecidableRel B14.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ (b14AdjBool u v = true ∨ b14AdjBool v u = true)))

/-- Boolean adjacency of `G26`: connected `5`-regular non-traceable graph on `Fin 26`. -/
def g26AdjBool (u v : Fin 26) : Bool :=
  if u.1 == v.1 then false
  else if (u.1 == 0 && v.1 == 1) || (u.1 == 1 && v.1 == 0) then true
  else if u.1 == 0 then v.1 == 2 || v.1 == 8 || v.1 == 14 || v.1 == 20
  else if v.1 == 0 then u.1 == 2 || u.1 == 8 || u.1 == 14 || u.1 == 20
  else if u.1 == 1 then v.1 == 3 || v.1 == 9 || v.1 == 15 || v.1 == 21
  else if v.1 == 1 then u.1 == 3 || u.1 == 9 || u.1 == 15 || u.1 == 21
  else
    let lu := (u.1 - 2) / 6
    let lv := (v.1 - 2) / 6
    let ou := (u.1 - 2) % 6
    let ov := (v.1 - 2) % 6
    (lu == lv) && !((ou == 0 && ov == 1) || (ou == 1 && ov == 0))

/-- Non-traceable `5`-regular graph `G26` on `Fin 26` that heals under `5`-clique replacement. -/
def G26 : SimpleGraph (Fin 26) where
  Adj u v := u ≠ v ∧ (g26AdjBool u v = true ∨ g26AdjBool v u = true)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelG26 : DecidableRel G26.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ (g26AdjBool u v = true ∨ g26AdjBool v u = true)))

/-! ## Compared Theorems (49 Comparator Theorems `C1`–`C49` Covering Paper Claims `1`–`21`) -/

universe u

/-- **C1 (Paper Claim 1) — Menger's Vertex-Transversal Theorem (Menger 1927):**
If every `(A, B)`-vertex-separator in a finite simple graph `G` has size at least `k`, then `G`
contains `k` pairwise vertex-disjoint simple `(A, B)`-paths. -/
theorem menger_vertex_transversal :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) (k : ℕ),
      (∀ S : Finset V, IsABSeparator G A B S → k ≤ S.card) →
      ∃ Ps : Fin k → List V,
        (∀ i, IsABPath G A B (Ps i)) ∧
        (∀ i j, i ≠ j → List.Disjoint (Ps i) (Ps j)) := by
  sorry

/-- **C2 (Paper Claim 2) — Lemma 1.1 (Transitive Hitting Lower Bound):**
Let `A, B` be vertex subsets of a finite nonempty vertex-transitive simple graph `G` and `r` a
natural number. If `|A ∩ σ(B)| ≥ r` for every automorphism `σ`, then `r * |V| ≤ |A| * |B|`. -/
theorem transitive_hitting_card_mul_ge {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Nonempty V] (hvt : IsVertexTransitive G) (A B : Finset V) (r : ℕ)
    (hhit : ∀ σ : G ≃g G, r ≤ (A ∩ B.image σ).card) :
    r * Fintype.card V ≤ A.card * B.card := by
  sorry

/-- **C3 (Paper Claim 3) — Lemma 1.2 (Watkins 1970):**
Every finite connected vertex-transitive simple graph `G` of minimum degree at least `3` is
`3`-vertex-connected (`κ(G) ≥ 3`). -/
theorem vt_three_connected {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hconn : G.Connected) (hvt : IsVertexTransitive G)
    (hdeg : ∀ v : V, 3 ≤ G.degree v) : IsKVertexConnected G 3 := by
  sorry

/-- **C4 (Paper Claim 4) — Lemma 1.3 (Two-Longest-Cycle Intersection, DeVos 2023):**
In a `3`-connected finite graph `G`, any two longest cycles `C₁, C₂` with distinct vertex sets
intersect in at least `3` vertices. -/
theorem two_longest_cycles_inter_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h3 : IsKVertexConnected G 3)
    {C₁ C₂ : List V} (hC₁ : IsSimpleCycle G C₁) (hC₂ : IsSimpleCycle G C₂)
    (ht₁ : C₁.length = circumference G) (ht₂ : C₂.length = circumference G)
    (hne_set : C₁.toFinset ≠ C₂.toFinset) :
    3 ≤ (C₁.toFinset ∩ C₂.toFinset).card := by
  sorry

/-- **C5 (Paper Claim 5) — Lemma 1.4 (Bounded Two-Hit Hitting Set for Longest Cycles):**
For a minimum-intersection pair `C₁, C₂` of distinct-vertex-set longest cycles in a `3`-connected
finite graph `G`, `k = |V(C₁) ∩ V(C₂)| ≥ 3` and there exists a hitting set `B` (constructed
internally from a Menger separator in the common-vertex-deleted graph; the compared statement
asserts the size-bounded two-hit hitting-set guarantee) with `|B| ≤ sElem k` meeting every
longest cycle `C₃` in at least `2` vertices. -/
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
  sorry

/-- **C6 (Paper Claim 6) — Theorem 1 (Universal Constant-Free Longest-Cycle Law):**
Every finite connected vertex-transitive simple graph `G` on `n ≥ 3` vertices satisfies both
`5 * n^3 ≤ 3 * c(G)^5` and `bNew n ≤ c(G)`. -/
theorem theorem1A_universal_3c5_ge_5n3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hvt : IsVertexTransitive G) (hn : 3 ≤ Fintype.card V) :
    5 * Fintype.card V ^ 3 ≤ 3 * circumference G ^ 5 ∧ bNew (Fintype.card V) ≤ circumference G := by
  sorry

/-- **C7 (Paper Claim 7) — Theorem 1 Tightness (Unique Boundary Equality):**
Over all integers `k ≥ 3, n ≥ 1, t ≥ 1` with `k * n ≤ t^2` and `2 * n ≤ sElem k * t`, equality
`3 * t^5 = 5 * n^3` holds if and only if `(k, n, t) = (5, 1125, 75)`. -/
theorem theorem1A_unique_equality_1125 {k n t : ℕ} (hk : 3 ≤ k) (hn : 1 ≤ n) (ht : 1 ≤ t)
    (h1 : k * n ≤ t ^ 2) (h2 : 2 * n ≤ sElem k * t) :
    3 * t ^ 5 = 5 * n ^ 3 ↔ k = 5 ∧ n = 1125 ∧ t = 75 := by
  sorry

/-- **C8 (Paper Claim 8a) — Exact Babai Crossover (`n = 64`) & Tightness Witness (`n = 1125`):**
`bNew n = babaiBound n` for `3 ≤ n ≤ 63`, `bNew 64 = 15 > 14 = babaiBound 64`, `bDevos 444 = 37`,
`bDevos 445 = 38 > 37`, and `bNew 1125 = 75` with `3 * 75^5 = 5 * 1125^3`. -/
theorem theorem1A_babai_crossover_64 :
    (∀ n : Fin 64, 3 ≤ n.1 → bNew n.1 = babaiBound n.1) ∧
    bNew 64 = 15 ∧ babaiBound 64 = 14 ∧
    bDevos 444 = 37 ∧ babaiBound 444 = 37 ∧
    bDevos 445 = 38 ∧ babaiBound 445 = 37 ∧
    bNew 1125 = 75 ∧ 3 * 75 ^ 5 = 5 * 1125 ^ 3 := by
  sorry

/-- **C9 (Paper Claim 8b) — Exact Universal DeVos-vs-Babai Crossover (`n = 445`; DeVos 2023, Babai 1979):**
`bDevos n = babaiBound n` for all `3 ≤ n ≤ 444`, and `bDevos 445 = 38 > 37 = babaiBound 445`. -/
theorem theorem1A_devos_crossover_445 :
    (∀ n : Fin 445, 3 ≤ n.1 → bDevos n.1 = babaiBound n.1) ∧
    bDevos 445 = 38 ∧ babaiBound 445 = 37 := by
  sorry

/-- **C10 (Paper Claim 9a) — Theorem 2 (Exact Cubic Triangle-Truncation Circumference Law):**
For every finite nonempty cubic simple graph `G`, `c(T(G)) = 3 * c(G)`. -/
theorem cubic_truncation_circumference_eq_three_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] (hcubic : IsCubic G) :
    circumference (TriangleTruncation G) = 3 * circumference G := by
  sorry

/-- **C11 (Paper Claim 9b) — Theorem 2 (Cubic Truncation Hamiltonicity Equivalence):**
For every finite nonempty cubic simple graph `G`, `T(G)` is Hamiltonian iff `G` is Hamiltonian. -/
theorem cubic_truncation_isHamiltonian_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] (hcubic : IsCubic G) :
    IsHamiltonian (TriangleTruncation G) ↔ IsHamiltonian G := by
  sorry

/-- **C12 (Paper Claim 9c) — Theorem 2 (Exact Cubic Triangle-Truncation Longest-Path Law):**
For every finite nonempty cubic simple graph `G`, `lp_V(T(G)) = 3 * lp_V(G)`. -/
theorem cubic_truncation_longestPathOrder_eq_three_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] (hcubic : IsCubic G) :
    longestPathOrder (TriangleTruncation G) = 3 * longestPathOrder G := by
  sorry

/-- **C13 (Paper Claim 9d) — Theorem 2 (Cubic Truncation Traceability Equivalence):**
For every finite nonempty cubic simple graph `G`, `T(G)` is traceable iff `G` is traceable. -/
theorem cubic_truncation_isTraceable_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] (hcubic : IsCubic G) :
    IsTraceable (TriangleTruncation G) ↔ IsTraceable G := by
  sorry

/-- **C14 (Paper Claim 10a) — Petersen Graph is Cubic.** -/
theorem petersen_isCubic : IsCubic Petersen := by
  sorry

/-- **C15 (Paper Claim 10b) — Petersen Graph is Vertex-Transitive.** -/
theorem petersen_isVertexTransitive : IsVertexTransitive Petersen := by
  sorry

/-- **C16 (Paper Claim 10c) — Petersen Graph is Connected.** -/
theorem petersen_connected : Petersen.Connected := by
  sorry

/-- **C17 (Paper Claim 10d) — Petersen Graph has Exact Girth `5`.** -/
theorem petersen_girth_five :
    (∀ a b c : Fin 10, ¬ (Petersen.Adj a b ∧ Petersen.Adj b c ∧ Petersen.Adj c a)) ∧
    (∀ a b c d : Fin 10, a ≠ c → b ≠ d →
      ¬ (Petersen.Adj a b ∧ Petersen.Adj b c ∧ Petersen.Adj c d ∧ Petersen.Adj d a)) ∧
    HasCycleOfLength Petersen 5 := by
  sorry

/-- **C18 (Paper Claim 10e) — Petersen Graph is Non-Hamiltonian.** -/
theorem petersen_not_hamiltonian : ¬ IsHamiltonian Petersen := by
  sorry

/-- **C19 (Paper Claim 10f) — Exact Circumference of Petersen (`c = 9`).** -/
theorem petersen_circumference_eq_nine : circumference Petersen = 9 := by
  sorry

/-- **C20 (Paper Claim 10g) — Exact Longest-Path Order of Petersen (`lp_V = 10`).** -/
theorem petersen_longestPathOrder_eq_ten : longestPathOrder Petersen = 10 := by
  sorry

/-- **C21 (Paper Claim 10h) — Truncated Petersen (`n = 30`) Exact Invariants (`c = 27`, non-Hamiltonian, traceable).** -/
theorem truncPetersen_invariants :
    Fintype.card Petersen.Dart = 30 ∧
    circumference (TriangleTruncation Petersen) = 27 ∧
    ¬ IsHamiltonian (TriangleTruncation Petersen) ∧
    longestPathOrder (TriangleTruncation Petersen) = 30 ∧
    IsTraceable (TriangleTruncation Petersen) := by
  sorry

/-- **C22 (Paper Claim 11a) — Coxeter Graph is Vertex-Transitive.** -/
theorem coxeter_isVertexTransitive : IsVertexTransitive Coxeter := by
  sorry

/-- **C23 (Paper Claim 11b) — Coxeter Graph is Connected.** -/
theorem coxeter_connected : Coxeter.Connected := by
  sorry

/-- **C24 (Paper Claim 11c) — Exact Unconditional Coxeter (`n = 28`, `c = 27`) & Truncated Coxeter (`n = 84`,
`c = 81`) Profile (Tutte 1960).** -/
theorem coxeter_and_truncCoxeter_exact :
    IsCubic Coxeter ∧
    Fintype.card Coxeter.Dart = 84 ∧
    ¬ IsHamiltonian Coxeter ∧
    circumference Coxeter = 27 ∧
    longestPathOrder Coxeter = 28 ∧
    IsTraceable Coxeter ∧
    ¬ IsHamiltonian (TriangleTruncation Coxeter) ∧
    circumference (TriangleTruncation Coxeter) = 81 ∧
    longestPathOrder (TriangleTruncation Coxeter) = 84 ∧
    IsTraceable (TriangleTruncation Coxeter) := by
  sorry

/-- **C25 (Paper Claim 12) — Theorem 3(1) (Supereulerian Equivalence; Harary–Nash-Williams 1965, Alspach–Dobson 2015):**
For every finite `d`-regular graph `G` (`d ≥ 3, |V| ≥ 2`), `CliqueReplacement G` is Hamiltonian iff
`G` is supereulerian. -/
theorem cliqueReplacement_hamiltonian_iff_supereulerian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hd : 3 ≤ d) (hreg : IsKRegular G d) (hn : 2 ≤ Fintype.card V) :
    IsHamiltonian (CliqueReplacement G) ↔ IsSupereulerian G := by
  sorry

/-- **C26 (Paper Claim 13) — Theorem 3(2) (Universal Even-Degree Healing):**
Every finite connected `2m`-regular simple graph `G` (`m ≥ 2`) has Hamiltonian `CliqueReplacement G`. -/
theorem cliqueReplacement_even_regular_hamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (hm : 2 ≤ m)
    (hconn : G.Connected) (hreg : IsKRegular G (2 * m)) :
    IsHamiltonian (CliqueReplacement G) := by
  sorry

/-- **C27 (Paper Claim 14a) — Mader's Theorem (Mader 1971):**
Every finite connected vertex-transitive `d`-regular simple graph is `d`-edge-cut-connected. -/
theorem mader_vt_edge_connectivity {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hconn : G.Connected) (hvt : IsVertexTransitive G) (hreg : IsKRegular G d) :
    IsKEdgeCutConnected G d := by
  sorry

/-- **C28 (Paper Claim 14b) — 4-Edge-Cut-Connectivity Sufficient Corollary of Nash-Williams–Tutte Tree-Packing
(`k = 2`; Nash-Williams 1961, Tutte 1961):**
Every finite nonempty `4`-edge-cut-connected simple graph contains two edge-disjoint spanning
trees (a sufficient corollary of the full partition characterization, which also covers graphs
such as `K_4` with minimum edge cut `3`). -/
theorem exists_two_edge_disjoint_spanning_trees {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (h4 : IsKEdgeCutConnected G 4) :
    ∃ T₁ T₂ : SimpleGraph V, T₁ ≤ G ∧ T₂ ≤ G ∧ T₁.IsTree ∧ T₂.IsTree ∧
      Disjoint T₁.edgeSet T₂.edgeSet := by
  sorry

/-- **C29 (Paper Claim 14c) — Jaeger's Parity-Forest Theorem (Jaeger 1979):**
Every finite simple graph containing two edge-disjoint spanning trees is supereulerian. -/
theorem jaeger_supereulerian_of_two_spanning_trees {V : Type*} [Fintype V]
    {G T₁ T₂ : SimpleGraph V} (hT₁G : T₁ ≤ G) (hT₂G : T₂ ≤ G) (hT₁ : T₁.IsTree)
    (hT₂ : T₂.IsTree) (hdisj : Disjoint T₁.edgeSet T₂.edgeSet) : IsSupereulerian G := by
  sorry

/-- **C30 (Paper Claim 14d) — Theorem 3(3) (Unconditional `d ≥ 4` Connected VT Clique-Replacement Healing):**
Every finite connected vertex-transitive simple graph of valency `d ≥ 4` has Hamiltonian
`CliqueReplacement G`. -/
theorem vt_deg_ge_four_cliqueReplacement_hamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 4 ≤ d)
    (hconn : G.Connected) (hvt : IsVertexTransitive G) (hreg : IsKRegular G d) :
    IsHamiltonian (CliqueReplacement G) := by
  sorry

/-- **C31 (Paper Claim 15a) — Theorem 3(3) Automorphism Scope (Alspach–Dobson 2015):**
For every finite simple graph `G` of minimum degree at least `3`,
`AutGroup (CliqueReplacement G) ≃* AutGroup G`. -/
theorem cliqueReplacement_aut_equiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, 3 ≤ G.degree v) :
    Nonempty (AutGroup (CliqueReplacement G) ≃* AutGroup G) := by
  sorry

/-- **C32 (Paper Claim 15b) — Theorem 3(3) Vertex-Transitivity Scope (Alspach–Dobson 2015):**
For every finite simple graph `G` of minimum degree at least `3`, `CliqueReplacement G` is
vertex-transitive if and only if `G` is arc-transitive. -/
theorem cliqueReplacement_isVertexTransitive_iff_isArcTransitive {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, 3 ≤ G.degree v) :
    IsVertexTransitive (CliqueReplacement G) ↔ IsArcTransitive G := by
  sorry

/-- **C33 (Paper Claim 16) — Theorem 3(4) Non-Healing `5`-Regular Witness (`B14`):**
Exports that `B14` is `5`-regular (`|Dart| = 70`), not supereulerian, and `CliqueReplacement B14`
is not Hamiltonian. By construction (`b14AdjBool`), `B14` is connected with bridge `(0, 7)`
(the proof in `LovaszVT/NonCayleyExtremals.lean` uses this singleton edge boundary internally to
refute supereulerianity). -/
theorem b14_bridged_not_hamiltonian :
    IsKRegular B14 5 ∧ Fintype.card B14.Dart = 70 ∧
    ¬ IsSupereulerian B14 ∧ ¬ IsHamiltonian (CliqueReplacement B14) := by
  sorry

/-- **C34 (Paper Claim 17) — Theorem 3(4) Even Healing Contrast Witness (`G17`, Chvátal 1973):**
`G17` is `4`-regular, connected, non-Hamiltonian with `c(G17) = 12`, and heals under
`4`-clique replacement to a Hamiltonian graph on `68` vertices. -/
theorem g17_nonhamiltonian_heals_under_cliqueReplacement :
    IsKRegular G17 4 ∧ G17.Connected ∧ ¬ IsHamiltonian G17 ∧ circumference G17 = 12 ∧
    Fintype.card G17.Dart = 68 ∧ IsHamiltonian (CliqueReplacement G17) := by
  sorry

/-- **C35 (Paper Claim 18) — Theorem 3(4) Odd Non-Traceable Healing Witness (`G26`, Chvátal 1973):**
`G26` is `5`-regular, connected, non-traceable, supereulerian, and heals under `5`-clique
replacement to a Hamiltonian graph on `130` vertices. -/
theorem g26_nontraceable_heals_under_cliqueReplacement :
    IsKRegular G26 5 ∧ G26.Connected ∧ ¬ IsTraceable G26 ∧ IsSupereulerian G26 ∧
    Fintype.card G26.Dart = 130 ∧ IsHamiltonian (CliqueReplacement G26) := by
  sorry

/-- **C36 (Paper Claim 19a) — Petersen `S_5` Non-Cayley Obstruction:**
No subgroup `R ≤ S_5` of order `10` acts freely on the `2`-element subsets of `Fin 5`. -/
theorem s5_no_regular_subgroup_order_10 (R : Subgroup (Equiv.Perm (Fin 5)))
    (hcard : Nat.card R = 10) :
    ¬ (∀ σ ∈ R, σ ≠ 1 → ∀ s : Finset (Fin 5), s.card = 2 → s.image σ ≠ s) := by
  sorry

/-- **C37 (Paper Claim 19b) — Truncated Petersen `S_5` Non-Cayley Obstruction:**
`S_5` contains no subgroup of order `30`. -/
theorem s5_no_subgroup_order_30 (R : Subgroup (Equiv.Perm (Fin 5))) :
    Nat.card R ≠ 30 := by
  sorry

/-- **C38 (Paper Claim 19c) — Order-`336` Sylow-`7` Obstruction:**
Any finite group of order `336` whose Sylow-`7` subgroups have normalizers of order `42` has no
subgroup of order `28` and no subgroup of order `84`. -/
theorem group336_no_subgroup_order_28_or_84 {G : Type*} [Group G] [Fintype G]
    (hG : Fintype.card G = 336)
    (hnorm : ∀ P : Sylow 7 G, Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) = 42)
    (R : Subgroup G) :
    Nat.card R ≠ 28 ∧ Nat.card R ≠ 84 := by
  sorry

/-- **C39 (Paper Claim 19d) — Exact Automorphism Order of `Coxeter` (`|Aut(Coxeter)| = 336`).** -/
theorem coxeter_aut_card_eq_336 : Nat.card (AutGroup Coxeter) = 336 := by
  sorry

/-- **C40 (Paper Claim 19e) — Exact Sylow-`7` Normalizer Order in `Aut(Coxeter)` (`|N(P_7)| = 42`).** -/
theorem coxeter_sylow7_normalizer_card_eq_42 :
    ∀ P : Sylow 7 (AutGroup Coxeter),
      Nat.card (Subgroup.normalizer ((P : Subgroup (AutGroup Coxeter)) : Set (AutGroup Coxeter))) = 42 := by
  sorry

/-- **C41 (Paper Claim 19f) — Theorem 4(1) (Graph-Level Non-Cayleyness of All Four Nontrivial Sporadic VT Graphs):**
None of `Petersen`, `TriangleTruncation Petersen`, `Coxeter`, or `TriangleTruncation Coxeter` is
a Cayley graph. -/
theorem sporadics_not_cayley :
    ¬ IsCayleyGraph Petersen ∧
    ¬ IsCayleyGraph (TriangleTruncation Petersen) ∧
    ¬ IsCayleyGraph Coxeter ∧
    ¬ IsCayleyGraph (TriangleTruncation Coxeter) := by
  sorry

/-- **C42 (Paper Claim 20a) — Valid Generalized Petersen Graphs are Cubic.** -/
theorem genPetersen_isCubic {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : 2 * k < n) :
    IsCubic (GenPetersen n k) := by
  sorry

/-- **C43 (Paper Claim 20b) — Generalized Petersen Alspach Parameter Isomorphism:**
`GP(6m + 5, 2) ≃g GP(6m + 5, 3m + 2)` for every `m : ℕ`. -/
theorem genPetersen_alspach_iso_exists (m : ℕ) :
    Nonempty (GenPetersen (6 * m + 5) 2 ≃g GenPetersen (6 * m + 5) (3 * m + 2)) := by
  sorry

/-- **C44 (Paper Claim 20c) — Theorem 4(2) (Generalized Petersen Arithmetic Collision; Frucht–Graver–Watkins 1971,
Alspach 1983):**
Across `n = 6m + 5`, `k ∈ {2, 3m + 2}`, the FGW vertex-transitivity congruence holds iff `m = 0`. -/
theorem gp_fgw_alspach_arithmetic_collision (m : ℕ) :
    let n := 6 * m + 5
    n ≠ 10 ∧
    ((2 ^ 2 % n = 1 ∨ 2 ^ 2 % n = n - 1) ↔ m = 0) ∧
    (((3 * m + 2) ^ 2 % n = 1 ∨ (3 * m + 2) ^ 2 % n = n - 1) ↔ m = 0) := by
  sorry

/-- **C45 (Paper Claim 21a) — `LinePetersen` is `4`-Regular.** -/
theorem linePetersen_isKRegular_four : IsKRegular LinePetersen 4 := by
  sorry

/-- **C46 (Paper Claim 21b) — `LinePetersen` is Vertex-Transitive.** -/
theorem linePetersen_isVertexTransitive : IsVertexTransitive LinePetersen := by
  sorry

/-- **C47 (Paper Claim 21c) — `LinePetersen` is Connected.** -/
theorem linePetersen_connected : LinePetersen.Connected := by
  sorry

/-- **C48 (Paper Claim 21d) — `LinePetersen` is Hamilton-Connected.** -/
theorem linePetersen_hamilton_connected :
    ∀ u v : Fin 15, u ≠ v →
      ∃ P : List (Fin 15), IsSimplePath LinePetersen P ∧ P.length = 15 ∧
        ∃ h : P ≠ [], P.head h = u ∧ P.getLast h = v := by
  sorry

/-- **C49 (Paper Claim 21e) — Theorem 4(3) (Exact Undirected Hamiltonian Cycle Count of `LinePetersen` = `160`):**
The set of undirected edge-sets of all Hamiltonian `15`-cycles in `LinePetersen` has exact
cardinality `160`. -/
theorem linePetersen_undirected_hamCycle_card_eq_160 :
    ∃ S : Finset (Finset (Sym2 (Fin 15))),
      S.card = 160 ∧
      ∀ E : Finset (Sym2 (Fin 15)), E ∈ S ↔
        ∃ C : List (Fin 15), IsSimpleCycle LinePetersen C ∧ C.length = 15 ∧
          cycleEdgeFinset C = E := by
  sorry

end LovaszVT
