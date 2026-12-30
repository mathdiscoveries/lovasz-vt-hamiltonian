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
# Unified Public Specification Definitions (`LovaszVT.Defs`)

Generated and checked by AI systems.

Defines every public graph-theoretic predicate, invariant, operation, and concrete witness graph
shared verbatim (identical imports, sections, declaration order, and pure term-mode bodies) with
`Challenge.lean` so Palomar Comparator matches all transitive constants identically.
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

end LovaszVT
