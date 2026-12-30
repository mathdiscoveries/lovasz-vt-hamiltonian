/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LovaszVT.Basic

public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SplitIfs

/-!
# Prong 2A: `d`-Clique Replacement & Exact Cubic Triangle-Truncation Law (`Theorem 2A`)

Generated and checked by AI systems.

Constructs the canonical `d`-clique replacement `CliqueReplacement G : SimpleGraph G.Dart`
(with `TriangleTruncation G := CliqueReplacement G` when `G` is cubic), where two darts
`d₁, d₂ : G.Dart` are adjacent iff `d₁ ≠ d₂` and either `d₁.fst = d₂.fst` (clique edge inside
`C_v ≅ K_d`) or `d₁ = d₂.symm` (spoke / bridge edge `m_e`).

Proves unconditionally over Mathlib `SimpleGraph`:
1. `card_dart_eq_sum_degree` & `card_dart_of_isKRegular`: `|V(K(G))| = d · |V(G)|`.
2. `isKRegular_cliqueReplacement`: `K(G)` is `d`-regular whenever `G` is `d`-regular.
3. **Theorem 2A — Exact Cubic Circumference Law (`cubic_truncation_circumference_eq_three_mul`):**
   For every finite nonempty cubic simple graph `G`,
   $$c(T(G)) = 3 \cdot c(G),$$
   and `IsHamiltonian (TriangleTruncation G) ↔ IsHamiltonian G`.
4. **Theorem 2A — Exact Cubic Longest-Path Law (`cubic_truncation_longestPathOrder_eq_three_mul`):**
   For every finite nonempty cubic simple graph `G`,
   $$\mathrm{lp}_V(T(G)) = 3 \cdot \mathrm{lp}_V(G),$$
   and `IsTraceable (TriangleTruncation G) ↔ IsTraceable G`.
-/

@[expose] public section

namespace LovaszVT

open Finset SimpleGraph

section CliqueReplacementDef

variable {V : Type*} {G : SimpleGraph V}

/-- The clique fiber `C_v = {d : G.Dart | d.fst = v}` at a vertex `v`. -/
def dartFiber [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (v : V) : Finset G.Dart :=
  Finset.univ.filter (fun d : G.Dart => d.fst = v)

theorem mem_dartFiber [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {v : V} {d : G.Dart} :
    d ∈ dartFiber (G := G) v ↔ d.fst = v := by
  simp [dartFiber]

theorem card_dartFiber [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (v : V) :
    (dartFiber (G := G) v).card = G.degree v := by
  refine Finset.card_bij (fun d _ => d.snd) ?_ ?_ ?_
  · intro d hd
    rw [mem_dartFiber] at hd
    rw [mem_neighborFinset, ← hd]
    exact d.adj
  · intro d₁ hd₁ d₂ hd₂ hsnd
    rw [mem_dartFiber] at hd₁ hd₂
    exact Dart.ext d₁ d₂ (Prod.ext (hd₁.trans hd₂.symm) hsnd)
  · intro w hw
    rw [mem_neighborFinset] at hw
    exact ⟨⟨(v, w), hw⟩, mem_dartFiber.mpr rfl, rfl⟩

theorem card_dart_eq_sum_degree [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    Fintype.card G.Dart = ∑ v : V, G.degree v := by
  have huniv : (Finset.univ : Finset G.Dart) = Finset.univ.biUnion (dartFiber (G := G)) := by
    ext d
    simp [mem_dartFiber]
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset V) : Set V) (dartFiber (G := G)) := by
    intro u _ v _ huv
    change Disjoint (dartFiber (G := G) u) (dartFiber (G := G) v)
    rw [Finset.disjoint_left]
    intro d hdu hdv
    rw [mem_dartFiber] at hdu hdv
    exact huv (hdu.symm.trans hdv)
  rw [← Finset.card_univ, huniv, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl (fun v _ => card_dartFiber v)

theorem card_dart_of_isKRegular [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {d : ℕ} (hreg : IsKRegular G d) :
    Fintype.card G.Dart = d * Fintype.card V := by
  rw [card_dart_eq_sum_degree, Finset.sum_congr rfl (fun v _ => hreg v),
    Finset.sum_const, smul_eq_mul, Finset.card_univ, mul_comm]

theorem isKRegular_cliqueReplacement [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {d : ℕ} (hreg : IsKRegular G d) :
    IsKRegular (CliqueReplacement G) d := by
  intro x
  have hnbr : (CliqueReplacement G).neighborFinset x =
      insert x.symm ((dartFiber (G := G) x.fst).erase x) := by
    ext y
    rw [mem_neighborFinset]
    simp only [CliqueReplacement, Finset.mem_insert, Finset.mem_erase, mem_dartFiber]
    constructor
    · rintro ⟨hxy, hfst | hsymm⟩
      · exact Or.inr ⟨hxy.symm, hfst.symm⟩
      · exact Or.inl (by rw [hsymm, Dart.symm_symm])
    · rintro (rfl | ⟨hyx, hfst⟩)
      · exact ⟨x.symm_ne.symm, Or.inr x.symm_symm.symm⟩
      · exact ⟨hyx.symm, Or.inl hfst.symm⟩
  have hnotmem : x.symm ∉ (dartFiber (G := G) x.fst).erase x := by
    simp only [Finset.mem_erase, mem_dartFiber, not_and]
    intro _ hfst
    exact x.snd_ne_fst hfst
  have hxmem : x ∈ dartFiber (G := G) x.fst := mem_dartFiber.mpr rfl
  have hdeg_pos : 1 ≤ G.degree x.fst := by
    have : 0 < (dartFiber (G := G) x.fst).card := Finset.card_pos.mpr ⟨x, hxmem⟩
    rw [card_dartFiber] at this
    omega
  rw [SimpleGraph.degree, hnbr, Finset.card_insert_of_notMem hnotmem,
    Finset.card_erase_of_mem hxmem, card_dartFiber, hreg x.fst]
  have hd_pos : 1 ≤ d := by rw [← hreg x.fst]; exact hdeg_pos
  omega

/-- If `d₁` and `d₂` are adjacent in `CliqueReplacement G` with `d₁.fst ≠ d₂.fst`, then
`d₂ = d₁.symm` (and hence `G.Adj d₁.fst d₂.fst`). -/
theorem cliqueReplacement_eq_symm_of_fst_ne {d₁ d₂ : G.Dart}
    (hadj : (CliqueReplacement G).Adj d₁ d₂) (hne : d₁.fst ≠ d₂.fst) :
    d₂ = d₁.symm := by
  rcases hadj.2 with hfst | hsymm
  · exact absurd hfst hne
  · rw [hsymm, Dart.symm_symm]

/-- Any two darts with distinct base vertices that are adjacent in `CliqueReplacement G` project
to an edge of `G`. -/
theorem adj_fst_of_cliqueReplacement_adj {d₁ d₂ : G.Dart}
    (hadj : (CliqueReplacement G).Adj d₁ d₂) (hne : d₁.fst ≠ d₂.fst) :
    G.Adj d₁.fst d₂.fst := by
  have hs := cliqueReplacement_eq_symm_of_fst_ne hadj hne
  rw [hs]
  exact d₁.adj

end CliqueReplacementDef

section DartRuns

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- Prepend a dart `d` to an existing list of maximal contiguous `.fst` runs. -/
def consDartRun (d : G.Dart) : List (List G.Dart) → List (List G.Dart)
  | [] => [[d]]
  | [] :: grps => [d] :: grps
  | (d' :: tl) :: grps =>
    if d.fst = d'.fst then (d :: d' :: tl) :: grps
    else [d] :: (d' :: tl) :: grps

/-- Partition a list of darts into maximal contiguous runs sharing the same `.fst` vertex. -/
def dartRuns : List G.Dart → List (List G.Dart)
  | [] => []
  | d :: rest => consDartRun d (dartRuns rest)

theorem consDartRun_flatten (d : G.Dart) (R : List (List G.Dart)) :
    (consDartRun d R).flatten = d :: R.flatten := by
  cases R with
  | nil => rfl
  | cons g gs =>
    cases g with
    | nil => simp [consDartRun]
    | cons d' tl =>
      dsimp only [consDartRun]
      split_ifs <;> simp

theorem dartRuns_flatten : ∀ L : List G.Dart, (dartRuns L).flatten = L
  | [] => rfl
  | d :: rest => by
    rw [dartRuns, consDartRun_flatten, dartRuns_flatten rest]

theorem dartRuns_ne_nil_of_mem : ∀ {L : List G.Dart} {grp : List G.Dart},
    grp ∈ dartRuns L → grp ≠ []
  | [], _, h => by simp [dartRuns] at h
  | d :: rest, grp, h => by
    have ih : ∀ g ∈ dartRuns rest, g ≠ [] := fun _ hg => dartRuns_ne_nil_of_mem hg
    rw [dartRuns] at h
    generalize hR : dartRuns rest = R at h ih
    cases R with
    | nil =>
      simp only [consDartRun, List.mem_singleton] at h
      simp [h]
    | cons g gs =>
      have hgne : g ≠ [] := ih g List.mem_cons_self
      cases g with
      | nil => exact absurd rfl hgne
      | cons d' tl =>
        simp only [consDartRun] at h
        split_ifs at h
        · rcases List.mem_cons.mp h with rfl | hmem
          · simp
          · exact ih grp (List.mem_cons_of_mem _ hmem)
        · rcases List.mem_cons.mp h with rfl | hmem
          · simp
          · exact ih grp hmem

theorem dartRuns_const_fst : ∀ {L : List G.Dart} {grp : List G.Dart},
    grp ∈ dartRuns L → ∀ d₁ ∈ grp, ∀ d₂ ∈ grp, d₁.fst = d₂.fst
  | [], _, h => by simp [dartRuns] at h
  | d :: rest, grp, h => by
    have ih_ne : ∀ g ∈ dartRuns rest, g ≠ [] := fun _ hg => dartRuns_ne_nil_of_mem hg
    have ih_const : ∀ g ∈ dartRuns rest, ∀ d₁ ∈ g, ∀ d₂ ∈ g, d₁.fst = d₂.fst :=
      fun _ hg => dartRuns_const_fst hg
    rw [dartRuns] at h
    generalize hR : dartRuns rest = R at h ih_ne ih_const
    cases R with
    | nil =>
      simp only [consDartRun, List.mem_singleton] at h
      subst h
      intro d₁ h₁ d₂ h₂
      simp only [List.mem_singleton] at h₁ h₂
      rw [h₁, h₂]
    | cons g gs =>
      have hgne : g ≠ [] := ih_ne g List.mem_cons_self
      cases g with
      | nil => exact absurd rfl hgne
      | cons d' tl =>
        have hg_const := ih_const (d' :: tl) List.mem_cons_self
        simp only [consDartRun] at h
        split_ifs at h with heq
        · rcases List.mem_cons.mp h with rfl | hmem
          · intro d₁ h₁ d₂ h₂
            rcases List.mem_cons.mp h₁ with h1 | h1 <;> rcases List.mem_cons.mp h₂ with h2 | h2
            · rw [h1, h2]
            · rw [h1]; exact heq.trans (hg_const d' List.mem_cons_self d₂ h2)
            · rw [h2]; exact (heq.trans (hg_const d' List.mem_cons_self d₁ h1)).symm
            · exact hg_const d₁ h1 d₂ h2
          · exact ih_const grp (List.mem_cons_of_mem _ hmem)
        · rcases List.mem_cons.mp h with rfl | hmem
          · intro d₁ h₁ d₂ h₂
            simp only [List.mem_singleton] at h₁ h₂
            rw [h₁, h₂]
          · exact ih_const grp hmem

/-- Vertex projection of `dartRuns L`: one vertex per maximal contiguous `.fst` run. -/
def dartRunVerts (L : List G.Dart) : List V :=
  (dartRuns L).filterMap (fun grp => grp.head?.map (fun d : G.Dart => d.fst))

theorem dartRunVerts_length (L : List G.Dart) :
    (dartRunVerts L).length = (dartRuns L).length := by
  unfold dartRunVerts
  have hall : ∀ grp ∈ dartRuns L, grp ≠ [] := fun _ h => dartRuns_ne_nil_of_mem h
  generalize dartRuns L = R at hall ⊢
  induction R with
  | nil => rfl
  | cons g gs ih =>
    have hgne : g ≠ [] := hall g List.mem_cons_self
    cases g with
    | nil => exact absurd rfl hgne
    | cons d tl =>
      simp only [List.filterMap_cons, List.head?_cons, Option.map_some, List.length_cons]
      congr 1
      exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))

omit [DecidableEq V] in
private theorem filterMap_head_fst_length : ∀ (R : List (List G.Dart)),
    (∀ grp ∈ R, grp ≠ []) →
    (R.filterMap (fun grp => grp.head?.map (fun d : G.Dart => d.fst))).length = R.length
  | [], _ => rfl
  | g :: gs, hall => by
    have hgne : g ≠ [] := hall g List.mem_cons_self
    cases g with
    | nil => exact absurd rfl hgne
    | cons d tl =>
      simp only [List.filterMap_cons, List.head?_cons, Option.map_some, List.length_cons]
      congr 1
      exact filterMap_head_fst_length gs (fun x hx => hall x (List.mem_cons_of_mem _ hx))

omit [DecidableEq V] in
private theorem filterMap_head_fst_getElem : ∀ (R : List (List G.Dart))
    (hall : ∀ grp ∈ R, grp ≠ []) (i : ℕ) (hi : i < R.length),
    (R.filterMap (fun grp => grp.head?.map (fun d : G.Dart => d.fst)))[i]'(by
      rw [filterMap_head_fst_length R hall]; exact hi) =
      (R[i].head (hall _ (List.getElem_mem hi))).fst
  | [], _, _, hi => by simp at hi
  | g :: gs, hall, i, hi => by
    have hgne : g ≠ [] := hall g List.mem_cons_self
    cases g with
    | nil => exact absurd rfl hgne
    | cons d tl =>
      cases i with
      | zero => simp
      | succ j =>
        simp only [List.filterMap_cons, List.head?_cons, Option.map_some, List.getElem_cons_succ]
        exact filterMap_head_fst_getElem gs (fun x hx => hall x (List.mem_cons_of_mem _ hx)) j (by simpa using hi)

theorem dartRunVerts_getElem (L : List G.Dart) (i : ℕ) (hi : i < (dartRuns L).length) :
    (dartRunVerts L)[i]'(by rw [dartRunVerts_length]; exact hi) =
      ((dartRuns L)[i].head (dartRuns_ne_nil_of_mem (List.getElem_mem hi))).fst :=
  filterMap_head_fst_getElem (dartRuns L) (fun _ h => dartRuns_ne_nil_of_mem h) i hi

private theorem consDartRun_ne_nil_of_mem (d : G.Dart) (R : List (List G.Dart))
    (hall : ∀ g ∈ R, g ≠ []) : ∀ g ∈ consDartRun d R, g ≠ [] := by
  intro grp h
  cases R with
  | nil => simp only [consDartRun, List.mem_singleton] at h; simp [h]
  | cons g gs =>
    have hgne : g ≠ [] := hall g List.mem_cons_self
    cases g with
    | nil => exact absurd rfl hgne
    | cons d' tl =>
      simp only [consDartRun] at h
      split_ifs at h
      · rcases List.mem_cons.mp h with rfl | hmem
        · simp
        · exact hall grp (List.mem_cons_of_mem _ hmem)
      · rcases List.mem_cons.mp h with rfl | hmem
        · simp
        · exact hall grp hmem

private theorem consDartRun_adj_fst_ne (d : G.Dart) (R : List (List G.Dart))
    (hall : ∀ g ∈ R, g ≠ [])
    (ih : ∀ (i : ℕ) (hi : i + 1 < R.length),
      ((R[i]'(by omega)).getLast (hall _ (List.getElem_mem _))).fst ≠
        ((R[i + 1]'hi).head (hall _ (List.getElem_mem _))).fst) :
    ∀ (i : ℕ) (hi : i + 1 < (consDartRun d R).length),
      (((consDartRun d R)[i]'(by omega)).getLast (consDartRun_ne_nil_of_mem d R hall _ (List.getElem_mem _))).fst ≠
        (((consDartRun d R)[i + 1]'hi).head (consDartRun_ne_nil_of_mem d R hall _ (List.getElem_mem _))).fst := by
  intro i hi
  cases R with
  | nil => simp [consDartRun] at hi
  | cons g gs =>
    have hgne : g ≠ [] := hall g List.mem_cons_self
    cases g with
    | nil => exact absurd rfl hgne
    | cons d' tl =>
      simp only [consDartRun] at hi ⊢
      split_ifs at hi ⊢ with heq
      · cases i with
        | zero => simpa using ih 0 hi
        | succ j => simpa using ih (j + 1) hi
      · cases i with
        | zero => simpa using heq
        | succ j => exact ih j (by simpa using hi)

/-- Consecutive groups in `dartRuns L` have distinct `.fst` base vertices. -/
theorem dartRuns_adj_fst_ne (L : List G.Dart) :
    ∀ (i : ℕ) (hi : i + 1 < (dartRuns L).length),
      (((dartRuns L)[i]'(by omega)).getLast (dartRuns_ne_nil_of_mem (List.getElem_mem _))).fst ≠
        (((dartRuns L)[i + 1]'hi).head (dartRuns_ne_nil_of_mem (List.getElem_mem _))).fst := by
  induction L with
  | nil => intro i hi; simp [dartRuns] at hi
  | cons d rest ih =>
    simpa only [dartRuns] using
      consDartRun_adj_fst_ne d (dartRuns rest) (fun _ h => dartRuns_ne_nil_of_mem h) ih

omit [DecidableEq V] in
/-- Position of the `j`-th dart of the `i`-th run inside `R.flatten`! -/
theorem flatten_getElem_of_runs {R : List (List G.Dart)} (i : ℕ) (hi : i < R.length)
    (j : ℕ) (hj : j < (R[i]'hi).length) :
    ∃ hlt : (R.take i).flatten.length + j < R.flatten.length,
      R.flatten[(R.take i).flatten.length + j]'hlt = (R[i]'hi)[j]'hj := by
  have hflat : R.flatten = ((R.take i).flatten ++ R[i]'hi) ++ (R.drop (i + 1)).flatten := by
    rw [List.append_assoc, ← List.flatten_cons, ← List.flatten_append,
      ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hlt : (R.take i).flatten.length + j < R.flatten.length := by
    rw [hflat]; simp only [List.length_append]; omega
  refine ⟨hlt, ?_⟩
  have h1 : R.flatten[(R.take i).flatten.length + j]'hlt =
      (((R.take i).flatten ++ R[i]'hi) ++ (R.drop (i + 1)).flatten)[(R.take i).flatten.length + j]'(by rw [← hflat]; exact hlt) := by
    congr 1
  rw [h1, List.getElem_append_left (by simp only [List.length_append]; omega),
    List.getElem_append_right (by omega)]
  simp

omit [DecidableEq V] in
theorem dartRuns_offset_step {R : List (List G.Dart)} (i : ℕ) (hi : i < R.length) :
    (R.take (i + 1)).flatten.length = (R.take i).flatten.length + (R[i]'hi).length := by
  have htake : R.take (i + 1) = R.take i ++ [R[i]'hi] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]; simp
  rw [htake, List.flatten_append, List.flatten_singleton, List.length_append]

/-- In `dartRuns L`, the last dart of group `i` and the first dart of group `i+1` are consecutive
elements of `L`, so if `L` is a simple path in `CliqueReplacement G`, they are adjacent spokes! -/
theorem dartRuns_boundary_adj_in_path {L : List G.Dart}
    (hP : IsSimplePath (CliqueReplacement G) L)
    (i : ℕ) (hi : i + 1 < (dartRuns L).length) :
    (CliqueReplacement G).Adj
      (((dartRuns L)[i]'(by omega)).getLast (dartRuns_ne_nil_of_mem (List.getElem_mem _)))
      (((dartRuns L)[i + 1]'hi).head (dartRuns_ne_nil_of_mem (List.getElem_mem _))) := by
  set R := dartRuns L
  have hflat : R.flatten = L := dartRuns_flatten L
  have hg₁_ne : (R[i]'(by omega)) ≠ [] := dartRuns_ne_nil_of_mem (List.getElem_mem _)
  have hg₂_ne : (R[i + 1]'hi) ≠ [] := dartRuns_ne_nil_of_mem (List.getElem_mem _)
  have hg₁_pos : 0 < (R[i]'(by omega)).length := List.length_pos_of_ne_nil hg₁_ne
  have hg₂_pos : 0 < (R[i + 1]'hi).length := List.length_pos_of_ne_nil hg₂_ne
  obtain ⟨h1_lt, h1_eq⟩ := flatten_getElem_of_runs (R := R) i (by omega) ((R[i]'(by omega)).length - 1) (by omega)
  obtain ⟨h2_lt, h2_eq⟩ := flatten_getElem_of_runs (R := R) (i + 1) hi 0 hg₂_pos
  have hstep := dartRuns_offset_step (R := R) i (by omega)
  let idx := (R.take i).flatten.length + ((R[i]'(by omega)).length - 1)
  have hidx1 : idx + 1 = (R.take (i + 1)).flatten.length + 0 := by omega
  have hidx1_lt : idx + 1 < L.length := by rw [← hflat, hidx1]; exact h2_lt
  have hL1 : L[idx]'(by omega) = (R[i]'(by omega)).getLast hg₁_ne := by
    have ha : L[idx]'(by omega) = R.flatten[idx]'h1_lt := by simp only [← hflat]
    rw [ha, h1_eq, List.getLast_eq_getElem]
  have hL2 : L[idx + 1]'hidx1_lt = (R[i + 1]'hi).head hg₂_ne := by
    have ha : L[idx + 1]'hidx1_lt = R.flatten[(R.take (i + 1)).flatten.length + 0]'h2_lt := by
      simp only [← hflat, hidx1]
    rw [ha, h2_eq, List.head_eq_getElem_zero]
  rw [← hL1, ← hL2]
  exact hP.2.2 idx hidx1_lt

/-- Every interior run (`0 < i` and `i + 1 < (dartRuns L).length`) of a simple path in
`CliqueReplacement G` has length at least `2`. -/
theorem dartRuns_interior_length_ge_two {L : List G.Dart}
    (hP : IsSimplePath (CliqueReplacement G) L)
    (i : ℕ) (hi0 : 0 < i) (hi1 : i + 1 < (dartRuns L).length) :
    2 ≤ ((dartRuns L)[i]'(by omega)).length := by
  set R := dartRuns L
  change 2 ≤ (R[i]'(by omega)).length
  have hgne : (R[i]'(by omega)) ≠ [] := dartRuns_ne_nil_of_mem (List.getElem_mem _)
  by_contra hlt
  have hlen1 : (R[i]'(by omega)).length = 1 := by
    have := List.length_pos_of_ne_nil hgne
    omega
  obtain ⟨d, hgd⟩ := List.length_eq_one_iff.mp hlen1
  have hadj_prev := dartRuns_boundary_adj_in_path hP (i - 1) (by omega)
  have hadj_next := dartRuns_boundary_adj_in_path hP i hi1
  have hne_prev := dartRuns_adj_fst_ne L (i - 1) (by omega)
  have hne_next := dartRuns_adj_fst_ne L i hi1
  have hidx_eq : i - 1 + 1 = i := by omega
  set d_prev := (R[i - 1]'(by omega)).getLast (dartRuns_ne_nil_of_mem (List.getElem_mem _))
  set d_next := (R[i + 1]'hi1).head (dartRuns_ne_nil_of_mem (List.getElem_mem _))
  have hhead_g : (R[i]'(by omega)).head (dartRuns_ne_nil_of_mem (List.getElem_mem _)) = d := by
    simp [hgd]
  have hlast_g : (R[i]'(by omega)).getLast (dartRuns_ne_nil_of_mem (List.getElem_mem _)) = d := by
    simp [hgd]
  have hadj1 : (CliqueReplacement G).Adj d_prev d := by
    have h1 := hadj_prev
    simp only [hidx_eq] at h1
    change (CliqueReplacement G).Adj d_prev ((R[i]'(by omega)).head _) at h1
    rwa [hhead_g] at h1
  have hne1 : d_prev.fst ≠ d.fst := by
    have h1 := hne_prev
    simp only [hidx_eq] at h1
    change d_prev.fst ≠ ((R[i]'(by omega)).head _).fst at h1
    rwa [hhead_g] at h1
  have hadj2 : (CliqueReplacement G).Adj d d_next := by
    change (CliqueReplacement G).Adj ((R[i]'(by omega)).getLast _) d_next at hadj_next
    rwa [hlast_g] at hadj_next
  have hne2 : d.fst ≠ d_next.fst := by
    change ((R[i]'(by omega)).getLast _).fst ≠ d_next.fst at hne_next
    rwa [hlast_g] at hne_next
  have hsymm1 : d_prev = d.symm := cliqueReplacement_eq_symm_of_fst_ne hadj1.symm hne1.symm
  have hsymm2 : d_next = d.symm := cliqueReplacement_eq_symm_of_fst_ne hadj2 hne2
  have hflat : R.flatten = L := dartRuns_flatten L
  have hnodup_flat : R.flatten.Nodup := hflat.symm ▸ hP.2.1
  have hdisj : List.Pairwise List.Disjoint R := (List.nodup_flatten.mp hnodup_flat).2
  have hpair := List.pairwise_iff_getElem.mp hdisj (i - 1) (i + 1) (by omega) hi1 (by omega)
  have hm1 : d_prev ∈ R[i - 1]'(by omega) := List.getLast_mem _
  have hm2 : d_next ∈ R[i + 1]'hi1 := List.head_mem _
  rw [hsymm1] at hm1
  rw [hsymm2] at hm2
  exact hpair hm1 hm2

/-- For a simple cycle `C` in `CliqueReplacement G` whose wrap-around edge crosses between
distinct cliques (`C[C.length - 1].fst ≠ C[0].fst`), EVERY run in `dartRuns C` has length `≥ 2`. -/
theorem dartRuns_cycle_length_ge_two {C : List G.Dart}
    (hC : IsSimpleCycle (CliqueReplacement G) C)
    (hwrap : (C[C.length - 1]'(by have := hC.1; omega)).fst ≠ (C[0]'(by have := hC.1; omega)).fst)
    (i : ℕ) (hi : i < (dartRuns C).length) :
    2 ≤ ((dartRuns C)[i]'hi).length := by
  set R := dartRuns C
  change 2 ≤ (R[i]'hi).length
  have hflat : R.flatten = C := dartRuns_flatten C
  have hC3 : 3 ≤ C.length := hC.1
  have hRge2 : 2 ≤ R.length := by
    by_contra hlt
    have h01 : R.length = 0 ∨ R.length = 1 := by omega
    rcases h01 with h0 | h1
    · have hnil : R = [] := List.eq_nil_of_length_eq_zero h0
      rw [hnil] at hflat; simp [← hflat] at hC3
    · obtain ⟨g, hg⟩ := List.length_eq_one_iff.mp h1
      rw [hg, List.flatten_singleton] at hflat
      have hconst := dartRuns_const_fst (L := C) (hg ▸ List.mem_cons_self)
      rw [hflat] at hconst
      exact hwrap (hconst _ (List.getElem_mem _) _ (List.getElem_mem _))
  by_cases hi_mid : 0 < i ∧ i + 1 < R.length
  · exact dartRuns_interior_length_ge_two hC.toSimplePath i hi_mid.1 hi_mid.2
  · have hgne : (R[i]'hi) ≠ [] := dartRuns_ne_nil_of_mem (List.getElem_mem hi)
    by_contra hlt
    have hlen1 : (R[i]'hi).length = 1 := by have := List.length_pos_of_ne_nil hgne; omega
    obtain ⟨d, hgd⟩ := List.length_eq_one_iff.mp hlen1
    rcases (by omega : i = 0 ∨ i = R.length - 1) with rfl | rfl
    · -- `i = 0`: `C[0] = d` and `C[1] = R[1].head`!
      obtain ⟨h0_lt, h0_eq⟩ := flatten_getElem_of_runs (R := R) 0 hi 0 (by omega)
      have h1_pos : 0 < (R[1]'(by omega)).length :=
        List.length_pos_of_ne_nil (dartRuns_ne_nil_of_mem (List.getElem_mem _))
      obtain ⟨h1_lt, h1_eq⟩ := flatten_getElem_of_runs (R := R) 1 (by omega) 0 h1_pos
      have hoff1 : (R.take 1).flatten.length = 1 := by
        have := dartRuns_offset_step (R := R) 0 hi
        rw [List.take_zero, List.flatten_nil, List.length_nil, Nat.zero_add, hlen1] at this
        exact this
      have hC0 : C[0]'(by omega) = d := by
        have ha : C[0]'(by omega) = R.flatten[(R.take 0).flatten.length + 0]'h0_lt := by
          simp only [← hflat, List.take_zero, List.flatten_nil, List.length_nil, Nat.add_zero]
        rw [ha, h0_eq]; simp [hgd]
      have hC1 : C[1]'(by omega) = (R[1]'(by omega)).head (dartRuns_ne_nil_of_mem (List.getElem_mem _)) := by
        have ha : C[1]'(by omega) = R.flatten[(R.take 1).flatten.length + 0]'h1_lt := by
          simp only [← hflat, hoff1, Nat.add_zero]
        rw [ha, h1_eq, List.head_eq_getElem_zero]
      have hC1_ne : (C[1]'(by omega)).fst ≠ d.fst := by
        rw [hC1]
        have hne0 := dartRuns_adj_fst_ne C 0 (by change 0 + 1 < R.length; omega)
        have hlast0 : (R[0]'hi).getLast (dartRuns_ne_nil_of_mem (List.getElem_mem _)) = d := by simp [hgd]
        change ((R[0]'hi).getLast _).fst ≠ ((R[1]'(by omega)).head _).fst at hne0
        rw [hlast0] at hne0
        exact hne0.symm
      have hadj_next : (CliqueReplacement G).Adj d (C[1]'(by omega)) := by
        have hstep := hC.2.2 ⟨0, by omega⟩
        have hmod : (0 + 1) % C.length = 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod, hC0] at hstep; exact hstep
      have hadj_prev : (CliqueReplacement G).Adj (C[C.length - 1]'(by omega)) d := by
        have hstep := hC.2.2 ⟨C.length - 1, by omega⟩
        have hmod : (C.length - 1 + 1) % C.length = 0 := by
          have : C.length - 1 + 1 = C.length := by omega
          rw [this, Nat.mod_self]
        simp only [hmod, hC0] at hstep; exact hstep
      have hsymm_next := cliqueReplacement_eq_symm_of_fst_ne hadj_next hC1_ne.symm
      have hsymm_prev := cliqueReplacement_eq_symm_of_fst_ne hadj_prev.symm (Ne.symm (by rwa [hC0] at hwrap))
      have hidx := (List.Nodup.getElem_inj_iff hC.2.1).mp (hsymm_next.trans hsymm_prev.symm)
      omega
    · -- `i = R.length - 1`: `C[C.length - 1] = d` and `C[C.length - 2] = R[R.length - 2].getLast`!
      have hlast_pos : 0 < (R[R.length - 1]'hi).length := by omega
      have hprev_pos : 0 < (R[R.length - 2]'(by omega)).length :=
        List.length_pos_of_ne_nil (dartRuns_ne_nil_of_mem (List.getElem_mem _))
      obtain ⟨hlast_lt, hlast_eq⟩ := flatten_getElem_of_runs (R := R) (R.length - 1) hi 0 hlast_pos
      obtain ⟨hprev_lt, hprev_eq⟩ := flatten_getElem_of_runs (R := R) (R.length - 2) (by omega)
        ((R[R.length - 2]'(by omega)).length - 1) (by omega)
      have hstep_end := dartRuns_offset_step (R := R) (R.length - 1) hi
      have htake_all : R.take (R.length - 1 + 1) = R := List.take_of_length_le (by omega)
      rw [htake_all, hflat, hlen1] at hstep_end
      have hstep_prev := dartRuns_offset_step (R := R) (R.length - 2) (by omega)
      have hsub_idx : R.length - 2 + 1 = R.length - 1 := by omega
      rw [hsub_idx] at hstep_prev
      have hClast : C[C.length - 1]'(by omega) = d := by
        have ha : C[C.length - 1]'(by omega) = R.flatten[(R.take (R.length - 1)).flatten.length + 0]'hlast_lt := by
          simp only [← hflat]; congr 1; rw [hflat]; omega
        rw [ha, hlast_eq]; simp [hgd]
      have hCprev : C[C.length - 2]'(by omega) =
          (R[R.length - 2]'(by omega)).getLast (dartRuns_ne_nil_of_mem (List.getElem_mem _)) := by
        have ha : C[C.length - 2]'(by omega) =
            R.flatten[(R.take (R.length - 2)).flatten.length + ((R[R.length - 2]'(by omega)).length - 1)]'hprev_lt := by
          simp only [← hflat]; congr 1; rw [hflat]; omega
        rw [ha, hprev_eq, List.getLast_eq_getElem]
      have hCprev_ne : (C[C.length - 2]'(by omega)).fst ≠ d.fst := by
        rw [hCprev]
        have hne_last := dartRuns_adj_fst_ne C (R.length - 2) (by change R.length - 2 + 1 < R.length; omega)
        simp only [hsub_idx] at hne_last
        have hhead_last : (R[R.length - 1]'hi).head (dartRuns_ne_nil_of_mem (List.getElem_mem hi)) = d := by simp [hgd]
        change ((R[R.length - 2]'(by omega)).getLast _).fst ≠ ((R[R.length - 1]'hi).head _).fst at hne_last
        rwa [hhead_last] at hne_last
      have hadj_prev : (CliqueReplacement G).Adj (C[C.length - 2]'(by omega)) d := by
        have hstep := hC.2.2 ⟨C.length - 2, by omega⟩
        have hmod : (C.length - 2 + 1) % C.length = C.length - 1 := by
          have : C.length - 2 + 1 = C.length - 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
        simp only [hmod, hClast] at hstep; exact hstep
      have hadj_next : (CliqueReplacement G).Adj d (C[0]'(by omega)) := by
        have hstep := hC.2.2 ⟨C.length - 1, by omega⟩
        have hmod : (C.length - 1 + 1) % C.length = 0 := by
          have : C.length - 1 + 1 = C.length := by omega
          rw [this, Nat.mod_self]
        simp only [hmod, hClast] at hstep; exact hstep
      have hsymm_prev := cliqueReplacement_eq_symm_of_fst_ne hadj_prev.symm hCprev_ne.symm
      have hsymm_next := cliqueReplacement_eq_symm_of_fst_ne hadj_next (by rwa [hClast] at hwrap)
      have hidx := (List.Nodup.getElem_inj_iff hC.2.1).mp (hsymm_prev.trans hsymm_next.symm)
      omega

end DartRuns

section Theorem2A

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Any simple cycle `L` of length `ℓ ≥ 3` in a cubic graph `G` lifts explicitly to a simple
cycle of length `3 * ℓ` in `TriangleTruncation G`. -/
theorem cubic_truncation_cycle_lift (hcubic : IsCubic G) {L : List V} (hL : IsSimpleCycle G L) :
    HasCycleOfLength (TriangleTruncation G) (3 * L.length) := by
  classical
  set ℓ := L.length
  have hℓ3 : 3 ≤ ℓ := hL.1
  let prevIdx (i : Fin ℓ) : Fin ℓ := ⟨(i.1 + ℓ - 1) % ℓ, Nat.mod_lt _ (by omega)⟩
  let nextIdx (i : Fin ℓ) : Fin ℓ := ⟨(i.1 + 1) % ℓ, Nat.mod_lt _ (by omega)⟩
  have hprev_succ : ∀ i : Fin ℓ, ((prevIdx i).1 + 1) % ℓ = i.1 := by
    intro i
    change ((i.1 + ℓ - 1) % ℓ + 1) % ℓ = i.1
    by_cases h0 : i.1 = 0
    · rw [h0]; simp only [Nat.zero_add]
      rw [Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ)]
      have h2 : ℓ - 1 + 1 = ℓ := by omega
      rw [h2, Nat.mod_self]
    · have h1 : (i.1 + ℓ - 1) % ℓ = i.1 - 1 := by
        have : i.1 + ℓ - 1 = (i.1 - 1) + ℓ := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have h2 : i.1 - 1 + 1 = i.1 := by omega
      rw [h2, Nat.mod_eq_of_lt i.2]
  have hadj_next : ∀ i : Fin ℓ, G.Adj L[i.1] L[(nextIdx i).1] := fun i => hL.2.2 i
  have hadj_prev : ∀ i : Fin ℓ, G.Adj L[i.1] L[(prevIdx i).1] := by
    intro i
    have hstep := hL.2.2 (prevIdx i)
    have hmod := hprev_succ i
    have hget : L[((prevIdx i).1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[i.1] := by
      congr 1
    rw [hget] at hstep
    exact hstep.symm
  have hprev_ne_next : ∀ i : Fin ℓ, prevIdx i ≠ nextIdx i := by
    intro i heq
    have hval : (i.1 + ℓ - 1) % ℓ = (i.1 + 1) % ℓ := congrArg Fin.val heq
    by_cases h0 : i.1 = 0
    · rw [h0] at hval; simp only [Nat.zero_add] at hval
      rw [Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ), Nat.mod_eq_of_lt (by omega : 1 < ℓ)] at hval
      omega
    · have h1 : (i.1 + ℓ - 1) % ℓ = i.1 - 1 := by
        have : i.1 + ℓ - 1 = (i.1 - 1) + ℓ := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      by_cases hlast : i.1 + 1 < ℓ
      · rw [h1, Nat.mod_eq_of_lt hlast] at hval; omega
      · have heq2 : i.1 + 1 = ℓ := by omega
        rw [h1, heq2, Nat.mod_self] at hval; omega
  have hex_mid : ∀ i : Fin ℓ,
      ∃ z : V, G.Adj L[i.1] z ∧ z ≠ L[(prevIdx i).1] ∧ z ≠ L[(nextIdx i).1] := by
    intro i
    let u := L[(prevIdx i).1]
    let v := L[i.1]
    let w := L[(nextIdx i).1]
    have hcard3 : (G.neighborFinset v).card = 3 := hcubic v
    have hcard_er : 0 < (((G.neighborFinset v).erase u).erase w).card := by
      have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset v) (a := u)
      have h2 := Finset.pred_card_le_card_erase (s := (G.neighborFinset v).erase u) (a := w)
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_er
    simp only [Finset.mem_erase, mem_neighborFinset] at hz
    exact ⟨z, hz.2.2, hz.2.1, hz.1⟩
  let midV (i : Fin ℓ) : V := Classical.choose (hex_mid i)
  have hmid_spec (i : Fin ℓ) := Classical.choose_spec (hex_mid i)
  let dIn (i : Fin ℓ) : G.Dart := ⟨(L[i.1], L[(prevIdx i).1]), hadj_prev i⟩
  let dMid (i : Fin ℓ) : G.Dart := ⟨(L[i.1], midV i), (hmid_spec i).1⟩
  let dOut (i : Fin ℓ) : G.Dart := ⟨(L[i.1], L[(nextIdx i).1]), hadj_next i⟩
  let lifted : List G.Dart :=
    List.ofFn (fun k : Fin (3 * ℓ) =>
      let i : Fin ℓ := ⟨k.1 / 3, by omega⟩
      match k.1 % 3 with
      | 0 => dIn i
      | 1 => dMid i
      | _ => dOut i)
  refine ⟨lifted, ⟨?_, ?_, ?_⟩, by simp [lifted]⟩
  · simp [lifted]; omega
  · rw [List.nodup_ofFn]
    intro k₁ k₂ heq
    have hfst : ∀ (k : Fin (3 * ℓ)),
        (match k.1 % 3 with
        | 0 => dIn ⟨k.1 / 3, by omega⟩
        | 1 => dMid ⟨k.1 / 3, by omega⟩
        | _ => dOut ⟨k.1 / 3, by omega⟩).fst = L[k.1 / 3]'(by omega) := by
      intro k
      have hmod : k.1 % 3 = 0 ∨ k.1 % 3 = 1 ∨ k.1 % 3 = 2 := by omega
      rcases hmod with h | h | h <;> simp [h, dIn, dMid, dOut]
    have hL_eq : L[k₁.1 / 3]'(by omega) = L[k₂.1 / 3]'(by omega) := by
      have := congrArg (fun d : G.Dart => d.fst) heq
      rwa [hfst k₁, hfst k₂] at this
    have hq_eq : k₁.1 / 3 = k₂.1 / 3 := (List.Nodup.getElem_inj_iff hL.2.1).mp hL_eq
    set i : Fin ℓ := ⟨k₁.1 / 3, by omega⟩
    have hi2 : (⟨k₂.1 / 3, by omega⟩ : Fin ℓ) = i := Fin.ext hq_eq.symm
    have hne_in_mid : dIn i ≠ dMid i := fun h => (hmid_spec i).2.1 (congrArg (fun d : G.Dart => d.snd) h).symm
    have hne_mid_out : dMid i ≠ dOut i := fun h => (hmid_spec i).2.2 (congrArg (fun d : G.Dart => d.snd) h)
    have hne_in_out : dIn i ≠ dOut i := fun h =>
      hprev_ne_next i (Fin.ext ((List.Nodup.getElem_inj_iff hL.2.1).mp (congrArg (fun d : G.Dart => d.snd) h)))
    have hr1 : k₁.1 % 3 = 0 ∨ k₁.1 % 3 = 1 ∨ k₁.1 % 3 = 2 := by omega
    have hr2 : k₂.1 % 3 = 0 ∨ k₂.1 % 3 = 1 ∨ k₂.1 % 3 = 2 := by omega
    have hr_eq : k₁.1 % 3 = k₂.1 % 3 := by
      rcases hr1 with h1 | h1 | h1 <;> rcases hr2 with h2 | h2 | h2
      · omega
      · simp only [h1, h2, hi2] at heq; exact absurd heq hne_in_mid
      · simp only [h1, h2, hi2] at heq; exact absurd heq hne_in_out
      · simp only [h1, h2, hi2] at heq; exact absurd heq.symm hne_in_mid
      · omega
      · simp only [h1, h2, hi2] at heq; exact absurd heq hne_mid_out
      · simp only [h1, h2, hi2] at heq; exact absurd heq.symm hne_in_out
      · simp only [h1, h2, hi2] at heq; exact absurd heq.symm hne_mid_out
      · omega
    exact Fin.ext (by omega)
  · intro k
    have hk_lt : k.1 < 3 * ℓ := by simpa [lifted] using k.2
    simp only [lifted, List.getElem_ofFn, List.length_ofFn]
    set i : Fin ℓ := ⟨k.1 / 3, by omega⟩
    have hr : k.1 % 3 = 0 ∨ k.1 % 3 = 1 ∨ k.1 % 3 = 2 := by omega
    rcases hr with h0 | h1 | h2
    · have hlt1 : k.1 + 1 < 3 * ℓ := by omega
      have hq1 : (k.1 + 1) % (3 * ℓ) / 3 = k.1 / 3 := by rw [Nat.mod_eq_of_lt hlt1]; omega
      have hr1 : (k.1 + 1) % (3 * ℓ) % 3 = 1 := by rw [Nat.mod_eq_of_lt hlt1]; omega
      simp only [h0, hq1, hr1]
      exact ⟨fun h => (hmid_spec i).2.1 (congrArg (fun d : G.Dart => d.snd) h).symm, Or.inl rfl⟩
    · have hlt1 : k.1 + 1 < 3 * ℓ := by omega
      have hq1 : (k.1 + 1) % (3 * ℓ) / 3 = k.1 / 3 := by rw [Nat.mod_eq_of_lt hlt1]; omega
      have hr1 : (k.1 + 1) % (3 * ℓ) % 3 = 2 := by rw [Nat.mod_eq_of_lt hlt1]; omega
      simp only [h1, hq1, hr1]
      exact ⟨fun h => (hmid_spec i).2.2 (congrArg (fun d : G.Dart => d.snd) h), Or.inl rfl⟩
    · have hq1 : (k.1 + 1) % (3 * ℓ) / 3 = (nextIdx i).1 := by
        change (k.1 + 1) % (3 * ℓ) / 3 = (k.1 / 3 + 1) % ℓ
        by_cases hlast : k.1 + 1 < 3 * ℓ
        · rw [Nat.mod_eq_of_lt hlast]
          have hdiv : (k.1 + 1) / 3 = k.1 / 3 + 1 := by omega
          rw [hdiv, Nat.mod_eq_of_lt (by omega)]
        · have heq : k.1 + 1 = 3 * ℓ := by omega
          rw [heq, Nat.mod_self, Nat.zero_div]
          have hdiv : k.1 / 3 + 1 = ℓ := by omega
          rw [hdiv, Nat.mod_self]
      have hr1 : (k.1 + 1) % (3 * ℓ) % 3 = 0 := by
        by_cases hlast : k.1 + 1 < 3 * ℓ
        · rw [Nat.mod_eq_of_lt hlast]; omega
        · have heq : k.1 + 1 = 3 * ℓ := by omega
          rw [heq, Nat.mod_self]
      simp only [h2, hq1, hr1]
      have hprev_next : (prevIdx (nextIdx i)).1 = i.1 := by
        change ((i.1 + 1) % ℓ + ℓ - 1) % ℓ = i.1
        by_cases hlast : i.1 + 1 < ℓ
        · rw [Nat.mod_eq_of_lt hlast]
          have : i.1 + 1 + ℓ - 1 = i.1 + ℓ := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        · have heq : i.1 + 1 = ℓ := by omega
          rw [heq, Nat.mod_self]
          have : 0 + ℓ - 1 = i.1 := by omega
          rw [this, Nat.mod_eq_of_lt i.2]
      have hsymm : dOut i = (dIn (nextIdx i)).symm := by
        apply Dart.ext
        simp only [dOut, dIn, Dart.symm, Prod.swap, hprev_next]
      refine ⟨?_, Or.inr hsymm⟩
      rw [hsymm]
      exact (dIn (nextIdx i)).symm_ne

/-- Any simple cycle `C` of length `> 3` in `TriangleTruncation G` (for cubic `G`) projects to
a simple cycle `W` of `G` with `C.length ≤ 3 * W.length`. -/
theorem cubic_truncation_cycle_proj (hcubic : IsCubic G) {C : List G.Dart}
    (hC : IsSimpleCycle (TriangleTruncation G) C) (hgt3 : 3 < C.length) :
    ∃ W : List V, IsSimpleCycle G W ∧ C.length ≤ 3 * W.length := by
  have hCpos : 0 < C.length := by omega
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
      intro d hd; rw [List.mem_toFinset] at hd
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd
      exact mem_dartFiber.mpr (hconst j hj)
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hC.2.1, card_dartFiber, hcubic v₀] at hcard
    omega
  obtain ⟨r, hr_lt, hr_ne⟩ := hex_step
  set R := C.rotate (r + 1)
  have hR : IsSimpleCycle (TriangleTruncation G) R := hC.rotate (r + 1)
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
  set runs := dartRuns R
  set W := dartRunVerts R
  have hWlen : W.length = runs.length := dartRunVerts_length R
  have hge2 : ∀ i (hi : i < runs.length), 2 ≤ (runs[i]'hi).length :=
    dartRuns_cycle_length_ge_two hR hwrap
  have hflat : runs.flatten = R := dartRuns_flatten R
  have hnodup_flat : runs.flatten.Nodup := hflat.symm ▸ hR.2.1
  have hdisj : List.Pairwise List.Disjoint runs := (List.nodup_flatten.mp hnodup_flat).2
  have hnodup_each : ∀ g ∈ runs, g.Nodup := (List.nodup_flatten.mp hnodup_flat).1
  have hle3 : ∀ i (hi : i < runs.length), (runs[i]'hi).length ≤ 3 := by
    intro i hi
    set g := runs[i]'hi
    set v := (g.head (dartRuns_ne_nil_of_mem (List.getElem_mem hi))).fst
    have hsub : g.toFinset ⊆ dartFiber (G := G) v := by
      intro d hd; rw [List.mem_toFinset] at hd
      exact mem_dartFiber.mpr (dartRuns_const_fst (List.getElem_mem hi) d hd _ (List.head_mem _))
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup (hnodup_each g (List.getElem_mem hi)), card_dartFiber, hcubic v] at hcard
    exact hcard
  have hWnodup : W.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    by_contra hne
    have hij_ne : i ≠ j := fun h => hne (Fin.ext h)
    have hlt_or : i < j ∨ j < i := by omega
    have hcontra : ∀ a b (ha : a < W.length) (hb : b < W.length), a < b → W[a]'ha = W[b]'hb → False := by
      intro a b ha hb hab heqab
      have ha' : a < runs.length := by omega
      have hb' : b < runs.length := by omega
      have hv_eq : (runs[a].head (dartRuns_ne_nil_of_mem (List.getElem_mem ha'))).fst =
          (runs[b].head (dartRuns_ne_nil_of_mem (List.getElem_mem hb'))).fst := by
        have h1 := dartRunVerts_getElem R a ha'
        have h2 := dartRunVerts_getElem R b hb'
        simpa [W, h1, h2] using heqab
      set v := (runs[a].head (dartRuns_ne_nil_of_mem (List.getElem_mem ha'))).fst
      have hsub_a : (runs[a]'ha').toFinset ⊆ dartFiber (G := G) v := fun d hd =>
        mem_dartFiber.mpr (dartRuns_const_fst (List.getElem_mem ha') d (List.mem_toFinset.mp hd) _ (List.head_mem _))
      have hsub_b : (runs[b]'hb').toFinset ⊆ dartFiber (G := G) v := fun d hd =>
        mem_dartFiber.mpr ((dartRuns_const_fst (List.getElem_mem hb') d (List.mem_toFinset.mp hd) _ (List.head_mem _)).trans hv_eq.symm)
      have hdisj_ab : Disjoint (runs[a]'ha').toFinset (runs[b]'hb').toFinset := by
        rw [Finset.disjoint_left]; intro d hda hdb
        exact List.pairwise_iff_getElem.mp hdisj a b ha' hb' hab (List.mem_toFinset.mp hda) (List.mem_toFinset.mp hdb)
      have hcard_union : ((runs[a]'ha').toFinset ∪ (runs[b]'hb').toFinset).card ≤ 3 := by
        have h := Finset.card_le_card (Finset.union_subset hsub_a hsub_b)
        rwa [card_dartFiber, hcubic v] at h
      rw [Finset.card_union_of_disjoint hdisj_ab,
        List.toFinset_card_of_nodup (hnodup_each _ (List.getElem_mem ha')),
        List.toFinset_card_of_nodup (hnodup_each _ (List.getElem_mem hb'))] at hcard_union
      have h2a := hge2 a ha'
      have h2b := hge2 b hb'
      omega
    rcases hlt_or with hlt | hlt
    · exact hcontra i j hi hj hlt heq
    · exact hcontra j i hj hi hlt heq.symm
  have hWge3 : 3 ≤ W.length := by
    have hRge2 : 2 ≤ runs.length := by
      by_contra hlt
      have h01 : runs.length = 0 ∨ runs.length = 1 := by omega
      rcases h01 with h0 | h1
      · have hnil : runs = [] := List.eq_nil_of_length_eq_zero h0
        rw [hnil] at hflat; simp [← hflat] at hRpos
      · obtain ⟨g, hg⟩ := List.length_eq_one_iff.mp h1
        rw [hg, List.flatten_singleton] at hflat
        have hconst := dartRuns_const_fst (L := R) (hg ▸ List.mem_cons_self)
        rw [hflat] at hconst
        exact hwrap (hconst _ (List.getElem_mem _) _ (List.getElem_mem _))
    by_contra hlt3
    have hlen2 : runs.length = 2 := by omega
    have hg₀_ne : (runs[0]'(by omega)) ≠ [] := dartRuns_ne_nil_of_mem (List.getElem_mem _)
    have hg₁_ne : (runs[1]'(by omega)) ≠ [] := dartRuns_ne_nil_of_mem (List.getElem_mem _)
    have hg₀_pos : 0 < (runs[0]'(by omega)).length := List.length_pos_of_ne_nil hg₀_ne
    have hg₁_pos : 0 < (runs[1]'(by omega)).length := List.length_pos_of_ne_nil hg₁_ne
    obtain ⟨h0_lt, h0_eq⟩ := flatten_getElem_of_runs (R := runs) 0 (by omega) 0 hg₀_pos
    obtain ⟨hlast_lt, hlast_eq⟩ := flatten_getElem_of_runs (R := runs) 1 (by omega)
      ((runs[1]'(by omega)).length - 1) (by omega)
    have hstep_end := dartRuns_offset_step (R := runs) 1 (by omega)
    have htake2 : runs.take 2 = runs := List.take_of_length_le (by omega)
    rw [htake2, hflat] at hstep_end
    have hR0 : R[0]'hRpos = (runs[0]'(by omega)).head hg₀_ne := by
      have ha : R[0]'hRpos = runs.flatten[(runs.take 0).flatten.length + 0]'h0_lt := by
        simp only [← hflat, List.take_zero, List.flatten_nil, List.length_nil, Nat.add_zero]
      rw [ha, h0_eq, List.head_eq_getElem_zero]
    have hRlast : R[R.length - 1]'(by omega) = (runs[1]'(by omega)).getLast hg₁_ne := by
      have ha : R[R.length - 1]'(by omega) =
          runs.flatten[(runs.take 1).flatten.length + ((runs[1]'(by omega)).length - 1)]'hlast_lt := by
        simp only [← hflat]; congr 1; rw [hflat]; omega
      rw [ha, hlast_eq, List.getLast_eq_getElem]
    have hadj_mid := dartRuns_boundary_adj_in_path hR.toSimplePath 0 (by change 0 + 1 < runs.length; omega)
    have hne_mid := dartRuns_adj_fst_ne R 0 (by change 0 + 1 < runs.length; omega)
    have hsymm_mid : (runs[1]'(by omega)).head hg₁_ne = ((runs[0]'(by omega)).getLast hg₀_ne).symm :=
      cliqueReplacement_eq_symm_of_fst_ne hadj_mid hne_mid
    have hadj_wrap : (TriangleTruncation G).Adj ((runs[1]'(by omega)).getLast hg₁_ne) ((runs[0]'(by omega)).head hg₀_ne) := by
      have hstep := hR.2.2 ⟨R.length - 1, by omega⟩
      have hmod : (R.length - 1 + 1) % R.length = 0 := by
        have : R.length - 1 + 1 = R.length := by omega
        rw [this, Nat.mod_self]
      simp only [hmod, hR0, hRlast] at hstep; exact hstep
    have hsymm_wrap : (runs[0]'(by omega)).head hg₀_ne = ((runs[1]'(by omega)).getLast hg₁_ne).symm :=
      cliqueReplacement_eq_symm_of_fst_ne hadj_wrap (by rwa [← hR0, ← hRlast])
    have hfst_g₀ : ((runs[0]'(by omega)).head hg₀_ne).fst = ((runs[0]'(by omega)).getLast hg₀_ne).fst :=
      dartRuns_const_fst (List.getElem_mem _) _ (List.head_mem _) _ (List.getLast_mem _)
    have hsnd_g₀ : ((runs[0]'(by omega)).head hg₀_ne).snd = ((runs[0]'(by omega)).getLast hg₀_ne).snd := by
      have h1 : ((runs[0]'(by omega)).head hg₀_ne).snd = ((runs[1]'(by omega)).getLast hg₁_ne).fst := by
        rw [hsymm_wrap]; rfl
      have h2 : ((runs[1]'(by omega)).getLast hg₁_ne).fst = ((runs[1]'(by omega)).head hg₁_ne).fst :=
        dartRuns_const_fst (List.getElem_mem _) _ (List.getLast_mem _) _ (List.head_mem _)
      have h3 : ((runs[1]'(by omega)).head hg₁_ne).fst = ((runs[0]'(by omega)).getLast hg₀_ne).snd := by
        rw [hsymm_mid]; rfl
      exact h1.trans (h2.trans h3)
    have hdart_eq : (runs[0]'(by omega)).head hg₀_ne = (runs[0]'(by omega)).getLast hg₀_ne :=
      Dart.ext _ _ (Prod.ext hfst_g₀ hsnd_g₀)
    have hg₀_ge2 := hge2 0 (by omega)
    rw [List.head_eq_getElem_zero, List.getLast_eq_getElem] at hdart_eq
    have hidx := (List.Nodup.getElem_inj_iff (hnodup_each _ (List.getElem_mem _))).mp hdart_eq
    omega
  have hWadj : ∀ i : Fin W.length,
      G.Adj W[i.1] (W[(i.1 + 1) % W.length]'(Nat.mod_lt _ (by omega))) := by
    intro i
    have hi : i.1 < runs.length := by omega
    by_cases hlast : i.1 + 1 < runs.length
    · have hmod : (i.1 + 1) % W.length = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod]
      have h1 := dartRunVerts_getElem R i.1 hi
      have h2 := dartRunVerts_getElem R (i.1 + 1) hlast
      simp only [W, h1, h2]
      have hconst := dartRuns_const_fst (List.getElem_mem hi)
        _ (List.head_mem (dartRuns_ne_nil_of_mem (List.getElem_mem hi)))
        _ (List.getLast_mem (dartRuns_ne_nil_of_mem (List.getElem_mem hi)))
      rw [hconst]
      exact adj_fst_of_cliqueReplacement_adj
        (dartRuns_boundary_adj_in_path hR.toSimplePath i.1 hlast)
        (dartRuns_adj_fst_ne R i.1 hlast)
    · have hi_eq : i.1 = runs.length - 1 := by omega
      have hmod : (i.1 + 1) % W.length = 0 := by
        have : i.1 + 1 = W.length := by omega
        rw [this, Nat.mod_self]
      simp only [hmod]
      have h1 := dartRunVerts_getElem R i.1 hi
      have h2 := dartRunVerts_getElem R 0 (by change 0 < runs.length; omega)
      simp only [W, h1, h2]
      have hg_pos : 0 < (runs[i.1]'hi).length := List.length_pos_of_ne_nil (dartRuns_ne_nil_of_mem (List.getElem_mem hi))
      have hg0_pos : 0 < (runs[0]'(by omega)).length := List.length_pos_of_ne_nil (dartRuns_ne_nil_of_mem (List.getElem_mem _))
      obtain ⟨hlast_lt, hlast_eq⟩ := flatten_getElem_of_runs (R := runs) i.1 hi ((runs[i.1]'hi).length - 1) (by omega)
      obtain ⟨h0_lt, h0_eq⟩ := flatten_getElem_of_runs (R := runs) 0 (by omega) 0 hg0_pos
      have hstep_end := dartRuns_offset_step (R := runs) i.1 hi
      have htake_all : runs.take (i.1 + 1) = runs := List.take_of_length_le (by omega)
      rw [htake_all, hflat] at hstep_end
      have hRlast_eq : (R[R.length - 1]'(by omega)).fst =
          ((runs[i.1]'hi).head (dartRuns_ne_nil_of_mem (List.getElem_mem hi))).fst := by
        have ha : R[R.length - 1]'(by omega) =
            runs.flatten[(runs.take i.1).flatten.length + ((runs[i.1]'hi).length - 1)]'hlast_lt := by
          simp only [← hflat]; congr 1; rw [hflat]; omega
        rw [ha, hlast_eq]
        exact dartRuns_const_fst (List.getElem_mem hi) _ (List.getElem_mem _) _ (List.head_mem _)
      have hR0_eq : (R[0]'hRpos).fst =
          ((runs[0]'(by omega)).head (dartRuns_ne_nil_of_mem (List.getElem_mem _))).fst := by
        have ha : R[0]'hRpos = runs.flatten[(runs.take 0).flatten.length + 0]'h0_lt := by
          simp only [← hflat, List.take_zero, List.flatten_nil, List.length_nil, Nat.add_zero]
        rw [ha, h0_eq, List.head_eq_getElem_zero]
      rw [← hRlast_eq, ← hR0_eq]
      have hstep := hR.2.2 ⟨R.length - 1, by omega⟩
      have hmodR : (R.length - 1 + 1) % R.length = 0 := by
        have : R.length - 1 + 1 = R.length := by omega
        rw [this, Nat.mod_self]
      simp only [hmodR] at hstep
      exact adj_fst_of_cliqueReplacement_adj hstep hwrap
  have hlen_bound : C.length ≤ 3 * W.length := by
    rw [← hRlen, ← hflat, List.length_flatten, hWlen]
    have hsum : (runs.map List.length).sum ≤ runs.length * 3 := by
      have hle : ∀ x ∈ runs.map List.length, x ≤ 3 := by
        intro x hx; rw [List.mem_map] at hx
        obtain ⟨g, hg, rfl⟩ := hx
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hg
        exact hle3 idx hidx
      have := List.sum_le_length_nsmul (runs.map List.length) 3 hle
      simpa [smul_eq_mul] using this
    omega
  exact ⟨W, ⟨hWge3, hWnodup, hWadj⟩, hlen_bound⟩

end Theorem2A

/-- **Theorem 2A (Exact Quantitative Cubic Triangle-Truncation Circumference Law):**
For every finite nonempty cubic simple graph `G`, `c(T(G)) = 3 * c(G)`. -/
theorem cubic_truncation_circumference_eq_three_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] (hcubic : IsCubic G) :
    circumference (TriangleTruncation G) = 3 * circumference G := by
  have hcG_ge3 : 3 ≤ circumference G :=
    three_le_circumference_of_min_degree_ge_two (fun v => by rw [hcubic v]; omega)
  have hge : 3 * circumference G ≤ circumference (TriangleTruncation G) := by
    obtain ⟨L, hL, hLlen⟩ := hasCycleOfLength_circumference (by omega : 0 < circumference G)
    rw [← hLlen]
    exact (cubic_truncation_cycle_lift hcubic hL).le_circumference
  have hle : circumference (TriangleTruncation G) ≤ 3 * circumference G := by
    rw [circumference_le_iff]
    intro C hC
    by_cases hgt3 : 3 < C.length
    · obtain ⟨W, hW, hbound⟩ := cubic_truncation_cycle_proj hcubic hC hgt3
      exact hbound.trans (Nat.mul_le_mul_left 3 hW.length_le_circumference)
    · omega
  exact le_antisymm hle hge

/-- **Theorem 2A Corollary (Cubic Truncation Hamiltonicity Equivalence):**
For every finite nonempty cubic simple graph `G`, `T(G)` is Hamiltonian iff `G` is Hamiltonian. -/
theorem cubic_truncation_isHamiltonian_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] (hcubic : IsCubic G) :
    IsHamiltonian (TriangleTruncation G) ↔ IsHamiltonian G := by
  have hcard_ge4 : 4 ≤ Fintype.card V := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have hdeg3 : (G.neighborFinset v).card = 3 := hcubic v
    have hvnot : v ∉ G.neighborFinset v := by simp [mem_neighborFinset]
    have h4 : (insert v (G.neighborFinset v)).card = 4 := by
      rw [Finset.card_insert_of_notMem hvnot, hdeg3]
    have hle := Finset.card_le_univ (insert v (G.neighborFinset v))
    omega
  have hcard_dart : Fintype.card G.Dart = 3 * Fintype.card V := card_dart_of_isKRegular hcubic
  rw [isHamiltonian_iff_circumference_eq_card (by omega),
    isHamiltonian_iff_circumference_eq_card (by omega),
    cubic_truncation_circumference_eq_three_mul hcubic, hcard_dart]
  omega

section Theorem2APath

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Any `k`-vertex simple path in a cubic graph `G` lifts to a `3 * k`-vertex simple path in
`TriangleTruncation G`. -/
theorem cubic_truncation_path_lift (hcubic : IsCubic G) {P : List V} (hP : IsSimplePath G P) :
    HasPathOfLength (TriangleTruncation G) (3 * P.length) := by
  classical
  set k := P.length
  have hk_pos : 0 < k := List.length_pos_of_ne_nil hP.1
  have hex_block : ∀ i : Fin k, ∃ t : G.Dart × G.Dart × G.Dart,
      t.1.fst = P[i.1] ∧ t.2.1.fst = P[i.1] ∧ t.2.2.fst = P[i.1] ∧
      t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2 ∧
      (∀ hi : 0 < i.1, t.1.snd = P[i.1 - 1]'(by omega)) ∧
      (∀ hi : i.1 + 1 < k, t.2.2.snd = P[i.1 + 1]'hi) := by
    intro i
    let v := P[i.1]
    have hcard3 : (G.neighborFinset v).card = 3 := hcubic v
    by_cases h0 : 0 < i.1
    · by_cases h1 : i.1 + 1 < k
      · let u := P[i.1 - 1]'(by omega)
        let w := P[i.1 + 1]'h1
        have hvu : G.Adj v u := (hP.2.2 (i.1 - 1) (by omega)).symm |> fun h => by
          have hsub : i.1 - 1 + 1 = i.1 := by omega
          simpa [v, u, hsub] using h
        have hvw : G.Adj v w := hP.2.2 i.1 h1
        have huw : u ≠ w := fun h => by
          have := (List.Nodup.getElem_inj_iff hP.2.1).mp h; omega
        have hcard_er : 0 < (((G.neighborFinset v).erase u).erase w).card := by
          have ha := Finset.pred_card_le_card_erase (s := G.neighborFinset v) (a := u)
          have hb := Finset.pred_card_le_card_erase (s := (G.neighborFinset v).erase u) (a := w)
          omega
        obtain ⟨z, hz⟩ := Finset.card_pos.mp hcard_er
        simp only [Finset.mem_erase, mem_neighborFinset] at hz
        refine ⟨(⟨(v, u), hvu⟩, ⟨(v, z), hz.2.2⟩, ⟨(v, w), hvw⟩), rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · intro h; exact hz.2.1 (congrArg (fun d : G.Dart => d.snd) h).symm
        · intro h; exact hz.1 (congrArg (fun d : G.Dart => d.snd) h)
        · intro h; exact huw (congrArg (fun d : G.Dart => d.snd) h)
        · intro _; rfl
        · intro _; rfl
      · let u := P[i.1 - 1]'(by omega)
        have hvu : G.Adj v u := (hP.2.2 (i.1 - 1) (by omega)).symm |> fun h => by
          have hsub : i.1 - 1 + 1 = i.1 := by omega
          simpa [v, u, hsub] using h
        have hcard_er1 : ((G.neighborFinset v).erase u).card = 2 := by
          rw [Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hvu), hcard3]
        obtain ⟨z₁, z₂, hz12, hset⟩ := Finset.card_eq_two.mp hcard_er1
        have hz1 : z₁ ∈ (G.neighborFinset v).erase u := by rw [hset]; simp
        have hz2 : z₂ ∈ (G.neighborFinset v).erase u := by rw [hset]; simp
        simp only [Finset.mem_erase, mem_neighborFinset] at hz1 hz2
        refine ⟨(⟨(v, u), hvu⟩, ⟨(v, z₁), hz1.2⟩, ⟨(v, z₂), hz2.2⟩), rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · intro h; exact hz1.1 (congrArg (fun d : G.Dart => d.snd) h).symm
        · intro h; exact hz12 (congrArg (fun d : G.Dart => d.snd) h)
        · intro h; exact hz2.1 (congrArg (fun d : G.Dart => d.snd) h).symm
        · intro _; rfl
        · intro h'; exact absurd h' h1
    · by_cases h1 : i.1 + 1 < k
      · let w := P[i.1 + 1]'h1
        have hvw : G.Adj v w := hP.2.2 i.1 h1
        have hcard_er1 : ((G.neighborFinset v).erase w).card = 2 := by
          rw [Finset.card_erase_of_mem ((mem_neighborFinset _ _ _).mpr hvw), hcard3]
        obtain ⟨z₁, z₂, hz12, hset⟩ := Finset.card_eq_two.mp hcard_er1
        have hz1 : z₁ ∈ (G.neighborFinset v).erase w := by rw [hset]; simp
        have hz2 : z₂ ∈ (G.neighborFinset v).erase w := by rw [hset]; simp
        simp only [Finset.mem_erase, mem_neighborFinset] at hz1 hz2
        refine ⟨(⟨(v, z₁), hz1.2⟩, ⟨(v, z₂), hz2.2⟩, ⟨(v, w), hvw⟩), rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · intro h; exact hz12 (congrArg (fun d : G.Dart => d.snd) h)
        · intro h; exact hz2.1 (congrArg (fun d : G.Dart => d.snd) h)
        · intro h; exact hz1.1 (congrArg (fun d : G.Dart => d.snd) h)
        · intro h'; exact absurd h' h0
        · intro _; rfl
      · obtain ⟨z₁, z₂, z₃, h12, h13, h23, hset⟩ := Finset.card_eq_three.mp hcard3
        have hz1 : G.Adj v z₁ := (mem_neighborFinset _ _ _).mp (by rw [hset]; simp)
        have hz2 : G.Adj v z₂ := (mem_neighborFinset _ _ _).mp (by rw [hset]; simp)
        have hz3 : G.Adj v z₃ := (mem_neighborFinset _ _ _).mp (by rw [hset]; simp)
        refine ⟨(⟨(v, z₁), hz1⟩, ⟨(v, z₂), hz2⟩, ⟨(v, z₃), hz3⟩), rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · intro h; exact h12 (congrArg (fun d : G.Dart => d.snd) h)
        · intro h; exact h23 (congrArg (fun d : G.Dart => d.snd) h)
        · intro h; exact h13 (congrArg (fun d : G.Dart => d.snd) h)
        · intro h'; exact absurd h' h0
        · intro h'; exact absurd h' h1
  let blk (i : Fin k) := Classical.choose (hex_block i)
  have hblk (i : Fin k) := Classical.choose_spec (hex_block i)
  let lifted : List G.Dart :=
    List.ofFn (fun m : Fin (3 * k) =>
      let i : Fin k := ⟨m.1 / 3, by omega⟩
      match m.1 % 3 with
      | 0 => (blk i).1
      | 1 => (blk i).2.1
      | _ => (blk i).2.2)
  refine ⟨lifted, ⟨?_, ?_, ?_⟩, by simp [lifted]⟩
  · intro hnil
    have hlen : lifted.length = 0 := by simp [hnil]
    simp [lifted] at hlen; omega
  · rw [List.nodup_ofFn]
    intro m₁ m₂ heq
    have hfst : ∀ m : Fin (3 * k),
        (match m.1 % 3 with
        | 0 => (blk ⟨m.1 / 3, by omega⟩).1
        | 1 => (blk ⟨m.1 / 3, by omega⟩).2.1
        | _ => (blk ⟨m.1 / 3, by omega⟩).2.2).fst = P[m.1 / 3]'(by omega) := by
      intro m
      have hr : m.1 % 3 = 0 ∨ m.1 % 3 = 1 ∨ m.1 % 3 = 2 := by omega
      rcases hr with h | h | h
      · simp only [h]; exact (hblk ⟨m.1 / 3, by omega⟩).1
      · simp only [h]; exact (hblk ⟨m.1 / 3, by omega⟩).2.1
      · simp only [h]; exact (hblk ⟨m.1 / 3, by omega⟩).2.2.1
    have hP_eq : P[m₁.1 / 3]'(by omega) = P[m₂.1 / 3]'(by omega) := by
      have := congrArg (fun d : G.Dart => d.fst) heq
      rwa [hfst m₁, hfst m₂] at this
    have hq_eq : m₁.1 / 3 = m₂.1 / 3 := (List.Nodup.getElem_inj_iff hP.2.1).mp hP_eq
    set i : Fin k := ⟨m₁.1 / 3, by omega⟩
    have hi2 : (⟨m₂.1 / 3, by omega⟩ : Fin k) = i := Fin.ext hq_eq.symm
    have hs := hblk i
    have hr1 : m₁.1 % 3 = 0 ∨ m₁.1 % 3 = 1 ∨ m₁.1 % 3 = 2 := by omega
    have hr2 : m₂.1 % 3 = 0 ∨ m₂.1 % 3 = 1 ∨ m₂.1 % 3 = 2 := by omega
    have hr_eq : m₁.1 % 3 = m₂.1 % 3 := by
      rcases hr1 with h1 | h1 | h1 <;> rcases hr2 with h2 | h2 | h2
      · omega
      · simp only [h1, h2, hi2] at heq; exact absurd heq hs.2.2.2.1
      · simp only [h1, h2, hi2] at heq; exact absurd heq hs.2.2.2.2.2.1
      · simp only [h1, h2, hi2] at heq; exact absurd heq.symm hs.2.2.2.1
      · omega
      · simp only [h1, h2, hi2] at heq; exact absurd heq hs.2.2.2.2.1
      · simp only [h1, h2, hi2] at heq; exact absurd heq.symm hs.2.2.2.2.2.1
      · simp only [h1, h2, hi2] at heq; exact absurd heq.symm hs.2.2.2.2.1
      · omega
    exact Fin.ext (by omega)
  · intro m hm
    have hm_lt : m + 1 < 3 * k := by simpa [lifted] using hm
    simp only [lifted, List.getElem_ofFn]
    set i : Fin k := ⟨m / 3, by omega⟩
    have hs := hblk i
    have hr : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hr with h0 | h1 | h2
    · have hq1 : (m + 1) / 3 = m / 3 := by omega
      have hr1 : (m + 1) % 3 = 1 := by omega
      simp only [h0, hq1, hr1]
      exact ⟨hs.2.2.2.1, Or.inl (hs.1.trans hs.2.1.symm)⟩
    · have hq1 : (m + 1) / 3 = m / 3 := by omega
      have hr1 : (m + 1) % 3 = 2 := by omega
      simp only [h1, hq1, hr1]
      exact ⟨hs.2.2.2.2.1, Or.inl (hs.2.1.trans hs.2.2.1.symm)⟩
    · have hq1 : (m + 1) / 3 = m / 3 + 1 := by omega
      have hr1 : (m + 1) % 3 = 0 := by omega
      simp only [h2, hq1, hr1]
      set j : Fin k := ⟨m / 3 + 1, by omega⟩
      have hsj := hblk j
      have hsymm : (blk i).2.2 = (blk j).1.symm := by
        apply Dart.ext
        apply Prod.ext
        · change (blk i).2.2.fst = (blk j).1.snd
          rw [hs.2.2.1, hsj.2.2.2.2.2.2.1 (by show 0 < m / 3 + 1; omega)]
          simp [i, j]
        · change (blk i).2.2.snd = (blk j).1.fst
          rw [hs.2.2.2.2.2.2.2 (by show m / 3 + 1 < k; omega), hsj.1]
      refine ⟨?_, Or.inr hsymm⟩
      rw [hsymm]
      exact (blk j).1.symm_ne

/-- For a finite cubic simple graph `G`, a simple path `P'` in `TriangleTruncation G` yields a
simple path `W` in `G` with `P'.length ≤ 3 * W.length`. The proof uses coverage of the base
vertices of `P'` to derive this bound. -/
theorem cubic_truncation_path_proj (hcubic : IsCubic G) {P' : List G.Dart}
    (hP' : IsSimplePath (TriangleTruncation G) P') :
    ∃ W : List V, IsSimplePath G W ∧ P'.length ≤ 3 * W.length := by
  set runs := dartRuns P'
  set W := dartRunVerts P'
  have hWlen : W.length = runs.length := dartRunVerts_length P'
  have hflat : runs.flatten = P' := dartRuns_flatten P'
  have hnodup_flat : runs.flatten.Nodup := hflat.symm ▸ hP'.2.1
  have hdisj : List.Pairwise List.Disjoint runs := (List.nodup_flatten.mp hnodup_flat).2
  have hnodup_each : ∀ g ∈ runs, g.Nodup := (List.nodup_flatten.mp hnodup_flat).1
  have hWne : W ≠ [] := by
    intro h
    have h0 : runs.length = 0 := by
      have : W.length = 0 := by simp [h]
      omega
    have hnil : runs = [] := List.eq_nil_of_length_eq_zero h0
    rw [hnil] at hflat; exact hP'.1 hflat.symm
  have hWadj : ∀ (i : ℕ) (hi : i + 1 < W.length), G.Adj W[i] W[i + 1] := by
    intro i hi
    have hi' : i + 1 < runs.length := by omega
    have h1 := dartRunVerts_getElem P' i (by change i < runs.length; omega)
    have h2 := dartRunVerts_getElem P' (i + 1) hi'
    simp only [W, h1, h2]
    have hconst := dartRuns_const_fst (List.getElem_mem (by omega : i < runs.length))
      _ (List.head_mem (dartRuns_ne_nil_of_mem (List.getElem_mem _)))
      _ (List.getLast_mem (dartRuns_ne_nil_of_mem (List.getElem_mem _)))
    rw [hconst]
    exact adj_fst_of_cliqueReplacement_adj
      (dartRuns_boundary_adj_in_path hP' i hi')
      (dartRuns_adj_fst_ne P' i hi')
  have hinterior_nodup : ∀ (i j : ℕ) (hi : i < W.length) (hj : j < W.length),
      0 < i → i < j → j + 1 < W.length → W[i] ≠ W[j] := by
    intro i j hi hj hi0 hij hj1 heq
    have hi' : i < runs.length := by omega
    have hj' : j < runs.length := by omega
    have hv_eq : (runs[i].head (dartRuns_ne_nil_of_mem (List.getElem_mem hi'))).fst =
        (runs[j].head (dartRuns_ne_nil_of_mem (List.getElem_mem hj'))).fst := by
      have h1 := dartRunVerts_getElem P' i hi'
      have h2 := dartRunVerts_getElem P' j hj'
      simpa [W, h1, h2] using heq
    set v := (runs[i].head (dartRuns_ne_nil_of_mem (List.getElem_mem hi'))).fst
    have hsub_i : (runs[i]'hi').toFinset ⊆ dartFiber (G := G) v := fun d hd =>
      mem_dartFiber.mpr (dartRuns_const_fst (List.getElem_mem hi') d (List.mem_toFinset.mp hd) _ (List.head_mem _))
    have hsub_j : (runs[j]'hj').toFinset ⊆ dartFiber (G := G) v := fun d hd =>
      mem_dartFiber.mpr ((dartRuns_const_fst (List.getElem_mem hj') d (List.mem_toFinset.mp hd) _ (List.head_mem _)).trans hv_eq.symm)
    have hdisj_ij : Disjoint (runs[i]'hi').toFinset (runs[j]'hj').toFinset := by
      rw [Finset.disjoint_left]; intro d hdi hdj
      exact List.pairwise_iff_getElem.mp hdisj i j hi' hj' hij (List.mem_toFinset.mp hdi) (List.mem_toFinset.mp hdj)
    have hcard_union : ((runs[i]'hi').toFinset ∪ (runs[j]'hj').toFinset).card ≤ 3 := by
      have h := Finset.card_le_card (Finset.union_subset hsub_i hsub_j)
      rwa [card_dartFiber, hcubic v] at h
    rw [Finset.card_union_of_disjoint hdisj_ij,
      List.toFinset_card_of_nodup (hnodup_each _ (List.getElem_mem hi')),
      List.toFinset_card_of_nodup (hnodup_each _ (List.getElem_mem hj'))] at hcard_union
    have h2i : 2 ≤ (runs[i]'hi').length := dartRuns_interior_length_ge_two hP' i hi0 (by change i + 1 < runs.length; omega)
    have h2j : 2 ≤ (runs[j]'hj').length := dartRuns_interior_length_ge_two hP' j (by omega) (by change j + 1 < runs.length; omega)
    omega
  let a : ℕ := if W.head hWne ∈ W.tail then 1 else 0
  let W₁ : List V := W.drop a
  have hW₁_ne : W₁ ≠ [] := by
    by_cases hhead : W.head hWne ∈ W.tail
    · have ha : a = 1 := by simp [a, hhead]
      have hWtail_ne : W.tail ≠ [] := by intro h; rw [h] at hhead; simp at hhead
      simpa [W₁, ha, List.drop_one] using hWtail_ne
    · have ha : a = 0 := by simp [a, hhead]
      simpa [W₁, ha] using hWne
  have hW₁_finset : W₁.toFinset = W.toFinset := by
    by_cases hhead : W.head hWne ∈ W.tail
    · have ha : a = 1 := by simp [a, hhead]
      ext x
      simp only [W₁, ha, List.drop_one, List.mem_toFinset]
      cases hWc : W with
      | nil => exact absurd hWc hWne
      | cons y ys =>
        simp only [hWc, List.head_cons, List.tail_cons] at hhead ⊢
        exact ⟨List.mem_cons_of_mem y, fun hx => (List.mem_cons.mp hx).elim (fun hxy => hxy ▸ hhead) id⟩
    · have ha : a = 0 := by simp [a, hhead]
      simp [W₁, ha]
  have hW₁_dropLast_nodup : W₁.dropLast.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    by_contra hne
    have hlt_or : i < j ∨ j < i := by have : i ≠ j := fun h => hne (Fin.ext h); omega
    have hcontra : ∀ u v (hu : u < W₁.dropLast.length) (hv : v < W₁.dropLast.length),
        u < v → W₁.dropLast[u]'hu = W₁.dropLast[v]'hv → False := by
      intro u v hu hv huv hequv
      rw [List.length_dropLast] at hu hv
      have hW₁len : W₁.length = W.length - a := List.length_drop
      have huW : a + u < W.length := by omega
      have hvW : a + v < W.length := by omega
      have hv1W : a + v + 1 < W.length := by omega
      have heqW : W[a + u]'huW = W[a + v]'hvW := by
        have h1 : W₁.dropLast[u]'(by rw [List.length_dropLast]; exact hu) = W[a + u]'huW := by
          rw [List.getElem_dropLast]; simp [W₁]
        have h2 : W₁.dropLast[v]'(by rw [List.length_dropLast]; exact hv) = W[a + v]'hvW := by
          rw [List.getElem_dropLast]; simp [W₁]
        simpa [h1, h2] using hequv
      by_cases hau : 0 < a + u
      · exact hinterior_nodup (a + u) (a + v) huW hvW hau (by omega) hv1W heqW
      · have ha0 : a = 0 := by omega
        have hu0 : u = 0 := by omega
        have hnot_head : W.head hWne ∉ W.tail := by
          intro hmem; have : a = 1 := by simp [a, hmem]
          omega
        apply hnot_head
        rw [List.head_eq_getElem_zero]
        have hveq : W[0]'(by omega) = W[v]'(by omega) := by simpa [ha0, hu0] using heqW
        rw [hveq]
        have htail_len : v - 1 < W.tail.length := by rw [List.length_tail]; omega
        have htail_get : W.tail[v - 1]'htail_len = W[v]'(by omega) := by
          rw [List.getElem_tail]; congr 1; omega
        rw [← htail_get]
        exact List.getElem_mem htail_len
    rcases hlt_or with hlt | hlt
    · exact hcontra i j hi hj hlt heq
    · exact hcontra j i hj hi hlt heq.symm
  let W₂ : List V := if W₁.getLast hW₁_ne ∈ W₁.dropLast then W₁.dropLast else W₁
  have hW₂_ne : W₂ ≠ [] := by
    by_cases hlast : W₁.getLast hW₁_ne ∈ W₁.dropLast
    · simp only [W₂, hlast, ↓reduceIte]
      intro hnil; rw [hnil] at hlast; simp at hlast
    · simp only [W₂, hlast, ↓reduceIte]; exact hW₁_ne
  have hW₂_nodup : W₂.Nodup := by
    by_cases hlast : W₁.getLast hW₁_ne ∈ W₁.dropLast
    · simp only [W₂, hlast, ↓reduceIte]; exact hW₁_dropLast_nodup
    · simp only [W₂, hlast, ↓reduceIte]
      rw [← List.dropLast_append_getLast hW₁_ne, List.nodup_append]
      refine ⟨hW₁_dropLast_nodup, List.nodup_singleton _, ?_⟩
      intro x hx y hy hxy
      simp only [List.mem_singleton] at hy; subst hy; subst hxy
      exact hlast hx
  have hW₂_finset : W₂.toFinset = W.toFinset := by
    rw [← hW₁_finset]
    by_cases hlast : W₁.getLast hW₁_ne ∈ W₁.dropLast
    · simp only [W₂, hlast, ↓reduceIte]
      ext x; simp only [List.mem_toFinset]
      conv_rhs => rw [← List.dropLast_append_getLast hW₁_ne]
      simp only [List.mem_append, List.mem_singleton]
      exact ⟨Or.inl, fun h => h.elim id (fun hx => hx ▸ hlast)⟩
    · simp only [W₂, hlast, ↓reduceIte]
  have hW₂_adj : ∀ (i : ℕ) (hi : i + 1 < W₂.length), G.Adj W₂[i] W₂[i + 1] := by
    intro i hi
    have hW₁_adj : ∀ (j : ℕ) (hj : j + 1 < W₁.length), G.Adj W₁[j] W₁[j + 1] := by
      intro j hj
      have hjW : a + j + 1 < W.length := by have : W₁.length = W.length - a := List.length_drop; omega
      simp only [W₁, List.getElem_drop]
      have hadd : a + (j + 1) = a + j + 1 := by omega
      simpa [hadd] using hWadj (a + j) hjW
    by_cases hlast : W₁.getLast hW₁_ne ∈ W₁.dropLast
    · simp only [W₂, hlast, ↓reduceIte] at hi ⊢
      rw [List.length_dropLast] at hi
      rw [List.getElem_dropLast, List.getElem_dropLast]
      exact hW₁_adj i (by omega)
    · simp only [W₂, hlast, ↓reduceIte] at hi ⊢
      exact hW₁_adj i hi
  have hP'_sub : P'.toFinset ⊆ W₂.toFinset.biUnion (dartFiber (G := G)) := by
    intro d hd
    rw [List.mem_toFinset, ← hflat, List.mem_flatten] at hd
    obtain ⟨g, hg, hdg⟩ := hd
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hg
    rw [Finset.mem_biUnion]
    refine ⟨W[idx]'(by omega), ?_, ?_⟩
    · rw [hW₂_finset, List.mem_toFinset]; exact List.getElem_mem _
    · rw [mem_dartFiber]
      have hget := dartRunVerts_getElem P' idx hidx
      simp only [W, hget]
      exact dartRuns_const_fst (List.getElem_mem hidx) d hdg _ (List.head_mem _)
  have hcard_le : P'.length ≤ 3 * W₂.length := by
    calc P'.length
        = P'.toFinset.card := (List.toFinset_card_of_nodup hP'.2.1).symm
      _ ≤ (W₂.toFinset.biUnion (dartFiber (G := G))).card := Finset.card_le_card hP'_sub
      _ ≤ ∑ v ∈ W₂.toFinset, (dartFiber (G := G) v).card := Finset.card_biUnion_le
      _ = ∑ v ∈ W₂.toFinset, 3 := Finset.sum_congr rfl (fun v _ => by rw [card_dartFiber, hcubic v])
      _ = 3 * W₂.toFinset.card := by simp [mul_comm]
      _ = 3 * W₂.length := by rw [List.toFinset_card_of_nodup hW₂_nodup]
  exact ⟨W₂, ⟨hW₂_ne, hW₂_nodup, hW₂_adj⟩, hcard_le⟩

end Theorem2APath

/-- **Theorem 2A (Exact Quantitative Cubic Triangle-Truncation Longest-Path Law):**
For every finite nonempty cubic simple graph `G`, `lp_V(T(G)) = 3 * lp_V(G)`. -/
theorem cubic_truncation_longestPathOrder_eq_three_mul {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] (hcubic : IsCubic G) :
    longestPathOrder (TriangleTruncation G) = 3 * longestPathOrder G := by
  have hge : 3 * longestPathOrder G ≤ longestPathOrder (TriangleTruncation G) := by
    obtain ⟨P, hP, hPlen⟩ := hasPathOfLength_longestPathOrder G
    rw [← hPlen]
    exact (cubic_truncation_path_lift hcubic hP).le_longestPathOrder
  have hle : longestPathOrder (TriangleTruncation G) ≤ 3 * longestPathOrder G := by
    rw [longestPathOrder_le_iff]
    intro P' hP'
    obtain ⟨W, hW, hbound⟩ := cubic_truncation_path_proj hcubic hP'
    exact hbound.trans (Nat.mul_le_mul_left 3 hW.length_le_longestPathOrder)
  exact le_antisymm hle hge

/-- **Theorem 2A Corollary (Cubic Truncation Traceability Equivalence):**
For every finite nonempty cubic simple graph `G`, `T(G)` has a Hamiltonian path iff `G` does. -/
theorem cubic_truncation_isTraceable_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] (hcubic : IsCubic G) :
    IsTraceable (TriangleTruncation G) ↔ IsTraceable G := by
  have : Nonempty G.Dart := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have hpos : 0 < (G.neighborFinset v).card := by rw [← SimpleGraph.degree, hcubic v]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨(v, w), (mem_neighborFinset _ _ _).mp hw⟩⟩
  have hcard_dart : Fintype.card G.Dart = 3 * Fintype.card V := card_dart_of_isKRegular hcubic
  rw [isTraceable_iff_longestPathOrder_eq_card, isTraceable_iff_longestPathOrder_eq_card,
    cubic_truncation_longestPathOrder_eq_three_mul hcubic, hcard_dart]
  omega

end LovaszVT
