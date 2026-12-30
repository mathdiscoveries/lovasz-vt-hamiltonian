/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LovaszVT.Basic

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Conv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Set

/-!
# Menger's Vertex-Transversal Theorem (`LovaszVT.Menger`)

Generated and checked by AI systems.

Proves Menger's finite-graph vertex-transversal theorem completely from first principles
over Mathlib `SimpleGraph` via Diestel's contraction/deletion induction:

> For any finite simple graph `G : SimpleGraph V`, vertex subsets `A B : Finset V`, and `k : ℕ`,
> if every `(A, B)`-vertex-separator `S : Finset V` (meeting every simple path from `A` to `B`)
> has `k ≤ S.card`, then there exist `k` pairwise vertex-disjoint simple `(A, B)`-paths in `G`.

`IsABPath.exists_minimal_subpath` trims an `(A, B)`-path so that its internal vertices avoid
`A ∪ B`. Each trimmed path uses only vertices of the original, so applying the lemma separately
preserves pairwise vertex-disjointness.
-/

@[expose] public section

namespace LovaszVT

open Finset SimpleGraph

section ABPathsAndSeparators

variable {V : Type*} {G : SimpleGraph V} {A B : Finset V}

theorem IsABPath.mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {P : List V}
    (h : IsABPath G₁ A B P) : IsABPath G₂ A B P :=
  ⟨h.1.mono hle, h.2⟩

theorem IsABPath.reverse {P : List V} (h : IsABPath G A B P) :
    IsABPath G B A P.reverse := by
  obtain ⟨hP, hne, hhead, hlast⟩ := h
  refine ⟨hP.reverse, by simpa using hne, ?_, ?_⟩
  · simpa [List.head_reverse] using hlast
  · simpa [List.getLast_reverse] using hhead

/-- Any walk from `u ∈ A` to `v ∈ B` avoiding `S` yields a simple `(A, B)`-path avoiding `S`. -/
theorem exists_isABPath_of_walk {u v : V} (hu : u ∈ A) (hv : v ∈ B)
    (p : G.Walk u v) {S : Finset V} (havoid : ∀ x ∈ p.support, x ∉ S) :
    ∃ P : List V, IsABPath G A B P ∧ ∀ x ∈ P, x ∉ S := by
  classical
  let q := p.toPath
  have hP : IsSimplePath G q.1.support := LovaszVT.Walk.IsPath.toSimplePath q.2
  have hne : q.1.support ≠ [] := hP.1
  have hhead : q.1.support.head hne = u := Walk.head_support q.1
  have hlast : q.1.support.getLast hne = v := Walk.getLast_support q.1
  refine ⟨q.1.support, ⟨hP, hne, hhead.symm ▸ hu, hlast.symm ▸ hv⟩, ?_⟩
  intro x hx
  exact havoid x (Walk.support_toPath_subset_support p hx)

/-- If `S` is an `(A, B)`-separator, then every walk from `u ∈ A` to `v ∈ B` hits `S`. -/
theorem IsABSeparator.hits_walk {S : Finset V} (hS : IsABSeparator G A B S)
    {u v : V} (hu : u ∈ A) (hv : v ∈ B) (p : G.Walk u v) :
    ∃ x ∈ p.support, x ∈ S := by
  by_contra hno
  push Not at hno
  obtain ⟨P, hP, havoid⟩ := exists_isABPath_of_walk hu hv p hno
  obtain ⟨x, hxP, hxS⟩ := hS P hP
  exact havoid x hxP hxS

/-- Trim from the last vertex in `A` to the first vertex in `B` at or after it.
The result may be a singleton when that last vertex lies in both sets. -/
theorem IsABPath.exists_minimal_subpath [DecidableEq V] {P : List V} (hP : IsABPath G A B P) :
    ∃ Q : List V, IsABPath G A B Q ∧ (∀ x ∈ Q, x ∈ P) ∧
      (∀ (i : ℕ) (hi : i < Q.length), 0 < i → Q[i]'hi ∉ A) ∧
      (∀ (i : ℕ) (hi : i < Q.length), i + 1 < Q.length → Q[i]'hi ∉ B) := by
  -- Step 1: Drop up to the LAST index `iA` of `P` with `P[iA] ∈ A`.
  obtain ⟨hsimp, hne, hhead, hlast⟩ := hP
  have hpos : 0 < P.length := List.length_pos_of_ne_nil hne
  let idxA : Finset ℕ := (Finset.range P.length).filter (fun i => ∃ hi : i < P.length, P[i]'hi ∈ A)
  have h0A : 0 ∈ idxA := by
    simp only [idxA, Finset.mem_filter, Finset.mem_range]
    exact ⟨hpos, hpos, by rwa [← List.head_eq_getElem_zero hne]⟩
  let iA := idxA.max' ⟨0, h0A⟩
  have hiA_mem : iA ∈ idxA := Finset.max'_mem idxA ⟨0, h0A⟩
  simp only [idxA, Finset.mem_filter, Finset.mem_range] at hiA_mem
  obtain ⟨hiA_lt, _, hiA_in⟩ := hiA_mem
  let P₁ := P.drop iA
  have hP₁ : IsSimplePath G P₁ := hsimp.drop hiA_lt
  have hP₁_head : P₁.head hP₁.1 ∈ A := by
    rw [List.head_eq_getElem_zero]
    simpa [P₁] using hiA_in
  have hP₁_last : P₁.getLast hP₁.1 ∈ B := by
    have hEq : P₁.getLast hP₁.1 = P.getLast hne := by
      simp only [P₁, List.getLast_eq_getElem, List.length_drop, List.getElem_drop]
      congr 1; omega
    rwa [hEq]
  have hP₁_noA : ∀ (j : ℕ) (hj : j < P₁.length), 0 < j → P₁[j]'hj ∉ A := by
    intro j hj hjpos hmem
    have hltP : iA + j < P.length := by rw [List.length_drop] at hj; omega
    have hin : iA + j ∈ idxA := by
      simp only [idxA, Finset.mem_filter, Finset.mem_range]
      exact ⟨hltP, hltP, by simpa [P₁] using hmem⟩
    have hle : iA + j ≤ iA := Finset.le_max' idxA (iA + j) hin
    omega
  -- Step 2: Take up to the FIRST index `iB` of `P₁` with `P₁[iB] ∈ B`.
  let idxB : Finset ℕ := (Finset.range P₁.length).filter (fun i => ∃ hi : i < P₁.length, P₁[i]'hi ∈ B)
  have hlastB : P₁.length - 1 ∈ idxB := by
    have hpos1 : 0 < P₁.length := List.length_pos_of_ne_nil hP₁.1
    simp only [idxB, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega, by rwa [← List.getLast_eq_getElem hP₁.1]⟩
  let iB := idxB.min' ⟨P₁.length - 1, hlastB⟩
  have hiB_mem : iB ∈ idxB := Finset.min'_mem idxB ⟨P₁.length - 1, hlastB⟩
  simp only [idxB, Finset.mem_filter, Finset.mem_range] at hiB_mem
  obtain ⟨hiB_lt, _, hiB_in⟩ := hiB_mem
  change iB < P₁.length at hiB_lt
  let Q := P₁.take (iB + 1)
  have hQ : IsSimplePath G Q := hP₁.take (by omega)
  have hQlen : Q.length = iB + 1 := by simp [Q, Nat.min_eq_left (by omega : iB + 1 ≤ P₁.length)]
  have hQ_head : Q.head hQ.1 ∈ A := by
    rw [List.head_eq_getElem_zero]
    have h1 : Q[0]'(by omega) = P₁[0]'(by omega) := by simp [Q]
    rw [h1, ← List.head_eq_getElem_zero hP₁.1]
    exact hP₁_head
  have hQ_last : Q.getLast hQ.1 ∈ B := by
    rw [List.getLast_eq_getElem]
    have h1 : Q[Q.length - 1]'(by omega) = P₁[iB]'hiB_lt := by
      simp only [hQlen, Nat.add_sub_cancel, Q, List.getElem_take]
    rw [h1]
    exact hiB_in
  refine ⟨Q, ⟨hQ, hQ.1, hQ_head, hQ_last⟩, ?_, ?_, ?_⟩
  · intro x hx
    exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
  · intro j hj hjpos
    have hj1 : j < P₁.length := by omega
    have h1 : Q[j]'hj = P₁[j]'hj1 := by simp [Q]
    rw [h1]
    exact hP₁_noA j hj1 hjpos
  · intro j hj hjlt hmem
    have hj1 : j < P₁.length := by omega
    have h1 : Q[j]'hj = P₁[j]'hj1 := by simp [Q]
    rw [h1] at hmem
    have hin : j ∈ idxB := by
      simp only [idxB, Finset.mem_filter, Finset.mem_range]
      exact ⟨hj1, hj1, hmem⟩
    have hle : iB ≤ j := Finset.min'_le idxB j hin
    omega

end ABPathsAndSeparators

section ContractionHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Edge contraction of `e = s(x, y)` in `G` on the vertex subtype `{v : V // v ≠ y}`, where
`⟨x, hxy.ne⟩` serves as the contracted vertex `v_e`. -/
def contractEdge (G : SimpleGraph V) {x y : V} (_hxy : G.Adj x y) :
    SimpleGraph {v : V // v ≠ y} where
  Adj a b :=
    a ≠ b ∧
      ((a.1 = x ∧ (G.Adj x b.1 ∨ G.Adj y b.1)) ∨
       (b.1 = x ∧ (G.Adj a.1 x ∨ G.Adj a.1 y)) ∨
       (a.1 ≠ x ∧ b.1 ≠ x ∧ G.Adj a.1 b.1))
  symm := ⟨fun a b h => by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with ⟨ha, hadj⟩ | ⟨hb, hadj⟩ | ⟨ha, hb, hadj⟩
    · exact Or.inr (Or.inl ⟨ha, hadj.elim (fun h' => Or.inl h'.symm) (fun h' => Or.inr h'.symm)⟩)
    · exact Or.inl ⟨hb, hadj.elim (fun h' => Or.inl h'.symm) (fun h' => Or.inr h'.symm)⟩
    · exact Or.inr (Or.inr ⟨hb, ha, hadj.symm⟩)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Quotient projection `V → {v : V // v ≠ y}` collapsing `y` onto `x`. -/
def contractProj {x y : V} (hne : x ≠ y) (v : V) : {v : V // v ≠ y} :=
  if h : v = y then ⟨x, hne⟩ else ⟨v, h⟩

omit [Fintype V] in
theorem contractProj_adj_or_eq {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y)
    {u v : V} (huv : G.Adj u v) :
    contractProj hxy.ne u = contractProj hxy.ne v ∨
      (contractEdge G hxy).Adj (contractProj hxy.ne u) (contractProj hxy.ne v) := by
  by_cases heq : contractProj hxy.ne u = contractProj hxy.ne v
  · exact Or.inl heq
  · refine Or.inr ⟨heq, ?_⟩
    by_cases huy : u = y
    · have huy' : G.Adj y v := huy ▸ huv
      have hvy : v ≠ y := huy'.ne.symm
      left
      simp [contractProj, huy, hvy, huy']
    · by_cases hvy : v = y
      · have hvy' : G.Adj u y := hvy ▸ huv
        right; left
        simp [contractProj, huy, hvy, hvy']
      · by_cases hux : u = x
        · subst hux
          left
          simp [contractProj, huy, hvy, huv]
        · by_cases hvx : v = x
          · subst hvx
            right; left
            simp [contractProj, huy, hvy, huv]
          · right; right
            simp [contractProj, huy, hvy, hux, hvx, huv]

omit [Fintype V] in
/-- Projecting any walk in `G` yields reachability in `contractEdge G hxy` whose support stays
within the image of `p.support` under `contractProj`. -/
theorem contractProj_walk_exists {G : SimpleGraph V} {x y : V} (hxy : G.Adj x y)
    {u v : V} (p : G.Walk u v) :
    ∃ q : (contractEdge G hxy).Walk (contractProj hxy.ne u) (contractProj hxy.ne v),
      ∀ z ∈ q.support, ∃ w ∈ p.support, contractProj hxy.ne w = z := by
  induction p with
  | nil =>
    exact ⟨Walk.nil, fun z hz => by simp at hz; exact ⟨_, by simp, hz.symm⟩⟩
  | @cons a b c hab rest ih =>
    obtain ⟨q, hq⟩ := ih
    rcases contractProj_adj_or_eq hxy hab with heq | hadj
    · refine ⟨q.copy heq.symm rfl, ?_⟩
      intro z hz
      rw [Walk.support_copy] at hz
      obtain ⟨w, hw, hwz⟩ := hq z hz
      exact ⟨w, List.mem_cons_of_mem a hw, hwz⟩
    · refine ⟨Walk.cons hadj q, ?_⟩
      intro z hz
      rw [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨a, List.mem_cons_self, rfl⟩
      · obtain ⟨w, hw, hwz⟩ := hq z hz
        exact ⟨w, List.mem_cons_of_mem a hw, hwz⟩

omit [Fintype V] [DecidableEq V] in
/-- Helper to glue a prefix path (ending in `u` with `G.Adj u a`), a 1-or-2-vertex middle in
`{x, y}`, and a suffix path (starting at `w` with `G.Adj b w`). -/
private theorem simplePath_append_of_adj {G : SimpleGraph V} {L₁ L₂ : List V}
    (h₁ : IsSimplePath G L₁) (h₂ : IsSimplePath G L₂)
    (hdisj : List.Disjoint L₁ L₂)
    (hadj : G.Adj (L₁.getLast h₁.1) (L₂.head h₂.1)) :
    IsSimplePath G (L₁ ++ L₂) := by
  refine ⟨by simp [h₁.1], List.nodup_append.mpr ⟨h₁.2.1, h₂.2.1, fun a ha b hb h => hdisj ha (h ▸ hb)⟩, ?_⟩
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
      exact hadj

omit [Fintype V] in
/-- Lift a simple `(A', B')`-path in `contractEdge G hxy` back to an `(A, B)`-path in `G`, using
only vertices from `P'.map Subtype.val ∪ {x, y}` (and only `P'.map Subtype.val` if `vx ∉ P'`). -/
theorem uncontract_abPath {G : SimpleGraph V} {A B : Finset V} {x y : V} (hxy : G.Adj x y)
    {P' : List {v : V // v ≠ y}}
    (hP' : IsABPath (contractEdge G hxy) (A.image (contractProj hxy.ne)) (B.image (contractProj hxy.ne)) P') :
    ∃ P : List V, IsABPath G A B P ∧
      (∀ v ∈ P, (∃ z ∈ P', z.1 = v) ∨ (⟨x, hxy.ne⟩ ∈ P' ∧ (v = x ∨ v = y))) := by
  let vx : {v : V // v ≠ y} := ⟨x, hxy.ne⟩
  obtain ⟨hsimp, hne', hhead', hlast'⟩ := hP'
  -- Helper: any slice of `P'` avoiding `vx` maps directly to a simple path in `G`.
  have hlift_avoid : ∀ (M : List {v : V // v ≠ y}),
      IsSimplePath (contractEdge G hxy) M → vx ∉ M →
      IsSimplePath G (M.map Subtype.val) := by
    intro M hM hno
    refine ⟨fun h => hM.1 (List.map_eq_nil_iff.mp h), hM.2.1.map Subtype.val_injective, ?_⟩
    intro i hi
    have hi' : i + 1 < M.length := by simpa using hi
    simp only [List.getElem_map]
    have hadj := hM.2.2 i hi'
    have h1 : M[i].1 ≠ x := fun h => hno ((show M[i] = vx from Subtype.ext h) ▸ List.getElem_mem (by omega))
    have h2 : M[i + 1].1 ≠ x := fun h => hno ((show M[i + 1] = vx from Subtype.ext h) ▸ List.getElem_mem hi')
    rcases hadj.2 with ⟨ha, _⟩ | ⟨hb, _⟩ | ⟨_, _, hg⟩
    · exact absurd ha h1
    · exact absurd hb h2
    · exact hg
  have hmem_image_iff : ∀ (S : Finset V) (z : {v : V // v ≠ y}),
      z ≠ vx → (z ∈ S.image (contractProj hxy.ne) ↔ z.1 ∈ S) := by
    intro S z hne
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨w, hwS, hwz⟩
      by_cases hwy : w = y
      · simp [contractProj, hwy] at hwz
        exact absurd hwz.symm hne
      · simp [contractProj, hwy] at hwz
        have : w = z.1 := congrArg Subtype.val hwz
        rwa [← this]
    · intro hzS
      refine ⟨z.1, hzS, ?_⟩
      simp [contractProj, z.2]
  have hvx_image_iff : ∀ (S : Finset V),
      vx ∈ S.image (contractProj hxy.ne) ↔ x ∈ S ∨ y ∈ S := by
    intro S
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨w, hwS, hwz⟩
      by_cases hwy : w = y
      · exact Or.inr (hwy ▸ hwS)
      · simp [contractProj, hwy] at hwz
        have : w = x := congrArg Subtype.val hwz
        exact Or.inl (this ▸ hwS)
    · rintro (hxS | hyS)
      · exact ⟨x, hxS, by simp [contractProj, hxy.ne, vx]⟩
      · exact ⟨y, hyS, by simp [contractProj, vx]⟩
  -- Case 0: `vx ∉ P'`.
  by_cases hvx : vx ∈ P'
  · -- Split `P'` at the unique occurrence of `vx`.
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hvx
    let pre := P'.take idx
    let post := P'.drop (idx + 1)
    have hsplit : P' = pre ++ [vx] ++ post := by
      have h1 : P' = P'.take idx ++ P'.drop idx := (List.take_append_drop idx P').symm
      have h2 : P'.drop idx = vx :: P'.drop (idx + 1) := by
        rw [← hidx_eq]
        exact List.drop_eq_getElem_cons hidx_lt
      rw [h1, h2]
      simp [pre, post]
    have hnodup_split := hsimp.2.1
    rw [hsplit, List.append_assoc, List.nodup_append] at hnodup_split
    obtain ⟨hpre_nodup, hrest_nodup, hpre_disj⟩ := hnodup_split
    rw [List.cons_append, List.nil_append, List.nodup_cons] at hrest_nodup
    obtain ⟨hvx_not_post, hpost_nodup⟩ := hrest_nodup
    have hvx_not_pre : vx ∉ pre := fun h => hpre_disj _ h vx List.mem_cons_self rfl
    have hpre_post_disj : List.Disjoint (pre.map Subtype.val) (post.map Subtype.val) := by
      intro v hv1 hv2
      rw [List.mem_map] at hv1 hv2
      obtain ⟨z₁, hz₁, rfl⟩ := hv1
      obtain ⟨z₂, hz₂, heq⟩ := hv2
      have : z₁ = z₂ := Subtype.ext heq.symm
      subst this
      exact hpre_disj z₁ hz₁ z₁ (List.mem_cons_of_mem vx hz₂) rfl
    have hxy_not_pre : x ∉ pre.map Subtype.val ∧ y ∉ pre.map Subtype.val := by
      constructor
      · intro hx; rw [List.mem_map] at hx; obtain ⟨z, hz, hzx⟩ := hx
        exact hvx_not_pre ((show z = vx from Subtype.ext hzx) ▸ hz)
      · intro hy; rw [List.mem_map] at hy; obtain ⟨z, _, hzy⟩ := hy
        exact z.2 hzy
    have hxy_not_post : x ∉ post.map Subtype.val ∧ y ∉ post.map Subtype.val := by
      constructor
      · intro hx; rw [List.mem_map] at hx; obtain ⟨z, hz, hzx⟩ := hx
        exact hvx_not_post ((show z = vx from Subtype.ext hzx) ▸ hz)
      · intro hy; rw [List.mem_map] at hy; obtain ⟨z, _, hzy⟩ := hy
        exact z.2 hzy
    -- Utility: lift middle segment `M ⊆ {x, y}` (`M = [x]`, `[y]`, `[x, y]`, or `[y, x]`).
    have hxy_path : ∀ a b : V, (a = x ∨ a = y) → (b = x ∨ b = y) →
        ∃ M : List V, IsSimplePath G M ∧
          (∃ h : M ≠ [], M.head h = a ∧ M.getLast h = b) ∧
          (∀ v ∈ M, v = x ∨ v = y) := by
      intro a b ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb]
      · exact ⟨[x], ⟨by simp, by simp, fun _ hi => by simp at hi⟩, ⟨by simp, rfl, rfl⟩, fun v hv => by simp at hv; exact Or.inl hv⟩
      · exact ⟨[x, y], ⟨by simp, by simp [hxy.ne], fun i hi => by
          have : i = 0 := by simp at hi; omega
          subst this; exact hxy⟩, ⟨by simp, rfl, rfl⟩, fun v hv => by simp at hv; exact hv⟩
      · exact ⟨[y, x], ⟨by simp, by simp [hxy.ne.symm], fun i hi => by
          have : i = 0 := by simp at hi; omega
          subst this; exact hxy.symm⟩, ⟨by simp, rfl, rfl⟩, fun v hv => by simp at hv; exact hv.symm⟩
      · exact ⟨[y], ⟨by simp, by simp, fun _ hi => by simp at hi⟩, ⟨by simp, rfl, rfl⟩, fun v hv => by simp at hv; exact Or.inr hv⟩
    -- Determine entry endpoint `a ∈ {x, y}` and exit endpoint `b ∈ {x, y}`!
    have hex_a : ∃ a : V, (a = x ∨ a = y) ∧
        (pre = [] → a ∈ A) ∧
        (∀ hpre : pre ≠ [], G.Adj (pre.getLast hpre).1 a) := by
      by_cases hpre0 : pre = []
      · have hP'0 : P'.head hne' = vx := by simp [hsplit, hpre0]
        rw [hP'0, hvx_image_iff] at hhead'
        rcases hhead' with hxA | hyA
        · exact ⟨x, Or.inl rfl, fun _ => hxA, fun h => absurd hpre0 h⟩
        · exact ⟨y, Or.inr rfl, fun _ => hyA, fun h => absurd hpre0 h⟩
      · have hidx_pos : 0 < idx := by
          by_contra h0; have : idx = 0 := by omega
          apply hpre0; simp [pre, this]
        have hadj := hsimp.2.2 (idx - 1) (by omega)
        have hsub : idx - 1 + 1 = idx := by omega
        have hlast_pre : pre.getLast hpre0 = P'[idx - 1]'(by omega) := by
          simp only [pre, List.getLast_eq_getElem, List.length_take, List.getElem_take]
          congr 1; simp [Nat.min_eq_left (by omega : idx ≤ P'.length)]
        simp only [hsub, hidx_eq] at hadj
        have hne_x : (P'[idx - 1]'(by omega)).1 ≠ x := by
          intro hx
          apply hvx_not_pre
          have hmem : P'[idx - 1]'(by omega) ∈ pre := hlast_pre ▸ List.getLast_mem hpre0
          exact (show P'[idx - 1]'(by omega) = vx from Subtype.ext hx) ▸ hmem
        rcases hadj.2 with ⟨ha, _⟩ | ⟨_, hadj_xy⟩ | ⟨_, hb, _⟩
        · exact absurd ha hne_x
        · rcases hadj_xy with hax | hay
          · exact ⟨x, Or.inl rfl, fun h => absurd h hpre0, fun _ => by rwa [hlast_pre]⟩
          · exact ⟨y, Or.inr rfl, fun h => absurd h hpre0, fun _ => by rwa [hlast_pre]⟩
        · exact absurd rfl hb
    have hex_b : ∃ b : V, (b = x ∨ b = y) ∧
        (post = [] → b ∈ B) ∧
        (∀ hpost : post ≠ [], G.Adj b (post.head hpost).1) := by
      by_cases hpost0 : post = []
      · have hP'last : P'.getLast hne' = vx := by simp [hsplit, hpost0]
        rw [hP'last, hvx_image_iff] at hlast'
        rcases hlast' with hxB | hyB
        · exact ⟨x, Or.inl rfl, fun _ => hxB, fun h => absurd hpost0 h⟩
        · exact ⟨y, Or.inr rfl, fun _ => hyB, fun h => absurd hpost0 h⟩
      · have hidx1_lt : idx + 1 < P'.length := by
          by_contra hge
          apply hpost0
          exact List.drop_eq_nil_iff.mpr (by omega)
        have hadj := hsimp.2.2 idx hidx1_lt
        have hhead_post : post.head hpost0 = P'[idx + 1]'hidx1_lt := by
          simp [post, List.head_eq_getElem_zero]
        simp only [hidx_eq] at hadj
        have hne_x : (P'[idx + 1]'hidx1_lt).1 ≠ x := by
          intro hx
          apply hvx_not_post
          have hmem : P'[idx + 1]'hidx1_lt ∈ post := hhead_post ▸ List.head_mem hpost0
          exact (show P'[idx + 1]'hidx1_lt = vx from Subtype.ext hx) ▸ hmem
        rcases hadj.2 with ⟨_, hadj_xy⟩ | ⟨hb, _⟩ | ⟨ha, _, _⟩
        · rcases hadj_xy with hbx | hby
          · exact ⟨x, Or.inl rfl, fun h => absurd h hpost0, fun _ => by rwa [hhead_post]⟩
          · exact ⟨y, Or.inr rfl, fun h => absurd h hpost0, fun _ => by rwa [hhead_post]⟩
        · exact absurd hb hne_x
        · exact absurd rfl ha
    obtain ⟨a, ha_xy, ha_nil, ha_adj⟩ := hex_a
    obtain ⟨b, hb_xy, hb_nil, hb_adj⟩ := hex_b
    obtain ⟨M, hM, ⟨hMne, hMhead, hMlast⟩, hMsub⟩ := hxy_path a b ha_xy hb_xy
    have hdisj_pre_M : List.Disjoint (pre.map Subtype.val) M := by
      intro v hv1 hv2
      rcases hMsub v hv2 with rfl | rfl
      · exact hxy_not_pre.1 hv1
      · exact hxy_not_pre.2 hv1
    have hdisj_M_post : List.Disjoint M (post.map Subtype.val) := by
      intro v hv1 hv2
      rcases hMsub v hv1 with rfl | rfl
      · exact hxy_not_post.1 hv2
      · exact hxy_not_post.2 hv2
    -- Glue `pre.map Subtype.val ++ M ++ post.map Subtype.val`!
    let P1 := pre.map Subtype.val ++ M
    have hP1 : IsSimplePath G P1 ∧ (∃ h : P1 ≠ [], P1.head h ∈ A ∧ P1.getLast h = b) := by
      by_cases hpre0 : pre = []
      · refine ⟨by simpa [P1, hpre0] using hM, ?_⟩
        refine ⟨by simpa [P1, hpre0] using hMne, ?_, ?_⟩
        · simpa [P1, hpre0, hMhead] using ha_nil hpre0
        · simpa [P1, hpre0] using hMlast
      · have hpre_path : IsSimplePath G (pre.map Subtype.val) :=
          hlift_avoid pre (hsimp.take (by
            by_contra h0; apply hpre0; simp [pre, (by omega : idx = 0)])) hvx_not_pre
        have hlast_map : (pre.map Subtype.val).getLast hpre_path.1 = (pre.getLast hpre0).1 :=
          List.getLast_map hpre_path.1
        have h1 := simplePath_append_of_adj hpre_path hM hdisj_pre_M
          (by rw [hlast_map, hMhead]; exact ha_adj hpre0)
        refine ⟨h1, h1.1, ?_, ?_⟩
        · have hhead_P1 : P1.head h1.1 = (pre.head hpre0).1 := by
            rw [List.head_append_of_ne_nil hpre_path.1, List.head_map]
          rw [hhead_P1]
          have hhead_eq : pre.head hpre0 = P'.head hne' := by
            have hpre_app : (pre ++ [vx]) ≠ [] := List.append_ne_nil_of_left_ne_nil hpre0 _
            have h1' : P'.head hne' = (pre ++ [vx]).head hpre_app := by
              simp only [hsplit, List.head_append_of_ne_nil hpre_app]
            rw [h1', List.head_append_of_ne_nil hpre0]
          rw [hhead_eq]
          have hne_vx : P'.head hne' ≠ vx := fun h => hvx_not_pre (h ▸ hhead_eq.symm ▸ List.head_mem hpre0)
          exact (hmem_image_iff A _ hne_vx).mp hhead'
        · rw [List.getLast_append_of_ne_nil _ hMne]; exact hMlast
    obtain ⟨hP1_simp, hP1_ne, hP1_head, hP1_last⟩ := hP1
    let P := P1 ++ post.map Subtype.val
    have hP : IsABPath G A B P := by
      by_cases hpost0 : post = []
      · refine ⟨by simpa [P, hpost0] using hP1_simp, by simpa [P, hpost0] using hP1_ne, ?_, ?_⟩
        · simpa [P, hpost0] using hP1_head
        · simpa [P, hpost0, hP1_last] using hb_nil hpost0
      · have hidx1_lt : idx + 1 < P'.length := by
          by_contra hge; apply hpost0; exact List.drop_eq_nil_iff.mpr (by omega)
        have hpost_path : IsSimplePath G (post.map Subtype.val) :=
          hlift_avoid post (hsimp.drop hidx1_lt) hvx_not_post
        have hhead_map : (post.map Subtype.val).head hpost_path.1 = (post.head hpost0).1 :=
          List.head_map hpost_path.1
        have hdisj_P1_post : List.Disjoint P1 (post.map Subtype.val) := by
          intro v hv1 hv2
          rw [List.mem_append] at hv1
          rcases hv1 with hvpre | hvM
          · exact hpre_post_disj hvpre hv2
          · exact hdisj_M_post hvM hv2
        have hfull := simplePath_append_of_adj hP1_simp hpost_path hdisj_P1_post
          (by rw [hP1_last, hhead_map]; exact hb_adj hpost0)
        refine ⟨hfull, hfull.1, ?_, ?_⟩
        · rw [List.head_append_of_ne_nil hP1_ne]; exact hP1_head
        · have hlast_P : P.getLast hfull.1 = (post.getLast hpost0).1 := by
            rw [List.getLast_append_of_ne_nil _ hpost_path.1, List.getLast_map]
          rw [hlast_P]
          have hlast_eq : post.getLast hpost0 = P'.getLast hne' := by
            simp only [hsplit, List.getLast_append_of_ne_nil _ hpost0]
          rw [hlast_eq]
          have hne_vx : P'.getLast hne' ≠ vx := fun h => hvx_not_post (h ▸ hlast_eq.symm ▸ List.getLast_mem hpost0)
          exact (hmem_image_iff B _ hne_vx).mp hlast'
    refine ⟨P, hP, ?_⟩
    intro v hv
    simp only [P, P1, List.mem_append, List.mem_map] at hv
    rcases hv with (⟨z, hz, rfl⟩ | hvM) | ⟨z, hz, rfl⟩
    · exact Or.inl ⟨z, hsplit ▸ List.mem_append_left _ (List.mem_append_left _ hz), rfl⟩
    · exact Or.inr ⟨hvx, hMsub v hvM⟩
    · exact Or.inl ⟨z, hsplit ▸ List.mem_append_right _ hz, rfl⟩
  · -- Case `vx ∉ P'`: lift directly!
    have hpath := hlift_avoid P' hsimp hvx
    have hhead_ne : P'.head hne' ≠ vx := fun h => hvx (h ▸ List.head_mem hne')
    have hlast_ne : P'.getLast hne' ≠ vx := fun h => hvx (h ▸ List.getLast_mem hne')
    refine ⟨P'.map Subtype.val, ⟨hpath, hpath.1, ?_, ?_⟩, ?_⟩
    · rw [List.head_map]
      exact (hmem_image_iff A _ hhead_ne).mp hhead'
    · rw [List.getLast_map]
      exact (hmem_image_iff B _ hlast_ne).mp hlast'
    · intro v hv
      rw [List.mem_map] at hv
      exact Or.inl hv

end ContractionHelpers

section MengerTheorem

universe u

/-- **Menger's Vertex-Transversal Theorem (Finite Simple Graphs):**
If every `(A, B)`-vertex-separator in a finite simple graph `G` has cardinality at least `k`,
then `G` contains `k` pairwise vertex-disjoint simple `(A, B)`-paths. -/
theorem menger_vertex_transversal :
    ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (A B : Finset V) (k : ℕ),
      (∀ S : Finset V, IsABSeparator G A B S → k ≤ S.card) →
      ∃ Ps : Fin k → List V,
        (∀ i, IsABPath G A B (Ps i)) ∧
        (∀ i j, i ≠ j → List.Disjoint (Ps i) (Ps j)) := by
  -- Strong induction on the single natural-number measure `|V|^3 + |E(G)|`.
  suffices hmain : ∀ N : ℕ,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (A B : Finset V) (k : ℕ),
        Fintype.card V ^ 3 + G.edgeFinset.card = N →
        (∀ S : Finset V, IsABSeparator G A B S → k ≤ S.card) →
        ∃ Ps : Fin k → List V,
          (∀ i, IsABPath G A B (Ps i)) ∧
          (∀ i j, i ≠ j → List.Disjoint (Ps i) (Ps j)) by
    intro V _ _ G A B k hsep
    classical
    exact hmain (Fintype.card V ^ 3 + G.edgeFinset.card) G A B k rfl hsep
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro V _ _ G _ A B k hN hsep
    by_cases hempty : G.edgeFinset = ∅
    · -- Base case: `G` has no edges, so `A ∩ B` is an `(A, B)`-separator!
      have hAB_sep : IsABSeparator G A B (A ∩ B) := by
        intro P hP
        obtain ⟨hsimp, hne, hhead, hlast⟩ := hP
        have hlen1 : P.length = 1 := by
          by_contra hne1
          have hge2 : 2 ≤ P.length := by have := List.length_pos_of_ne_nil hne; omega
          have hadj := hsimp.2.2 0 (by omega)
          have hmem : s(P[0]'(by omega), P[1]'(by omega)) ∈ G.edgeFinset :=
            mem_edgeFinset.mpr hadj
          rw [hempty] at hmem
          exact Finset.notMem_empty _ hmem
        obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp hlen1
        simp only [List.head_cons, List.getLast_singleton] at hhead hlast
        exact ⟨v, List.mem_singleton_self v, Finset.mem_inter.mpr ⟨hhead, hlast⟩⟩
      have hcard : k ≤ (A ∩ B).card := hsep (A ∩ B) hAB_sep
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
      let e : Fin k ≃ T := Fintype.equivOfCardEq (by simp [hTcard])
      refine ⟨fun i => [(e i).1], ?_, ?_⟩
      · intro i
        have hmem := hTsub (e i).2
        rw [Finset.mem_inter] at hmem
        exact ⟨⟨by simp, by simp, fun _ hi => by simp at hi⟩, by simp, hmem.1, hmem.2⟩
      · intro i j hij v hv1 hv2
        simp only [List.mem_singleton] at hv1 hv2
        apply hij
        exact e.injective (Subtype.ext (hv1.symm.trans hv2))
    · -- Inductive step: pick an edge `e = s(x, y) ∈ G.edgeFinset`.
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : G.Adj x y := mem_edgeFinset.mp he
        let Gc := contractEdge G hxy
        let _ : DecidableRel Gc.Adj := Classical.decRel Gc.Adj
        let Ac := A.image (contractProj hxy.ne)
        let Bc := B.image (contractProj hxy.ne)
        let vx : {v : V // v ≠ y} := ⟨x, hxy.ne⟩
        -- Measure strictly drops for `Gc`: `|V'| = |V| - 1`, `|E'| ≤ |V'|^2`, so `|V'|^3 + |E'| < |V|^3`.
        have hcardV_ge2 : 2 ≤ Fintype.card V := by
          have h2 : ({x, y} : Finset V).card = 2 := Finset.card_pair hxy.ne
          have := Finset.card_le_univ ({x, y} : Finset V)
          omega
        have hcardV' : Fintype.card {v : V // v ≠ y} = Fintype.card V - 1 := by
          simp
        have hmeasure_c : Fintype.card {v : V // v ≠ y} ^ 3 + Gc.edgeFinset.card < N := by
          have he_le : Gc.edgeFinset.card ≤ Fintype.card {v : V // v ≠ y} ^ 2 := by
            have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges (G := Gc)
            have hdeg : ∀ u : {v : V // v ≠ y}, Gc.degree u ≤ Fintype.card {v : V // v ≠ y} := by
              intro u; exact Finset.card_le_univ _
            have hsum : ∑ u : {v : V // v ≠ y}, Gc.degree u ≤
                Fintype.card {v : V // v ≠ y} * Fintype.card {v : V // v ≠ y} := by
              calc ∑ u, Gc.degree u ≤ ∑ _u : {v : V // v ≠ y}, Fintype.card {v : V // v ≠ y} :=
                    Finset.sum_le_sum (fun u _ => hdeg u)
                _ = _ := by simp
            have : 2 * Gc.edgeFinset.card ≤ Fintype.card {v : V // v ≠ y} ^ 2 := by
              rw [sq]; omega
            omega
          rw [← hN, hcardV']
          set n := Fintype.card V
          have hcube : (n - 1) ^ 3 + (n - 1) ^ 2 < n ^ 3 := by
            have h1 : n = (n - 1) + 1 := by omega
            set m := n - 1
            have hm : 1 ≤ m := by omega
            rw [h1]
            nlinarith
          have : Gc.edgeFinset.card ≤ (n - 1) ^ 2 := by rwa [← hcardV']
          omega
        -- Check whether every `(Ac, Bc)`-separator in `Gc` has size `≥ k`.
        by_cases hc_sep : ∀ Y : Finset {v : V // v ≠ y}, IsABSeparator Gc Ac Bc Y → k ≤ Y.card
        · -- Apply IH to `Gc`, then uncontract the `k` disjoint paths!
          obtain ⟨Ps', hPs'_path, hPs'_disj⟩ := ih _ hmeasure_c Gc Ac Bc k rfl hc_sep
          have hex_lift : ∀ i : Fin k, ∃ P : List V, IsABPath G A B P ∧
              (∀ v ∈ P, (∃ z ∈ Ps' i, z.1 = v) ∨ (vx ∈ Ps' i ∧ (v = x ∨ v = y))) :=
            fun i => uncontract_abPath hxy (hPs'_path i)
          let Ps : Fin k → List V := fun i => Classical.choose (hex_lift i)
          have hPs_spec : ∀ i, IsABPath G A B (Ps i) ∧
              (∀ v ∈ Ps i, (∃ z ∈ Ps' i, z.1 = v) ∨ (vx ∈ Ps' i ∧ (v = x ∨ v = y))) :=
            fun i => Classical.choose_spec (hex_lift i)
          refine ⟨Ps, fun i => (hPs_spec i).1, ?_⟩
          intro i j hij v hvi hvj
          have h1 := (hPs_spec i).2 v hvi
          have h2 := (hPs_spec j).2 v hvj
          rcases h1 with ⟨z₁, hz₁, rfl⟩ | ⟨hvxi, hxy_v⟩
          · rcases h2 with ⟨z₂, hz₂, heq⟩ | ⟨hvxj, hxy_v⟩
            · have : z₁ = z₂ := Subtype.ext heq.symm
              subst this
              exact hPs'_disj i j hij hz₁ hz₂
            · rcases hxy_v with hzx | hzy
              · exact hPs'_disj i j hij ((show z₁ = vx from Subtype.ext hzx) ▸ hz₁) hvxj
              · exact z₁.2 hzy
          · rcases h2 with ⟨z₂, hz₂, heq⟩ | ⟨hvxj, _⟩
            · rcases hxy_v with hzx | hzy
              · exact hPs'_disj i j hij hvxi ((show z₂ = vx from Subtype.ext (heq.trans hzx)) ▸ hz₂)
              · exact z₂.2 (heq.trans hzy)
            · exact hPs'_disj i j hij hvxi hvxj
        · -- Otherwise `Gc` has an `(Ac, Bc)`-separator `Y` with `Y.card < k`.
          push Not at hc_sep
          obtain ⟨Y, hY_sep, hY_lt⟩ := hc_sep
          -- First, `vx` MUST lie in `Y`; otherwise `Y.image Subtype.val` would be an `(A, B)`-separator
          -- in `G` of size `Y.card < k`!
          have hvx_in_Y : vx ∈ Y := by
            by_contra hnot
            have hsepG : IsABSeparator G A B (Y.image Subtype.val) := by
              intro P hP
              obtain ⟨hsimp, hne, hhead, hlast⟩ := hP
              obtain ⟨p, _, hp_supp⟩ := hsimp.exists_walk_isPath
              obtain ⟨q, hq⟩ := contractProj_walk_exists hxy p
              have huA : contractProj hxy.ne (P.head hne) ∈ Ac :=
                Finset.mem_image_of_mem _ hhead
              have hvB : contractProj hxy.ne (P.getLast hne) ∈ Bc :=
                Finset.mem_image_of_mem _ hlast
              obtain ⟨z, hzq, hzY⟩ := hY_sep.hits_walk huA hvB q
              obtain ⟨w, hwp, hwz⟩ := hq z hzq
              rw [hp_supp] at hwp
              have hne_vx : z ≠ vx := fun h => hnot (h ▸ hzY)
              have hwy : w ≠ y := by
                intro h; subst h
                simp only [contractProj, ↓reduceDIte] at hwz
                exact hne_vx hwz.symm
              have hw_eq : w = z.1 := by
                simp only [contractProj, hwy, ↓reduceDIte] at hwz
                exact congrArg Subtype.val hwz
              exact ⟨w, hwp, Finset.mem_image.mpr ⟨z, hzY, hw_eq.symm⟩⟩
            have hle := hsep (Y.image Subtype.val) hsepG
            have hcard_eq : (Y.image Subtype.val).card = Y.card :=
              Finset.card_image_of_injective Y Subtype.val_injective
            omega
          -- Let `X := insert x (insert y ((Y.erase vx).image Subtype.val))`.
          let X : Finset V := insert x (insert y ((Y.erase vx).image Subtype.val))
          have hX_sep : IsABSeparator G A B X := by
            intro P hP
            obtain ⟨hsimp, hne, hhead, hlast⟩ := hP
            obtain ⟨p, _, hp_supp⟩ := hsimp.exists_walk_isPath
            obtain ⟨q, hq⟩ := contractProj_walk_exists hxy p
            have huA : contractProj hxy.ne (P.head hne) ∈ Ac :=
              Finset.mem_image_of_mem _ hhead
            have hvB : contractProj hxy.ne (P.getLast hne) ∈ Bc :=
              Finset.mem_image_of_mem _ hlast
            obtain ⟨z, hzq, hzY⟩ := hY_sep.hits_walk huA hvB q
            obtain ⟨w, hwp, hwz⟩ := hq z hzq
            rw [hp_supp] at hwp
            by_cases hzv : z = vx
            · by_cases hwy : w = y
              · exact ⟨w, hwp, by simp [X, hwy]⟩
              · simp only [contractProj, hwy, ↓reduceDIte, hzv] at hwz
                have hwx : w = x := congrArg Subtype.val hwz
                exact ⟨w, hwp, by simp [X, hwx]⟩
            · have hwy : w ≠ y := by
                intro h; subst h
                simp only [contractProj, ↓reduceDIte] at hwz
                exact hzv hwz.symm
              have hw_eq : w = z.1 := by
                simp only [contractProj, hwy, ↓reduceDIte] at hwz
                exact congrArg Subtype.val hwz
              refine ⟨w, hwp, ?_⟩
              simp only [X, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
              exact Or.inr (Or.inr ⟨z, ⟨hzv, hzY⟩, hw_eq.symm⟩)
          have hX_card_le : X.card ≤ Y.card + 1 := by
            have h1 : X.card ≤ ((Y.erase vx).image Subtype.val).card + 2 := by
              calc X.card ≤ (insert y ((Y.erase vx).image Subtype.val)).card + 1 := Finset.card_insert_le _ _
                _ ≤ ((Y.erase vx).image Subtype.val).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
                _ = _ := by omega
            have h2 : ((Y.erase vx).image Subtype.val).card = Y.card - 1 := by
              rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_erase_of_mem hvx_in_Y]
            have hYpos : 1 ≤ Y.card := Finset.card_pos.mpr ⟨vx, hvx_in_Y⟩
            omega
          have hX_card_ge : k ≤ X.card := hsep X hX_sep
          have hX_card : X.card = k := by omega
          have hx_in_X : x ∈ X := by simp [X]
          have hy_in_X : y ∈ X := by simp [X]
          -- Now consider `G' := G.deleteEdges {s(x, y)}` (strictly fewer edges!).
          let G' := G.deleteEdges {s(x, y)}
          have hG'_le : G' ≤ G := deleteEdges_le _
          have hmeasure_del : Fintype.card V ^ 3 + G'.edgeFinset.card < N := by
            classical
            rw [← hN]
            have hsub : G'.edgeFinset ⊂ G.edgeFinset := by
              rw [Finset.ssubset_iff_of_subset]
              · refine ⟨s(x, y), he, ?_⟩
                simp [G', mem_edgeFinset]
              · intro e' he'
                rw [mem_edgeFinset] at he' ⊢
                exact edgeSet_mono hG'_le he'
            have hlt := Finset.card_lt_card hsub
            omega
          -- Every `(A, X)`-separator `T` in `G'` is an `(A, B)`-separator in `G`!
          have hAX_sep : ∀ T : Finset V, IsABSeparator G' A X T → k ≤ T.card := by
            intro T hT
            apply hsep T
            intro P hP
            obtain ⟨vX, hvXP, hvXX⟩ := hX_sep P hP
            obtain ⟨hsimp, hne, hhead, _⟩ := hP
            -- Take prefix of `P` up to its FIRST vertex in `X`.
            let idxX := (Finset.range P.length).filter (fun i => ∃ hi : i < P.length, P[i]'hi ∈ X)
            have hexX : idxX.Nonempty := by
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvXP
              exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hj, hvXX⟩⟩
            let m := idxX.min' hexX
            have hm_mem := Finset.min'_mem idxX hexX
            simp only [idxX, Finset.mem_filter, Finset.mem_range] at hm_mem
            obtain ⟨hm_lt, _, hm_X⟩ := hm_mem
            change m < P.length at hm_lt
            let Ppre := P.take (m + 1)
            have hPpre_len : Ppre.length = m + 1 := by
              simp [Ppre, Nat.min_eq_left (by omega : m + 1 ≤ P.length)]
            have hPpre_G : IsSimplePath G Ppre := hsimp.take (by omega)
            have hPpre_G' : IsSimplePath G' Ppre := by
              refine ⟨hPpre_G.1, hPpre_G.2.1, ?_⟩
              intro i hi
              have hi_lt : i < m := by omega
              have hadjG : G.Adj Ppre[i] Ppre[i + 1] := hPpre_G.2.2 i hi
              rw [SimpleGraph.deleteEdges_adj]
              refine ⟨hadjG, ?_⟩
              -- Edge `s(Ppre[i], Ppre[i+1]) ≠ s(x, y)` because `Ppre[i] ∉ X` while `x, y ∈ X`!
              intro heq
              have hi_notX : P[i]'(by omega) ∉ X := by
                intro hmem
                have hin : i ∈ idxX := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hmem⟩
                have := Finset.min'_le idxX i hin
                omega
              have hget : Ppre[i]'(by omega) = P[i]'(by omega) := by simp [Ppre]
              rw [hget, Set.mem_singleton_iff] at heq
              have hmem_s : P[i]'(by omega) ∈ s(x, y) := heq ▸ Sym2.mem_mk_left _ _
              simp only [Sym2.mem_iff] at hmem_s
              rcases hmem_s with h | h
              · rw [h] at hi_notX; exact hi_notX hx_in_X
              · rw [h] at hi_notX; exact hi_notX hy_in_X
            have hPpre_AB : IsABPath G' A X Ppre := by
              refine ⟨hPpre_G', hPpre_G'.1, ?_, ?_⟩
              · rw [List.head_eq_getElem_zero]
                have h1 : Ppre[0]'(by omega) = P[0]'(by omega) := by simp [Ppre]
                rw [h1, ← List.head_eq_getElem_zero hne]
                exact hhead
              · rw [List.getLast_eq_getElem]
                have h1 : Ppre[Ppre.length - 1]'(by omega) = P[m]'hm_lt := by
                  simp only [hPpre_len, Nat.add_sub_cancel, Ppre, List.getElem_take]
                rw [h1]; exact hm_X
            obtain ⟨t, ht_pre, ht_T⟩ := hT Ppre hPpre_AB
            exact ⟨t, List.mem_of_mem_take ht_pre, ht_T⟩
          -- Symmetrically, every `(X, B)`-separator `T` in `G'` is an `(A, B)`-separator in `G`!
          have hXB_sep : ∀ T : Finset V, IsABSeparator G' X B T → k ≤ T.card := by
            intro T hT
            apply hsep T
            intro P hP
            have hrev := hP.reverse
            -- Apply the same first-hit-in-X argument to `P.reverse`!
            obtain ⟨hsimp, hne, hhead, _⟩ := hrev
            obtain ⟨vX, hvXP, hvXX⟩ := hX_sep P hP
            have hvXr : vX ∈ P.reverse := List.mem_reverse.mpr hvXP
            let idxX := (Finset.range P.reverse.length).filter
              (fun i => ∃ hi : i < P.reverse.length, P.reverse[i]'hi ∈ X)
            have hexX : idxX.Nonempty := by
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hvXr
              exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hj, hvXX⟩⟩
            let m := idxX.min' hexX
            have hm_mem := Finset.min'_mem idxX hexX
            simp only [idxX, Finset.mem_filter, Finset.mem_range] at hm_mem
            obtain ⟨hm_lt, _, hm_X⟩ := hm_mem
            change m < P.reverse.length at hm_lt
            let Qpre := P.reverse.take (m + 1)
            have hQpre_len : Qpre.length = m + 1 := by
              simp only [Qpre, List.length_take]; omega
            have hQpre_G : IsSimplePath G Qpre := hsimp.take (by omega)
            have hQpre_G' : IsSimplePath G' Qpre := by
              refine ⟨hQpre_G.1, hQpre_G.2.1, ?_⟩
              intro i hi
              have hi_lt : i < m := by omega
              have hadjG : G.Adj Qpre[i] Qpre[i + 1] := hQpre_G.2.2 i hi
              rw [SimpleGraph.deleteEdges_adj]
              refine ⟨hadjG, ?_⟩
              intro heq
              have hi_notX : P.reverse[i]'(by omega) ∉ X := by
                intro hmem
                have hin : i ∈ idxX := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, hmem⟩
                have := Finset.min'_le idxX i hin
                omega
              have hget : Qpre[i]'(by omega) = P.reverse[i]'(by omega) := by simp [Qpre]
              rw [hget, Set.mem_singleton_iff] at heq
              have hmem_s : P.reverse[i]'(by omega) ∈ s(x, y) := heq ▸ Sym2.mem_mk_left _ _
              simp only [Sym2.mem_iff] at hmem_s
              rcases hmem_s with h | h
              · rw [h] at hi_notX; exact hi_notX hx_in_X
              · rw [h] at hi_notX; exact hi_notX hy_in_X
            have hQpre_BX : IsABPath G' B X Qpre := by
              refine ⟨hQpre_G', hQpre_G'.1, ?_, ?_⟩
              · rw [List.head_eq_getElem_zero]
                have h1 : Qpre[0]'(by omega) = P.reverse[0]'(by omega) := by simp [Qpre]
                rw [h1, ← List.head_eq_getElem_zero hne]
                exact hhead
              · rw [List.getLast_eq_getElem]
                have h1 : Qpre[Qpre.length - 1]'(by omega) = P.reverse[m]'hm_lt := by
                  simp only [hQpre_len, Nat.add_sub_cancel, Qpre, List.getElem_take]
                rw [h1]; exact hm_X
            obtain ⟨t, ht_rev, ht_T⟩ := hT Qpre.reverse hQpre_BX.reverse
            exact ⟨t, List.mem_reverse.mp (List.mem_of_mem_take (List.mem_reverse.mp ht_rev)), ht_T⟩
          -- Invoke IH twice on `G'`!
          classical
          obtain ⟨Ps, hPs_path, hPs_disj⟩ := ih _ hmeasure_del G' A X k rfl hAX_sep
          obtain ⟨Qs, hQs_path, hQs_disj⟩ := ih _ hmeasure_del G' X B k rfl hXB_sep
          -- Match endpoints of `Ps` with startpoints of `Qs` bijectively across `X` (`|X| = k`)!
          let endP : Fin k → X := fun i => ⟨(Ps i).getLast (hPs_path i).1.1, (hPs_path i).2.choose_spec.2⟩
          let startQ : Fin k → X := fun j => ⟨(Qs j).head (hQs_path j).1.1, (hQs_path j).2.choose_spec.1⟩
          have hendP_inj : Function.Injective endP := by
            intro i₁ i₂ heq
            by_contra hne
            have hval : (Ps i₁).getLast (hPs_path i₁).1.1 = (Ps i₂).getLast (hPs_path i₂).1.1 :=
              congrArg Subtype.val heq
            exact hPs_disj i₁ i₂ hne (List.getLast_mem _) (hval.symm ▸ List.getLast_mem _)
          have hstartQ_inj : Function.Injective startQ := by
            intro j₁ j₂ heq
            by_contra hne
            have hval : (Qs j₁).head (hQs_path j₁).1.1 = (Qs j₂).head (hQs_path j₂).1.1 :=
              congrArg Subtype.val heq
            exact hQs_disj j₁ j₂ hne (List.head_mem _) (hval.symm ▸ List.head_mem _)
          have hcard_eq : Fintype.card (Fin k) = Fintype.card X := by simp [hX_card]
          let eP : Fin k ≃ X := Equiv.ofBijective endP ((Fintype.bijective_iff_injective_and_card endP).mpr ⟨hendP_inj, hcard_eq⟩)
          let eQ : Fin k ≃ X := Equiv.ofBijective startQ ((Fintype.bijective_iff_injective_and_card startQ).mpr ⟨hstartQ_inj, hcard_eq⟩)
          let σ : Fin k ≃ Fin k := eP.trans eQ.symm
          have hmatch : ∀ i : Fin k, (Qs (σ i)).head (hQs_path (σ i)).1.1 = (Ps i).getLast (hPs_path i).1.1 := by
            intro i
            have : eQ (σ i) = eP i := Equiv.apply_symm_apply eQ (eP i)
            exact congrArg Subtype.val this
          -- No `Ps i` contains any element of `X` other than its endpoint `endP i`.
          have hPs_onlyX : ∀ i v, v ∈ Ps i → v ∈ X → v = (Ps i).getLast (hPs_path i).1.1 := by
            intro i v hvP hvX
            obtain ⟨i', hi'⟩ := eP.surjective ⟨v, hvX⟩
            have hv_eq : v = (Ps i').getLast (hPs_path i').1.1 := (congrArg Subtype.val hi').symm
            have hi_eq : i = i' := by
              by_contra hne
              exact hPs_disj i i' hne hvP (hv_eq ▸ List.getLast_mem _)
            subst hi_eq; exact hv_eq
          -- Symmetrically, no `Qs j` contains any element of `X` other than its startpoint `startQ j`.
          have hQs_onlyX : ∀ j v, v ∈ Qs j → v ∈ X → v = (Qs j).head (hQs_path j).1.1 := by
            intro j v hvQ hvX
            obtain ⟨j', hj'⟩ := eQ.surjective ⟨v, hvX⟩
            have hv_eq : v = (Qs j').head (hQs_path j').1.1 := (congrArg Subtype.val hj').symm
            have hj_eq : j = j' := by
              by_contra hne
              exact hQs_disj j j' hne hvQ (hv_eq ▸ List.head_mem _)
            subst hj_eq; exact hv_eq
          -- No `Ps i` and `Qs j` can share a vertex `w ∉ X`!
          have hPQ_disj_outX : ∀ i j w, w ∈ Ps i → w ∈ Qs j → w ∈ X := by
            intro i j w hwP hwQ
            by_contra hwX
            obtain ⟨aP, haP_lt, haP_eq⟩ := List.getElem_of_mem hwP
            obtain ⟨bQ, hbQ_lt, hbQ_eq⟩ := List.getElem_of_mem hwQ
            -- Prefix of `Ps i` up to `w` (index `aP`) avoids `X`.
            let L₁ := (Ps i).take (aP + 1)
            have hL₁ : IsSimplePath G' L₁ := (hPs_path i).1.take (by omega)
            have hL₁_noX : ∀ z ∈ L₁, z ∉ X := by
              intro z hz hzX
              have hzP : z ∈ Ps i := List.mem_of_mem_take hz
              have hzeq := hPs_onlyX i z hzP hzX
              obtain ⟨t, ht, htz⟩ := List.getElem_of_mem hz
              have ht_lt : t ≤ aP := by rw [List.length_take] at ht; omega
              have haP_ne_last : aP < (Ps i).length - 1 := by
                have hne : aP ≠ (Ps i).length - 1 := by
                  intro h
                  apply hwX
                  have : w = (Ps i).getLast (hPs_path i).1.1 := by
                    rw [← haP_eq, List.getLast_eq_getElem]; congr 1
                  rw [this]
                  exact (hPs_path i).2.choose_spec.2
                omega
              have hget : L₁[t]'ht = (Ps i)[t]'(by omega) := by simp [L₁]
              rw [hget] at htz
              rw [List.getLast_eq_getElem] at hzeq
              have hidx := (List.Nodup.getElem_inj_iff (hPs_path i).1.2.1).mp (htz.trans hzeq)
              omega
            -- Suffix of `Qs j` from `w` (index `bQ`) avoids `X`.
            let L₂ := (Qs j).drop bQ
            have hL₂ : IsSimplePath G' L₂ := (hQs_path j).1.drop hbQ_lt
            have hL₂_noX : ∀ z ∈ L₂, z ∉ X := by
              intro z hz hzX
              have hzQ : z ∈ Qs j := List.mem_of_mem_drop hz
              have hzeq := hQs_onlyX j z hzQ hzX
              obtain ⟨t, ht, htz⟩ := List.getElem_of_mem hz
              have hbQ_pos : 0 < bQ := by
                by_contra h0; have hb0 : bQ = 0 := by omega
                apply hwX
                have : w = (Qs j).head (hQs_path j).1.1 := by
                  rw [← hbQ_eq, List.head_eq_getElem_zero]; congr 1
                rw [this]
                exact (hQs_path j).2.choose_spec.1
              have hget : L₂[t]'ht = (Qs j)[bQ + t]'(by rw [List.length_drop] at ht; omega) := by
                simp [L₂]
              rw [hget] at htz
              rw [List.head_eq_getElem_zero] at hzeq
              have hidx := (List.Nodup.getElem_inj_iff (hQs_path j).1.2.1).mp (htz.trans hzeq)
              omega
            -- Concatenate walks of `L₁` (`A → w`) and `L₂` (`w → B`) in `G' ≤ G`, avoiding `X`!
            obtain ⟨p₁, _, hp₁_supp⟩ := hL₁.exists_walk_isPath
            obtain ⟨p₂, _, hp₂_supp⟩ := hL₂.exists_walk_isPath
            have hL₁_head : L₁.head hL₁.1 ∈ A := by
              rw [List.head_eq_getElem_zero]
              have : L₁[0]'(by simp [L₁]; omega) = (Ps i)[0]'(by omega) := by simp [L₁]
              rw [this, ← List.head_eq_getElem_zero (hPs_path i).1.1]
              exact (hPs_path i).2.choose_spec.1
            have hL₁_last : L₁.getLast hL₁.1 = w := by
              rw [List.getLast_eq_getElem]
              have hlen : L₁.length = aP + 1 := by simp [L₁, Nat.min_eq_left (by omega : aP + 1 ≤ (Ps i).length)]
              have : L₁[L₁.length - 1]'(by omega) = (Ps i)[aP]'haP_lt := by
                simp only [hlen, Nat.add_sub_cancel, L₁, List.getElem_take]
              rw [this, haP_eq]
            have hL₂_head : L₂.head hL₂.1 = w := by
              rw [List.head_eq_getElem_zero]
              simpa [L₂] using hbQ_eq
            have hL₂_last : L₂.getLast hL₂.1 ∈ B := by
              have hEq : L₂.getLast hL₂.1 = (Qs j).getLast (hQs_path j).1.1 := by
                simp only [L₂, List.getLast_eq_getElem, List.length_drop, List.getElem_drop]
                congr 1; omega
              rw [hEq]
              exact (hQs_path j).2.choose_spec.2
            let wwalk : G.Walk (L₁.head hL₁.1) (L₂.getLast hL₂.1) :=
              ((p₁.copy rfl hL₁_last).append (p₂.copy hL₂_head rfl)).map (Hom.ofLE hG'_le)
            obtain ⟨z, hzw, hzX⟩ := hX_sep.hits_walk hL₁_head hL₂_last wwalk
            simp only [wwalk, Walk.support_map, Hom.coe_ofLE, List.map_id] at hzw
            rw [Walk.support_append, List.mem_append] at hzw
            rcases hzw with hz1 | hz2
            · rw [Walk.support_copy, hp₁_supp] at hz1
              exact hL₁_noX z hz1 hzX
            · have hz2' : z ∈ (p₂.copy hL₂_head rfl).support := List.mem_of_mem_tail hz2
              rw [Walk.support_copy, hp₂_supp] at hz2'
              exact hL₂_noX z hz2' hzX
          -- Now glue `Rs i := (Ps i).dropLast ++ Qs (σ i)`!
          let Rs : Fin k → List V := fun i => (Ps i).dropLast ++ Qs (σ i)
          have hRs_mem : ∀ i v, v ∈ Rs i ↔ v ∈ Ps i ∨ v ∈ Qs (σ i) := by
            intro i v
            simp only [Rs, List.mem_append]
            constructor
            · rintro (h | h)
              · exact Or.inl (List.dropLast_subset _ h)
              · exact Or.inr h
            · rintro (h | h)
              · conv_lhs at h => rw [← List.dropLast_append_getLast (hPs_path i).1.1]
                rw [List.mem_append, List.mem_singleton] at h
                rcases h with hd | rfl
                · exact Or.inl hd
                · exact Or.inr (hmatch i ▸ List.head_mem _)
              · exact Or.inr h
          refine ⟨Rs, ?_, ?_⟩
          · intro i
            by_cases hlen1 : (Ps i).dropLast = []
            · -- `Ps i = [x_i]`, so `x_i ∈ A` and `Rs i = Qs (σ i)` starts at `x_i`!
              have hP1 : (Ps i).length = 1 := by
                have hpos := List.length_pos_of_ne_nil (hPs_path i).1.1
                have : (Ps i).dropLast.length = 0 := by simp [hlen1]
                rw [List.length_dropLast] at this; omega
              obtain ⟨z, hz⟩ := List.length_eq_one_iff.mp hP1
              have hzA : z ∈ A := by
                have := (hPs_path i).2.choose_spec.1
                simp [hz] at this; exact this
              have hQhead : (Qs (σ i)).head (hQs_path (σ i)).1.1 = z := by
                have := hmatch i
                simp [hz] at this; exact this
              have hRs_eq : Rs i = Qs (σ i) := by simp [Rs, hlen1]
              rw [hRs_eq]
              refine ⟨(hQs_path (σ i)).1.mono hG'_le, (hQs_path (σ i)).1.1, ?_, (hQs_path (σ i)).2.choose_spec.2⟩
              rwa [hQhead]
            · -- `(Ps i).dropLast ≠ []`: glue `(Ps i).dropLast` and `Qs (σ i)`!
              have hPge2 : 2 ≤ (Ps i).length := by
                have : 0 < (Ps i).dropLast.length := List.length_pos_of_ne_nil hlen1
                rw [List.length_dropLast] at this; omega
              have hdrop_simp : IsSimplePath G ((Ps i).dropLast) := by
                have htake : (Ps i).dropLast = (Ps i).take ((Ps i).length - 1) := List.dropLast_eq_take
                rw [htake]
                exact ((hPs_path i).1.take (by omega)).mono hG'_le
              have hQ_simp : IsSimplePath G (Qs (σ i)) := (hQs_path (σ i)).1.mono hG'_le
              have hdisj_i : List.Disjoint (Ps i).dropLast (Qs (σ i)) := by
                intro w hw1 hw2
                have hwP : w ∈ Ps i := List.dropLast_subset _ hw1
                have hwX : w ∈ X := hPQ_disj_outX i (σ i) w hwP hw2
                have hw_last := hPs_onlyX i w hwP hwX
                have hnod := (hPs_path i).1.2.1
                rw [← List.dropLast_append_getLast (hPs_path i).1.1, List.nodup_append] at hnod
                exact hnod.2.2 w hw1 ((Ps i).getLast (hPs_path i).1.1) (List.mem_singleton_self _) hw_last
              have hadj_glue : G.Adj ((Ps i).dropLast.getLast hlen1) ((Qs (σ i)).head hQ_simp.1) := by
                rw [hmatch i]
                have h1 : (Ps i).dropLast.getLast hlen1 = (Ps i)[(Ps i).length - 2]'(by omega) := by
                  rw [List.getLast_eq_getElem, List.getElem_dropLast]
                  congr 1
                  rw [List.length_dropLast]
                  omega
                have h2 : (Ps i).getLast (hPs_path i).1.1 = (Ps i)[(Ps i).length - 2 + 1]'(by omega) := by
                  rw [List.getLast_eq_getElem]; congr 1; omega
                rw [h1, h2]
                exact hG'_le ((hPs_path i).1.2.2 ((Ps i).length - 2) (by omega))
              have hglued := simplePath_append_of_adj hdrop_simp hQ_simp hdisj_i hadj_glue
              refine ⟨hglued, hglued.1, ?_, ?_⟩
              · have h1 : (Rs i).head hglued.1 = (Ps i).dropLast.head hlen1 :=
                  List.head_append_of_ne_nil hlen1
                have h2 : (Ps i).dropLast.head hlen1 = (Ps i).head (hPs_path i).1.1 := by
                  rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero, List.getElem_dropLast]
                rw [h1, h2]
                exact (hPs_path i).2.choose_spec.1
              · have h1 : (Rs i).getLast hglued.1 = (Qs (σ i)).getLast hQ_simp.1 :=
                  List.getLast_append_of_ne_nil _ hQ_simp.1
                rw [h1]
                exact (hQs_path (σ i)).2.choose_spec.2
          · -- Pairwise vertex-disjointness of `Rs`!
            intro i j hij w hwi hwj
            rw [hRs_mem] at hwi hwj
            rcases hwi with hwiP | hwiQ <;> rcases hwj with hwjP | hwjQ
            · exact hPs_disj i j hij hwiP hwjP
            · have hwX := hPQ_disj_outX i (σ j) w hwiP hwjQ
              have h1 := hPs_onlyX i w hwiP hwX
              have h2 := hQs_onlyX (σ j) w hwjQ hwX
              have h3 := hmatch j
              have heq_end : eP i = eP j := Subtype.ext (h1.symm.trans (h2.trans h3))
              exact hij (eP.injective heq_end)
            · have hwX := hPQ_disj_outX j (σ i) w hwjP hwiQ
              have h1 := hPs_onlyX j w hwjP hwX
              have h2 := hQs_onlyX (σ i) w hwiQ hwX
              have h3 := hmatch i
              have heq_end : eP j = eP i := Subtype.ext (h1.symm.trans (h2.trans h3))
              exact hij (eP.injective heq_end).symm
            · exact hQs_disj (σ i) (σ j) (fun h => hij (σ.injective h)) hwiQ hwjQ

end MengerTheorem

end LovaszVT
