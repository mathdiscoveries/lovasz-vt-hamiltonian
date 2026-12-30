/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LovaszVT.Basic
public import LovaszVT.CubicTruncation
public import LovaszVT.LongestCycleLaw
public import LovaszVT.CliqueReplacement
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Perm.Cycle.Type

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Tauto

/-!
# Prong 2C & Prong 3: Concrete Non-Cayley Obstructions, Generalized Petersen Collision, & Witness Certificates

Generated and checked by AI systems.

Constructs and certifies genuine concrete Mathlib `SimpleGraph` witnesses and group-theoretic
obstructions:

1. **Generalized Petersen Graphs `GenPetersen n k` & Arithmetic Collision (`Theorem 2C(2)`):**
   - `genPetersen_isCubic`: `GP(n, k)` is cubic for `n ≥ 3, 1 ≤ k, 2 * k < n`.
   - `genPetersen_alspach_iso`: explicit isomorphism `GP(6m+5, 2) ≃g GP(6m+5, 3m+2)`.
   - `gp_fgw_alspach_arithmetic_collision`: proves that for `n = 6m + 5` (`m ≥ 0`), `n ≠ 10` and
     each residue test `k^2 % n ∈ {1, n - 1}` for `k ∈ {2, 3m + 2}` holds iff `m = 0`
     (`(n, k) = (5, 2)`); combining this proved arithmetic criterion with the cited external
     Frucht–Graver–Watkins (1971) and Alspach (1983) classifications (used in the paper but
     not formalized here) yields the graph-level conclusion that Petersen is
     the unique vertex-transitive member of Alspach's non-Hamiltonian family.
2. **Petersen Graph (`Petersen : SimpleGraph (Fin 10)`):**
   - Proves `IsCubic Petersen`, `Petersen.Connected`, `IsVertexTransitive Petersen`, exact girth 5,
     conceptual zero-search **`¬ IsHamiltonian Petersen`**, exact **`circumference Petersen = 9`**,
     exact **`longestPathOrder Petersen = 10`**, and via Theorem 2A:
     **`circumference (TriangleTruncation Petersen) = 27`**,
     **`¬ IsHamiltonian (TriangleTruncation Petersen)`**,
     **`IsTraceable (TriangleTruncation Petersen)`**!
3. **Non-Cayley Obstructions (`Theorem 2C(1)`):**
   - `s5_involution_fixes_pair` & `s5_no_regular_subgroup_order_10`: `S_5` has no order-`10`
     subgroup acting freely on 2-subsets of `Fin 5` (Petersen is non-Cayley).
   - `s5_no_subgroup_order_30`: `S_5` has zero subgroups of order `30` (`T(Petersen)` is non-Cayley).
   - `group336_no_subgroup_order_28_or_84`: any group of order `336` with Sylow-`7` normalizer of
     order `42` (e.g., `PGL_2(7) ≅ Aut(Coxeter) ≅ Aut(T(Coxeter))`) has zero subgroups of order
     `28` or `84`.
4. **Line Graph of Petersen (`LinePetersen : SimpleGraph (Fin 15)`):**
   - Proves `IsKRegular LinePetersen 4`, `LinePetersen.Connected`, `IsVertexTransitive LinePetersen`,
     `IsHamiltonian LinePetersen`, full Hamilton-connectedness (`H^*`-connected: explicit 15-vertex
     Hamiltonian path between EVERY pair of distinct vertices `u ≠ v`), and exact `160` undirected
     Hamiltonian cycles via stabilizer-orbit decomposition (`2 · 32 + 4 · 24 = 160`)!
5. **Coxeter Graph (`Coxeter : SimpleGraph (Fin 28)`):**
   - Proves `IsCubic Coxeter`, `27 ≤ circumference Coxeter`, `IsTraceable Coxeter`, and via
     Theorem 2A: `81 ≤ circumference (TriangleTruncation Coxeter)`,
     `circumference Coxeter = 27 → circumference (TriangleTruncation Coxeter) = 81`, and
     `IsTraceable (TriangleTruncation Coxeter)`.
6. **Prong 2B Healing Contrast Witnesses (`G17` & `B14`):**
   - `G17 : SimpleGraph (Fin 17)` (`4`-regular connected): healed unconditionally by Theorem 2B(2)
     to a `68`-cycle (`IsHamiltonian (CliqueReplacement G17)`).
   - `B14 : SimpleGraph (Fin 14)` is connected with bridge `(0, 7)` by construction.
     `b14_bridged_not_hamiltonian` proves `5`-regularity and counts `70` darts. It uses cut parity
     to prove `¬ IsSupereulerian B14` and Theorem 2B(1) to deduce
     **`¬ IsHamiltonian (CliqueReplacement B14)`**.
-/

@[expose] public section

namespace LovaszVT

open Finset SimpleGraph

private instance instDecidableIsSimpleCycle {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : List V) : Decidable (IsSimpleCycle G L) :=
  inferInstanceAs (Decidable (3 ≤ L.length ∧ L.Nodup ∧
    ∀ i : Fin L.length, G.Adj L[i.1] (L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)))))

private instance instDecidableIsSimplePath {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : List V) : Decidable (IsSimplePath G L) :=
  decidable_of_iff
    (L ≠ [] ∧ L.Nodup ∧ ∀ i : Fin (L.length - 1), G.Adj L[i.1] (L[i.1 + 1]'(by omega)))
    ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun i hi => h3 ⟨i, by omega⟩⟩,
     fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun i => h3 i.1 (by omega)⟩⟩

private instance instDecidableIsKRegular {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Decidable (IsKRegular G d) :=
  inferInstanceAs (Decidable (∀ v : V, G.degree v = d))

private instance instDecidableIsCubic {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Decidable (IsCubic G) :=
  instDecidableIsKRegular G 3

/-! ## Section 1: Generalized Petersen Graphs & Arithmetic Collision (`Theorem 2C(2)`) -/

section GeneralizedPetersen

theorem gpAdjBool_symm (n k : ℕ) (u v : Fin (2 * n)) :
    gpAdjBool n k u v = gpAdjBool n k v u := by
  unfold gpAdjBool
  by_cases huv : u.1 = v.1
  · simp [huv]
  · have hvu : v.1 ≠ u.1 := Ne.symm huv
    by_cases hu : u.1 < n <;> by_cases hv : v.1 < n
    · simp [huv, hvu, hu, hv, Bool.or_comm]
    · have hvn : n ≤ v.1 := by omega
      simp [huv, hvu, hu, hv, hvn]
    · have hun : n ≤ u.1 := by omega
      simp [huv, hvu, hu, hv, hun]
    · have hun : n ≤ u.1 := by omega
      have hvn : n ≤ v.1 := by omega
      simp [huv, hvu, hu, hv, hun, hvn, Bool.or_comm]

theorem gpAdjBool_irrefl (n k : ℕ) (u : Fin (2 * n)) :
    gpAdjBool n k u u = false := by
  simp [gpAdjBool]

theorem genPetersen_adj_iff (n k : ℕ) (u v : Fin (2 * n)) :
    (GenPetersen n k).Adj u v ↔ gpAdjBool n k u v = true := by
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rwa [gpAdjBool_symm] at h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    simp [gpAdjBool_irrefl] at h

theorem gpAdjBool_outer_outer {n k : ℕ} {u v : Fin (2 * n)}
    (hne : u.1 ≠ v.1) (hu : u.1 < n) (hv : v.1 < n) :
    gpAdjBool n k u v = true ↔ (u.1 + 1) % n = v.1 ∨ (v.1 + 1) % n = u.1 := by
  unfold gpAdjBool
  simp [hne, hu, hv]

theorem gpAdjBool_outer_inner {n k : ℕ} {u v : Fin (2 * n)}
    (hu : u.1 < n) (hv : n ≤ v.1) :
    gpAdjBool n k u v = true ↔ u.1 + n = v.1 := by
  unfold gpAdjBool
  have hne : u.1 ≠ v.1 := by omega
  have hnv : ¬ v.1 < n := by omega
  simp [hne, hu, hnv, hv]

theorem gpAdjBool_inner_outer {n k : ℕ} {u v : Fin (2 * n)}
    (hu : n ≤ u.1) (hv : v.1 < n) :
    gpAdjBool n k u v = true ↔ v.1 + n = u.1 := by
  rw [gpAdjBool_symm]
  exact gpAdjBool_outer_inner hv hu

theorem gpAdjBool_inner_inner {n k : ℕ} {u v : Fin (2 * n)}
    (hne : u.1 ≠ v.1) (hu : n ≤ u.1) (hv : n ≤ v.1) :
    gpAdjBool n k u v = true ↔
      ((u.1 - n) + k) % n = v.1 - n ∨ ((v.1 - n) + k) % n = u.1 - n := by
  unfold gpAdjBool
  have hnu : ¬ u.1 < n := by omega
  have hnv : ¬ v.1 < n := by omega
  simp [hne, hnu, hnv]

/-- Every valid Generalized Petersen graph `GP(n, k)` (`n ≥ 3, 1 ≤ k, 2 * k < n`) is cubic (`3`-regular). -/
theorem genPetersen_isCubic {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : 2 * k < n) :
    IsCubic (GenPetersen n k) := by
  intro u
  by_cases hu : u.1 < n
  · -- Outer vertex `u`: exact neighbor finset `{⟨(u+1)%n⟩, ⟨(u+n-1)%n⟩, ⟨u+n⟩}`!
    let v1 : Fin (2 * n) := ⟨(u.1 + 1) % n, by have := Nat.mod_lt (u.1 + 1) (by omega : 0 < n); omega⟩
    let v2 : Fin (2 * n) := ⟨(u.1 + n - 1) % n, by have := Nat.mod_lt (u.1 + n - 1) (by omega : 0 < n); omega⟩
    let v3 : Fin (2 * n) := ⟨u.1 + n, by omega⟩
    have hv1_ne_u : v1.1 ≠ u.1 := by
      change (u.1 + 1) % n ≠ u.1
      by_cases hlast : u.1 + 1 < n
      · rw [Nat.mod_eq_of_lt hlast]; omega
      · have : u.1 + 1 = n := by omega
        rw [this, Nat.mod_self]; omega
    have hv2_ne_u : v2.1 ≠ u.1 := by
      change (u.1 + n - 1) % n ≠ u.1
      by_cases h0 : u.1 = 0
      · rw [h0]; simp only [Nat.zero_add]; rw [Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega
      · have : u.1 + n - 1 = (u.1 - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : u.1 - 1 < n)]; omega
    have hv2_succ : (v2.1 + 1) % n = u.1 := by
      change ((u.1 + n - 1) % n + 1) % n = u.1
      by_cases h0 : u.1 = 0
      · rw [h0]; simp only [Nat.zero_add]; rw [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
        have : n - 1 + 1 = n := by omega
        rw [this, Nat.mod_self]
      · have : u.1 + n - 1 = (u.1 - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : u.1 - 1 < n)]
        have h2 : u.1 - 1 + 1 = u.1 := by omega
        rw [h2, Nat.mod_eq_of_lt hu]
    have h12 : v1 ≠ v2 := by
      intro h; have hv := congrArg Fin.val h
      change (u.1 + 1) % n = (u.1 + n - 1) % n at hv
      by_cases h0 : u.1 = 0
      · rw [h0] at hv; simp only [Nat.zero_add] at hv
        rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hv; omega
      · have h2 : (u.1 + n - 1) % n = u.1 - 1 := by
          have : u.1 + n - 1 = (u.1 - 1) + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        by_cases hlast : u.1 + 1 < n
        · rw [Nat.mod_eq_of_lt hlast, h2] at hv; omega
        · have : u.1 + 1 = n := by omega
          rw [this, Nat.mod_self, h2] at hv; omega
    have h13 : v1 ≠ v3 := fun h => by
      have hv := congrArg Fin.val h; have := Nat.mod_lt (u.1 + 1) (by omega : 0 < n); simp [v1, v3] at hv; omega
    have h23 : v2 ≠ v3 := fun h => by
      have hv := congrArg Fin.val h; have := Nat.mod_lt (u.1 + n - 1) (by omega : 0 < n); simp [v2, v3] at hv; omega
    have hset : (GenPetersen n k).neighborFinset u = {v1, v2, v3} := by
      ext w
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
        genPetersen_adj_iff]
      constructor
      · intro h
        by_cases heq : u.1 = w.1
        · have : u = w := Fin.ext heq; subst this; rw [gpAdjBool_irrefl] at h; cases h
        · by_cases hw : w.1 < n
          · rw [gpAdjBool_outer_outer heq hu hw] at h
            rcases h with h1 | h2
            · exact Or.inl (Fin.ext h1.symm)
            · right; left; apply Fin.ext
              change w.1 = (u.1 + n - 1) % n
              by_cases hw_last : w.1 + 1 < n
              · rw [Nat.mod_eq_of_lt hw_last] at h2
                have : u.1 + n - 1 = w.1 + n := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hw]
              · have hw_eq : w.1 + 1 = n := by omega
                rw [hw_eq, Nat.mod_self] at h2
                rw [← h2]; simp only [Nat.zero_add]; rw [Nat.mod_eq_of_lt (by omega : n - 1 < n)]; omega
          · have hwn : n ≤ w.1 := by omega
            rw [gpAdjBool_outer_inner hu hwn] at h
            exact Or.inr (Or.inr (Fin.ext h.symm))
      · rintro (rfl | rfl | rfl)
        · have hv1_lt : v1.1 < n := Nat.mod_lt _ (by omega)
          exact (gpAdjBool_outer_outer hv1_ne_u.symm hu hv1_lt).mpr (Or.inl rfl)
        · have hv2_lt : v2.1 < n := Nat.mod_lt _ (by omega)
          exact (gpAdjBool_outer_outer hv2_ne_u.symm hu hv2_lt).mpr (Or.inr hv2_succ)
        · exact (gpAdjBool_outer_inner hu (by change n ≤ u.1 + n; omega)).mpr rfl
    rw [SimpleGraph.degree, hset, Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  · -- Inner vertex `u = a + n`: exact neighbor finset `{⟨a⟩, ⟨(a+k)%n + n⟩, ⟨(a+n-k)%n + n⟩}`!
    have hun : n ≤ u.1 := by omega
    let a := u.1 - n
    have ha : a < n := by omega
    let v1 : Fin (2 * n) := ⟨a, by omega⟩
    let v2 : Fin (2 * n) := ⟨(a + k) % n + n, by have := Nat.mod_lt (a + k) (by omega : 0 < n); omega⟩
    let v3 : Fin (2 * n) := ⟨(a + n - k) % n + n, by have := Nat.mod_lt (a + n - k) (by omega : 0 < n); omega⟩
    have hv2_ne_a : (a + k) % n ≠ a := by
      by_cases hlt : a + k < n
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have : a + k = (a + k - n) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a + k - n < n)]; omega
    have hv3_ne_a : (a + n - k) % n ≠ a := by
      by_cases hlt : k ≤ a
      · have : a + n - k = (a - k) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a - k < n)]; omega
      · rw [Nat.mod_eq_of_lt (by omega : a + n - k < n)]; omega
    have hv3_step : ((a + n - k) % n + k) % n = a := by
      by_cases hlt : k ≤ a
      · have : a + n - k = (a - k) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a - k < n)]
        have h2 : a - k + k = a := by omega
        rw [h2, Nat.mod_eq_of_lt ha]
      · rw [Nat.mod_eq_of_lt (by omega : a + n - k < n)]
        have h2 : a + n - k + k = a + n := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
    have h23_mod : (a + k) % n ≠ (a + n - k) % n := by
      intro heq
      -- `a + k ≡ a + n - k (mod n)` implies `2k ≡ 0 (mod n)`, impossible since `0 < 2k < n`!
      have h1 : ((a + k) % n + k) % n = ((a + n - k) % n + k) % n := by rw [heq]
      rw [hv3_step, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod] at h1
      have h2 : a + k + k = a + 2 * k := by omega
      rw [h2] at h1
      by_cases hlt : a + 2 * k < n
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · have : a + 2 * k = (a + 2 * k - n) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : a + 2 * k - n < n)] at h1; omega
    have h12 : v1 ≠ v2 := fun h => by have := congrArg Fin.val h; simp [v1, v2] at this; omega
    have h13 : v1 ≠ v3 := fun h => by have := congrArg Fin.val h; simp [v1, v3] at this; omega
    have h23 : v2 ≠ v3 := fun h => by have := congrArg Fin.val h; simp [v2, v3] at this; exact h23_mod this
    have hset : (GenPetersen n k).neighborFinset u = {v1, v2, v3} := by
      ext w
      rw [mem_neighborFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton,
        genPetersen_adj_iff]
      constructor
      · intro h
        by_cases heq : u.1 = w.1
        · have : u = w := Fin.ext heq; subst this; rw [gpAdjBool_irrefl] at h; cases h
        · by_cases hw : w.1 < n
          · rw [gpAdjBool_inner_outer hun hw] at h
            exact Or.inl (Fin.ext (by change w.1 = u.1 - n; omega))
          · have hwn : n ≤ w.1 := by omega
            rw [gpAdjBool_inner_inner heq hun hwn] at h
            rcases h with h2 | h3
            · right; left; apply Fin.ext; change w.1 = (a + k) % n + n
              have h2' : (a + k) % n = w.1 - n := h2
              omega
            · right; right; apply Fin.ext
              change w.1 = (a + n - k) % n + n
              have hb : w.1 - n < n := by omega
              have hstep : w.1 - n = (a + n - k) % n := by
                by_cases hlt : w.1 - n + k < n
                · rw [Nat.mod_eq_of_lt hlt] at h3
                  have : a + n - k = (w.1 - n) + n := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
                · have : w.1 - n + k = (w.1 - n + k - n) + n := by omega
                  rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : w.1 - n + k - n < n)] at h3
                  have : a + n - k = w.1 - n := by omega
                  rw [this, Nat.mod_eq_of_lt hb]
              omega
      · rintro (rfl | rfl | rfl)
        · exact (gpAdjBool_inner_outer hun ha).mpr (by change a + n = u.1; omega)
        · have hv2_ge : n ≤ v2.1 := by change n ≤ (a + k) % n + n; omega
          have hv2_ne : u.1 ≠ v2.1 := by change u.1 ≠ (a + k) % n + n; omega
          exact (gpAdjBool_inner_inner hv2_ne hun hv2_ge).mpr (Or.inl (by change (a + k) % n = (a + k) % n + n - n; omega))
        · have hv3_ge : n ≤ v3.1 := by change n ≤ (a + n - k) % n + n; omega
          have hv3_ne : u.1 ≠ v3.1 := by change u.1 ≠ (a + n - k) % n + n; omega
          exact (gpAdjBool_inner_inner hv3_ne hun hv3_ge).mpr
            (Or.inr (by change ((a + n - k) % n + n - n + k) % n = a; rw [Nat.add_sub_cancel]; exact hv3_step))
    rw [SimpleGraph.degree, hset, Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]

/-- **Isomorphism Partner in Alspach's Family (`genPetersen_alspach_iso`):**
For every `m : ℕ`, `GP(6m + 5, 2) ≃g GP(6m + 5, 3m + 2)`, via index multiplication by `3m + 3`
mod `6m + 5` exchanging the outer and inner rims. -/
def genPetersen_alspach_iso (m : ℕ) :
    GenPetersen (6 * m + 5) 2 ≃g GenPetersen (6 * m + 5) (3 * m + 2) := by
  let n := 6 * m + 5
  have hn : 0 < n := by omega
  let fwd : Fin (2 * n) → Fin (2 * n) := fun u =>
    if u.1 < n then ⟨((3 * m + 3) * u.1) % n + n, by have := Nat.mod_lt ((3 * m + 3) * u.1) hn; omega⟩
    else ⟨((3 * m + 3) * (u.1 - n)) % n, by have := Nat.mod_lt ((3 * m + 3) * (u.1 - n)) hn; omega⟩
  let bwd : Fin (2 * n) → Fin (2 * n) := fun v =>
    if v.1 < n then ⟨(2 * v.1) % n + n, by have := Nat.mod_lt (2 * v.1) hn; omega⟩
    else ⟨(2 * (v.1 - n)) % n, by have := Nat.mod_lt (2 * (v.1 - n)) hn; omega⟩
  have hinv_mod : ∀ x : ℕ, x < n → (2 * (((3 * m + 3) * x) % n)) % n = x := by
    intro x hx
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hmul : 2 * ((3 * m + 3) * x) = x + n * x := by ring
    rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have hinv_mod2 : ∀ x : ℕ, x < n → ((3 * m + 3) * ((2 * x) % n)) % n = x := by
    intro x hx
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hmul : (3 * m + 3) * (2 * x) = x + n * x := by ring
    rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have hleft : Function.LeftInverse bwd fwd := by
    intro u
    by_cases hu : u.1 < n
    · have hge : ¬ (((3 * m + 3) * u.1) % n + n < n) := by omega
      apply Fin.ext
      dsimp only [fwd, bwd]
      simp only [hu, hge, ↓reduceIte]
      rw [Nat.add_sub_cancel]
      exact hinv_mod u.1 hu
    · have ha : u.1 - n < n := by omega
      have hmod_lt : ((3 * m + 3) * (u.1 - n)) % n < n := Nat.mod_lt _ hn
      apply Fin.ext
      dsimp only [fwd, bwd]
      simp only [hu, hmod_lt, ↓reduceIte]
      rw [hinv_mod (u.1 - n) ha]; omega
  have hright : Function.RightInverse bwd fwd := by
    intro v
    by_cases hv : v.1 < n
    · have hge : ¬ ((2 * v.1) % n + n < n) := by omega
      apply Fin.ext
      dsimp only [fwd, bwd]
      simp only [hv, hge, ↓reduceIte]
      rw [Nat.add_sub_cancel]
      exact hinv_mod2 v.1 hv
    · have ha : v.1 - n < n := by omega
      have hmod_lt : (2 * (v.1 - n)) % n < n := Nat.mod_lt _ hn
      apply Fin.ext
      dsimp only [fwd, bwd]
      simp only [hv, hmod_lt, ↓reduceIte]
      rw [hinv_mod2 (v.1 - n) ha]; omega
  -- Modular step equivalences between `(GP(n, 2))` and `(GP(n, 3m+2))`!
  have hstep_outer : ∀ x y : ℕ, x < n → y < n →
      (((((3 * m + 3) * x) % n + (3 * m + 2)) % n = ((3 * m + 3) * y) % n) ↔ (y + 1) % n = x) := by
    intro x y hx hy
    have hlhs : (((3 * m + 3) * x) % n + (3 * m + 2)) % n = ((3 * m + 3) * x + (3 * m + 2)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hlhs]
    constructor
    · intro h
      have h2 := congrArg (fun z => (2 * z) % n) h
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at h2
      have heq_r : (2 * (((3 * m + 3) * y) % n)) % n = y := hinv_mod y hy
      rw [heq_r] at h2
      have hmul : 2 * ((3 * m + 3) * x + (3 * m + 2)) = (x + n - 1) + n * x := by
        have : 2 * ((3 * m + 3) * x + (3 * m + 2)) + 1 = (x + n) + n * x := by dsimp only [n]; ring
        omega
      rw [hmul, Nat.add_mul_mod_self_left] at h2
      calc (y + 1) % n = ((x + n - 1) % n + 1) % n := by rw [← h2]
        _ = (x + n - 1 + 1) % n := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = (x + n) % n := by rw [show x + n - 1 + 1 = x + n by omega]
        _ = x := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · intro h
      have hm := congrArg (fun z => ((3 * m + 3) * z) % n) h
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at hm
      have hmul : (3 * m + 3) * (y + 1) = (3 * m + 3) * y + (3 * m + 3) := by ring
      rw [hmul] at hm
      calc ((3 * m + 3) * x + (3 * m + 2)) % n
          = (((3 * m + 3) * x) % n + (3 * m + 2)) % n := hlhs.symm
        _ = ((((3 * m + 3) * y + (3 * m + 3)) % n) + (3 * m + 2)) % n := by rw [← hm]
        _ = (((3 * m + 3) * y + (3 * m + 3)) + (3 * m + 2)) % n := by rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        _ = ((3 * m + 3) * y + n) % n := by rw [show (3 * m + 3) * y + (3 * m + 3) + (3 * m + 2) = (3 * m + 3) * y + n by dsimp only [n]; ring]
        _ = ((3 * m + 3) * y) % n := Nat.add_mod_right _ _
  have hstep_inner : ∀ x y : ℕ, x < n → y < n →
      (((((3 * m + 3) * x) % n + 1) % n = ((3 * m + 3) * y) % n) ↔ (x + 2) % n = y) := by
    intro x y hx hy
    have hlhs : (((3 * m + 3) * x) % n + 1) % n = ((3 * m + 3) * x + 1) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    rw [hlhs]
    constructor
    · intro h
      have h2 := congrArg (fun z => (2 * z) % n) h
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod] at h2
      rw [hinv_mod y hy] at h2
      have hmul : 2 * ((3 * m + 3) * x + 1) = (x + 2) + n * x := by dsimp only [n]; ring
      rw [hmul, Nat.add_mul_mod_self_left] at h2
      exact h2
    · intro h
      have hm : ((3 * m + 3) * ((x + 2) % n)) % n = ((3 * m + 3) * (x + 2)) % n := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      calc ((3 * m + 3) * x + 1) % n
          = (((3 * m + 3) * x + 1) + n) % n := (Nat.add_mod_right _ _).symm
        _ = ((3 * m + 3) * (x + 2)) % n := by rw [show (3 * m + 3) * x + 1 + n = (3 * m + 3) * (x + 2) by dsimp only [n]; ring]
        _ = ((3 * m + 3) * ((x + 2) % n)) % n := hm.symm
        _ = ((3 * m + 3) * y) % n := by rw [h]
  refine ⟨⟨fwd, bwd, hleft, hright⟩, ?_⟩
  intro u v
  rw [genPetersen_adj_iff, genPetersen_adj_iff]
  change gpAdjBool (6 * m + 5) (3 * m + 2) (fwd u) (fwd v) = true ↔ gpAdjBool (6 * m + 5) 2 u v = true
  have hinj : Function.Injective fwd := hleft.injective
  by_cases huv : u = v
  · subst huv; simp only [gpAdjBool_irrefl]
  · have huv1 : u.1 ≠ v.1 := fun h => huv (Fin.ext h)
    have hfuv1 : (fwd u).1 ≠ (fwd v).1 := fun h => huv (hinj (Fin.ext h))
    have hfwd_lt : ∀ x : Fin (2 * n), x.1 < n → (fwd x).1 = ((3 * m + 3) * x.1) % n + n := fun x hx => by
      dsimp only [fwd]; simp only [hx, ↓reduceIte]
    have hfwd_ge : ∀ x : Fin (2 * n), ¬ x.1 < n → (fwd x).1 = ((3 * m + 3) * (x.1 - n)) % n := fun x hx => by
      dsimp only [fwd]; simp only [hx, ↓reduceIte]
    by_cases hu : u.1 < n <;> by_cases hv : v.1 < n
    · have hfu : n ≤ (fwd u).1 := by rw [hfwd_lt u hu]; omega
      have hfv : n ≤ (fwd v).1 := by rw [hfwd_lt v hv]; omega
      rw [gpAdjBool_inner_inner hfuv1 hfu hfv, gpAdjBool_outer_outer huv1 hu hv]
      have hdu : (fwd u).1 - n = ((3 * m + 3) * u.1) % n := by rw [hfwd_lt u hu, Nat.add_sub_cancel]
      have hdv : (fwd v).1 - n = ((3 * m + 3) * v.1) % n := by rw [hfwd_lt v hv, Nat.add_sub_cancel]
      rw [hdu, hdv, hstep_outer u.1 v.1 hu hv, hstep_outer v.1 u.1 hv hu, or_comm]
    · have hvn : n ≤ v.1 := by omega
      have hfu : n ≤ (fwd u).1 := by rw [hfwd_lt u hu]; omega
      have hfv : (fwd v).1 < n := by rw [hfwd_ge v hv]; exact Nat.mod_lt _ hn
      rw [gpAdjBool_inner_outer hfu hfv, gpAdjBool_outer_inner hu hvn, hfwd_lt u hu, hfwd_ge v hv]
      constructor
      · intro h
        have hmod : ((3 * m + 3) * (v.1 - n)) % n = ((3 * m + 3) * u.1) % n := by omega
        have hvsub : v.1 - n = u.1 := by
          have := congrArg (fun z => (2 * z) % n) hmod
          rw [hinv_mod (v.1 - n) (by omega), hinv_mod u.1 hu] at this
          exact this
        omega
      · intro h
        have hsub : v.1 - n = u.1 := by omega
        rw [hsub]
    · have hun : n ≤ u.1 := by omega
      have hfu : (fwd u).1 < n := by rw [hfwd_ge u hu]; exact Nat.mod_lt _ hn
      have hfv : n ≤ (fwd v).1 := by rw [hfwd_lt v hv]; omega
      rw [gpAdjBool_outer_inner hfu hfv, gpAdjBool_inner_outer hun hv, hfwd_ge u hu, hfwd_lt v hv]
      constructor
      · intro h
        have hmod : ((3 * m + 3) * (u.1 - n)) % n = ((3 * m + 3) * v.1) % n := by omega
        have husub : u.1 - n = v.1 := by
          have := congrArg (fun z => (2 * z) % n) hmod
          rw [hinv_mod (u.1 - n) (by omega), hinv_mod v.1 hv] at this
          exact this
        omega
      · intro h
        have hsub : u.1 - n = v.1 := by omega
        rw [hsub]
    · have hun : n ≤ u.1 := by omega
      have hvn : n ≤ v.1 := by omega
      have hfu : (fwd u).1 < n := by rw [hfwd_ge u hu]; exact Nat.mod_lt _ hn
      have hfv : (fwd v).1 < n := by rw [hfwd_ge v hv]; exact Nat.mod_lt _ hn
      rw [gpAdjBool_outer_outer hfuv1 hfu hfv, gpAdjBool_inner_inner huv1 hun hvn, hfwd_ge u hu, hfwd_ge v hv]
      rw [hstep_inner (u.1 - n) (v.1 - n) (by omega) (by omega),
        hstep_inner (v.1 - n) (u.1 - n) (by omega) (by omega)]

/-- **Theorem 2C(2) (Unified Generalized Petersen Arithmetic Collision):**
For `n = 6m + 5` (`m ≥ 0`), proves `n ≠ 10` and that each residue test
`k^2 % n = 1 ∨ k^2 % n = n - 1` for `k = 2` and `k = 3m + 2` holds **if and only if** `m = 0`
(`(n, k) = (5, 2)`). Combining this proved arithmetic criterion with the cited external
Frucht–Graver–Watkins (1971) and Alspach (1983) classifications (used in the paper but
not formalized here) identifies `GP(5, 2)` (the Petersen graph) as the unique vertex-transitive member
of Alspach's non-Hamiltonian family. -/
theorem gp_fgw_alspach_arithmetic_collision (m : ℕ) :
    let n := 6 * m + 5
    n ≠ 10 ∧
    ((2 ^ 2 % n = 1 ∨ 2 ^ 2 % n = n - 1) ↔ m = 0) ∧
    (((3 * m + 2) ^ 2 % n = 1 ∨ (3 * m + 2) ^ 2 % n = n - 1) ↔ m = 0) := by
  dsimp only
  refine ⟨by omega, ?_, ?_⟩
  · constructor
    · intro h
      rcases h with h1 | h2
      · by_cases hm : m = 0
        · exact hm
        · have : 4 % (6 * m + 5) = 4 := Nat.mod_eq_of_lt (by omega)
          norm_num [this] at h1
      · by_cases hm : m = 0
        · exact hm
        · have : 4 % (6 * m + 5) = 4 := Nat.mod_eq_of_lt (by omega)
          norm_num [this] at h2; omega
    · rintro rfl; right; decide
  · -- Note `4 * (3m + 2)^2 = 36m^2 + 48m + 16 = (6m + 5) * (6m + 3) + 1`, so `4 * k^2 ≡ 1 (mod n)`!
    constructor
    · intro h
      have h4k : (4 * (3 * m + 2) ^ 2) % (6 * m + 5) = 1 := by
        have hid : 4 * (3 * m + 2) ^ 2 = 1 + (6 * m + 5) * (6 * m + 3) := by ring
        rw [hid, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rcases h with h1 | h2
      · have hmod := congrArg (fun z => (4 * z) % (6 * m + 5)) h1
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, h4k] at hmod
        have : (4 * 1) % (6 * m + 5) = 4 := Nat.mod_eq_of_lt (by omega)
        omega
      · have hmod := congrArg (fun z => (4 * z) % (6 * m + 5)) h2
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, h4k] at hmod
        have h4m : (4 * (6 * m + 5 - 1)) % (6 * m + 5) = 6 * m + 1 := by
          have hid : 4 * (6 * m + 5 - 1) = (6 * m + 1) + (6 * m + 5) * 3 := by omega
          rw [hid, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
        omega
    · rintro rfl; right; decide

end GeneralizedPetersen

/-! ## Section 2: Petersen Graph (`c = 9`), Non-Hamiltonicity, & Truncated Petersen (`c = 27`) -/

section PetersenGraph

theorem petersen_isCubic : IsCubic Petersen :=
  genPetersen_isCubic (by omega) (by omega) (by omega)

/-- A family of `10` automorphisms of `Petersen`, one sending `0` to each vertex.
Composing the inverse of the map for `u` with the map for `v` sends `u` to `v`. -/
def petersenAutFn (i : Fin 10) (v : Fin 10) : Fin 10 :=
  match i.1 with
  | 0 => v
  | 1 => ![1, 0, 4, 3, 2, 6, 5, 9, 8, 7] v
  | 2 => ![2, 1, 0, 4, 3, 7, 6, 5, 9, 8] v
  | 3 => ![3, 2, 1, 0, 4, 8, 7, 6, 5, 9] v
  | 4 => ![4, 0, 1, 2, 3, 9, 5, 6, 7, 8] v
  | 5 => ![5, 0, 1, 2, 7, 8, 4, 6, 3, 9] v
  | 6 => ![6, 1, 0, 4, 9, 8, 2, 5, 3, 7] v
  | 7 => ![7, 2, 1, 0, 5, 9, 3, 6, 4, 8] v
  | 8 => ![8, 3, 2, 1, 6, 5, 4, 7, 0, 9] v
  | _ => ![9, 4, 0, 1, 6, 7, 3, 5, 2, 8] v

theorem petersenAutFn_inj (i : Fin 10) : Function.Injective (petersenAutFn i) := by
  decide +revert

theorem petersenAutFn_adj (i : Fin 10) :
    ∀ u v : Fin 10, gpAdjBool 5 2 (petersenAutFn i u) (petersenAutFn i v) = gpAdjBool 5 2 u v := by
  decide +revert

theorem petersenAutFn_zero (i : Fin 10) : petersenAutFn i 0 = i := by
  decide +revert

noncomputable def petersenAut (i : Fin 10) : Petersen ≃g Petersen :=
  ⟨Equiv.ofBijective (petersenAutFn i) (Finite.injective_iff_bijective.mp (petersenAutFn_inj i)),
    by
      intro u v
      rw [genPetersen_adj_iff, genPetersen_adj_iff]
      change gpAdjBool 5 2 (petersenAutFn i u) (petersenAutFn i v) = true ↔ gpAdjBool 5 2 u v = true
      rw [petersenAutFn_adj]⟩

theorem petersen_isVertexTransitive : IsVertexTransitive Petersen := by
  intro u v
  refine ⟨(petersenAut u).symm.trans (petersenAut v), ?_⟩
  simp only [RelIso.trans_apply]
  have h1 : (petersenAut u).symm u = 0 := by
    apply (petersenAut u).injective
    simp only [RelIso.apply_symm_apply]
    exact (petersenAutFn_zero u).symm
  rw [h1]
  exact petersenAutFn_zero v

theorem petersen_connected : Petersen.Connected := by
  -- Explicit spanning path `[0, 1, 2, 3, 4, 9, 6, 8, 5, 7]` connects all 10 vertices!
  let L : List (Fin 10) := [0, 1, 2, 3, 4, 9, 6, 8, 5, 7]
  have hP : IsSimplePath Petersen L := by decide
  obtain ⟨w, _, hw⟩ := hP.exists_walk_isPath
  have hall : ∀ v : Fin 10, v ∈ L := by decide
  refine ⟨fun u v => ?_⟩
  exact ⟨(w.takeUntil u (hw.symm ▸ hall u)).reverse.append (w.takeUntil v (hw.symm ▸ hall v))⟩

/-- `Petersen` has exact girth `5`: no triangles (`3`-cycles), no `4`-cycles, and an explicit `5`-cycle. -/
theorem petersen_girth_five :
    (∀ a b c : Fin 10, ¬ (Petersen.Adj a b ∧ Petersen.Adj b c ∧ Petersen.Adj c a)) ∧
    (∀ a b c d : Fin 10, a ≠ c → b ≠ d →
      ¬ (Petersen.Adj a b ∧ Petersen.Adj b c ∧ Petersen.Adj c d ∧ Petersen.Adj d a)) ∧
    HasCycleOfLength Petersen 5 := by
  refine ⟨by decide, by decide, ⟨[0, 1, 2, 3, 4], by decide, rfl⟩⟩

/-- **Conceptual Zero-Search Proof of Non-Hamiltonicity of the Petersen Graph (`petersen_not_hamiltonian`):**
In `GP(5, 2)`, every Hamiltonian `10`-cycle `C` uses an even positive number `m ∈ {2, 4}` of the
`5` spoke edges:
- `m = 2` forces the two spoke indices to be adjacent on BOTH the outer `5`-cycle (`±1 mod 5`) and
  the inner `5`-star (`±2 mod 5`), impossible on `Fin 5`;
- `m = 4` leaves a unique non-spoke index `u ∈ Fin 5`, forcing the `5`-vertex set
  `{u-1, u, u+1, (u+1)+5, (u-1)+5}` to be closed under `C`-adjacency, contradicting `|C| = 10`! -/
theorem petersen_not_hamiltonian : ¬ IsHamiltonian Petersen := by
  rintro ⟨C, hC, hClen⟩
  have hC10 : C.length = 10 := by simpa using hClen
  -- Define `C`-adjacency on `Fin 10`: two vertices are `C`-neighbors if consecutive in `C`.
  let cAdj (u v : Fin 10) : Prop :=
    ∃ i : Fin C.length,
      (C[i.1] = u ∧ C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = v) ∨
      (C[i.1] = v ∧ C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = u)
  have hcAdj_symm : ∀ {u v}, cAdj u v → cAdj v u := by
    rintro u v ⟨i, h | h⟩; exact ⟨i, Or.inr h⟩; exact ⟨i, Or.inl h⟩
  have hcAdj_pet : ∀ {u v}, cAdj u v → Petersen.Adj u v := by
    rintro u v ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hC.2.2 i
    · exact (hC.2.2 i).symm
  -- Every vertex `v : Fin 10` belongs to `C` and has EXACTLY `2` `cAdj`-neighbors!
  have hC_all : ∀ v : Fin 10, v ∈ C := by
    have huniv : C.toFinset = Finset.univ :=
      Finset.eq_univ_of_card C.toFinset (by rw [List.toFinset_card_of_nodup hC.2.1, hC10]; simp)
    intro v; exact List.mem_toFinset.mp (huniv.symm ▸ Finset.mem_univ v)
  have hcDeg2 : ∀ v : Fin 10, (Finset.univ.filter (fun w => cAdj v w)).card = 2 := by
    intro v
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hC_all v)
    let iN := (i + 1) % C.length
    let iP := (i + C.length - 1) % C.length
    have hiN : iN < C.length := Nat.mod_lt _ (by omega)
    have hiP : iP < C.length := Nat.mod_lt _ (by omega)
    have hPN : iN ≠ iP := by simp only [iN, iP, hC10]; omega
    have hnext_prev : (iP + 1) % C.length = i := by simp only [iP, hC10]; omega
    have hset : Finset.univ.filter (fun w => cAdj (C[i]'hi) w) = {C[iN]'hiN, C[iP]'hiP} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨j, ⟨hj1, rfl⟩ | ⟨rfl, hj2⟩⟩
        · have hji : j.1 = i := (List.Nodup.getElem_inj_iff hC.2.1).mp hj1
          left; congr 1; simp [iN, hji]
        · have hji : (j.1 + 1) % C.length = i := (List.Nodup.getElem_inj_iff hC.2.1).mp hj2
          have hjP : j.1 = iP := by simp only [iP, hC10] at hji ⊢; omega
          right; congr 1
      · rintro (rfl | rfl)
        · exact ⟨⟨i, hi⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨iP, hiP⟩, Or.inr ⟨rfl, by simp only [hnext_prev]⟩⟩
    rw [hset, Finset.card_pair (fun h => hPN ((List.Nodup.getElem_inj_iff hC.2.1).mp h))]
  -- Define the set of spoke indices `S ⊆ Fin 5`: `a ∈ S` iff the spoke `(a, a + 5)` is used by `C`!
  let outV (a : Fin 5) : Fin 10 := ⟨a.1, Nat.lt_trans a.2 (by decide)⟩
  let inV (a : Fin 5) : Fin 10 := ⟨a.1 + 5, Nat.add_lt_add_right a.2 5⟩
  let S : Finset (Fin 5) := Finset.univ.filter (fun a : Fin 5 => cAdj (outV a) (inV a))
  -- Spoke parity: the number of spoke steps around `C` equals `S.card`, and is EVEN and `≥ 2`!
  let spokeSteps : Finset (Fin C.length) :=
    Finset.univ.filter (fun i : Fin C.length =>
      (C[i.1].1 < 5) ≠ ((C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega))).1 < 5))
  -- Every spoke step crosses `(outV a, inV a)` for a unique `a ∈ S`, so `spokeSteps.card = S.card`!
  have hspoke_card : spokeSteps.card = S.card := by
    -- Bijection `a ∈ S ↦` the unique step `i` traversing `(outV a, inV a)`!
    have hstep_to_a : ∀ i ∈ spokeSteps,
        ∃ a : Fin 5, (C[i.1] = outV a ∧ C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = inV a) ∨
                     (C[i.1] = inV a ∧ C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = outV a) := by
      intro i hi
      have hne := (Finset.mem_filter.mp hi).2
      have hadj := hC.2.2 i
      set u := C[i.1]
      set v := C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega))
      by_cases hu : u.1 < 5
      · have hv : ¬ v.1 < 5 := by tauto
        have hv_eq : v.1 = u.1 + 5 :=
          ((gpAdjBool_outer_inner hu (by omega)).mp ((genPetersen_adj_iff 5 2 u v).mp hadj)).symm
        exact ⟨⟨u.1, hu⟩, Or.inl ⟨Fin.ext rfl, Fin.ext hv_eq⟩⟩
      · have hv : v.1 < 5 := by tauto
        have hu_eq : u.1 = v.1 + 5 :=
          ((gpAdjBool_inner_outer (by omega) hv).mp ((genPetersen_adj_iff 5 2 u v).mp hadj)).symm
        exact ⟨⟨v.1, hv⟩, Or.inr ⟨Fin.ext hu_eq, Fin.ext rfl⟩⟩
    have ha_unique_step : ∀ a ∈ S, ∃! i : Fin C.length,
        (C[i.1] = outV a ∧ C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = inV a) ∨
        (C[i.1] = inV a ∧ C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = outV a) := by
      intro a ha
      obtain ⟨i, hi⟩ := (Finset.mem_filter.mp ha).2
      refine ⟨i, hi, fun j hj => ?_⟩
      rcases hi with ⟨hi1, hi2⟩ | ⟨hi1, hi2⟩ <;> rcases hj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩
      · exact Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp (hj1.trans hi1.symm))
      · have h1 : j.1 = (i.1 + 1) % C.length := (List.Nodup.getElem_inj_iff hC.2.1).mp (hj1.trans hi2.symm)
        have h2 : (j.1 + 1) % C.length = i.1 := (List.Nodup.getElem_inj_iff hC.2.1).mp (hj2.trans hi1.symm)
        have hi_lt : i.1 < 10 := lt_of_lt_of_eq i.2 hC10
        have hj_lt : j.1 < 10 := lt_of_lt_of_eq j.2 hC10
        have h1' : j.1 = (i.1 + 1) % 10 := h1.trans (congrArg ((i.1 + 1) % ·) hC10)
        have h2' : (j.1 + 1) % 10 = i.1 := (congrArg ((j.1 + 1) % ·) hC10).symm.trans h2
        omega
      · have h1 : j.1 = (i.1 + 1) % C.length := (List.Nodup.getElem_inj_iff hC.2.1).mp (hj1.trans hi2.symm)
        have h2 : (j.1 + 1) % C.length = i.1 := (List.Nodup.getElem_inj_iff hC.2.1).mp (hj2.trans hi1.symm)
        have hi_lt : i.1 < 10 := lt_of_lt_of_eq i.2 hC10
        have hj_lt : j.1 < 10 := lt_of_lt_of_eq j.2 hC10
        have h1' : j.1 = (i.1 + 1) % 10 := h1.trans (congrArg ((i.1 + 1) % ·) hC10)
        have h2' : (j.1 + 1) % 10 = i.1 := (congrArg ((j.1 + 1) % ·) hC10).symm.trans h2
        omega
      · exact Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp (hj1.trans hi1.symm))
    symm
    refine Finset.card_bij (fun a ha => Classical.choose (ha_unique_step a ha).exists) ?_ ?_ ?_
    · intro a ha
      have hsp := Classical.choose_spec (ha_unique_step a ha).exists
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hsp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, outV, inV]
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 := Classical.choose_spec (ha_unique_step a₁ ha₁).exists
      have h2 := Classical.choose_spec (ha_unique_step a₂ ha₂).exists
      rw [heq] at h1
      rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases h2 with ⟨hc, hd⟩ | ⟨hc, hd⟩
      · exact Fin.ext (show a₁.1 = a₂.1 from congrArg (Fin.val : Fin 10 → ℕ) (ha.symm.trans hc))
      · have := congrArg Fin.val (ha.symm.trans hc); simp [outV, inV] at this; omega
      · have := congrArg Fin.val (ha.symm.trans hc); simp [outV, inV] at this; omega
      · have := congrArg Fin.val (ha.symm.trans hc); simp [inV] at this; exact Fin.ext (by omega)
    · intro i hi
      obtain ⟨a, ha_eq⟩ := hstep_to_a i hi
      have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, ha_eq⟩
      refine ⟨a, haS, ?_⟩
      exact (ha_unique_step a haS).unique (Classical.choose_spec (ha_unique_step a haS).exists) ha_eq
  -- Parity of `spokeSteps.card`: toggling a boolean around a closed cycle happens an EVEN number of times!
  have hS_even : Even S.card := by
    rw [← hspoke_card]
    let f : ℕ → Bool := fun k => decide ((C[k % C.length]'(Nat.mod_lt _ (by omega))).1 < 5)
    have hpar : ∀ k : ℕ, ((Finset.range k).filter (fun j => f j ≠ f (j + 1))).card % 2 =
        if f 0 = f k then 0 else 1 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.range_add_one, Finset.filter_insert]
        have hk_not : k ∉ (Finset.range k).filter (fun j => f j ≠ f (j + 1)) := by simp
        split_ifs <;> try rw [Finset.card_insert_of_notMem hk_not]
        all_goals (cases h0 : f 0 <;> cases hk : f k <;> cases hk1 : f (k + 1) <;> simp_all <;> omega)
    have h10 := hpar C.length
    have hfwrap : f C.length = f 0 := by
      dsimp only [f]
      have hget : C[C.length % C.length]'(Nat.mod_lt _ (by omega)) = C[0 % C.length]'(Nat.mod_lt _ (by omega)) := by
        congr 1; rw [Nat.mod_self, Nat.zero_mod]
      rw [hget]
    simp only [hfwrap, ↓reduceIte] at h10
    have hcard_eq : spokeSteps.card = ((Finset.range C.length).filter (fun j => f j ≠ f (j + 1))).card := by
      refine Finset.card_bij (fun i _ => i.1) ?_ ?_ ?_
      · intro i hi
        simp only [spokeSteps, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simp only [Finset.mem_filter, Finset.mem_range, f, Nat.mod_eq_of_lt i.2]
        exact ⟨i.2, by simpa [decide_eq_decide] using hi⟩
      · intro _ _ _ _ h; exact Fin.ext h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range, f] at hj
        have hj' : C[j % C.length]'(Nat.mod_lt _ (by omega)) = C[j]'hj.1 := by
          congr 1; exact Nat.mod_eq_of_lt hj.1
        rw [hj'] at hj
        exact ⟨⟨j, hj.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [decide_eq_decide] using hj.2⟩, rfl⟩
    rw [hcard_eq]
    exact Nat.even_iff.mpr h10
  have hS_pos : 0 < S.card := by
    rw [← hspoke_card]
    by_contra h0
    have hemp : spokeSteps = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsame : ∀ k : ℕ, (C[k % C.length]'(Nat.mod_lt _ (by omega))).1 < 5 ↔ (C[0]'(by omega)).1 < 5 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hnot : ⟨k % C.length, Nat.mod_lt _ (by omega)⟩ ∉ spokeSteps := by rw [hemp]; simp
        simp only [spokeSteps, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        have hmod : (k % C.length + 1) % C.length = (k + 1) % C.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hget : C[(k % C.length + 1) % C.length]'(Nat.mod_lt _ (by omega)) =
            C[(k + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by congr 1
        rw [hget] at hnot
        exact (Iff.of_eq hnot.symm).trans ih
    -- Contradicts that `C` contains both `0` (`< 5`) and `5` (`¬ < 5`)!
    obtain ⟨i0, hi0, hC0⟩ := List.getElem_of_mem (hC_all 0)
    obtain ⟨i5, hi5, hC5⟩ := List.getElem_of_mem (hC_all 5)
    have h1 := hsame i0
    have hget0 : C[i0 % C.length]'(Nat.mod_lt _ (by omega)) = 0 := by
      have : C[i0 % C.length]'(Nat.mod_lt _ (by omega)) = C[i0]'hi0 := by congr 1; exact Nat.mod_eq_of_lt hi0
      rw [this, hC0]
    rw [hget0] at h1
    have h2 := hsame i5
    have hget5 : C[i5 % C.length]'(Nat.mod_lt _ (by omega)) = 5 := by
      have : C[i5 % C.length]'(Nat.mod_lt _ (by omega)) = C[i5]'hi5 := by congr 1; exact Nat.mod_eq_of_lt hi5
      rw [this, hC5]
    rw [hget5] at h2
    have : (0 : Fin 10).1 < 5 ↔ (5 : Fin 10).1 < 5 := h1.trans h2.symm
    omega
  have hS_le5 : S.card ≤ 5 := Finset.card_le_univ S
  have hS_24 : S.card = 2 ∨ S.card = 4 := by obtain ⟨m, hm⟩ := hS_even; omega
  -- Outer and inner degree accounting for each `a : Fin 5`!
  -- Each `outV a` has Petersen neighbors `{outV (a+1), outV (a-1), inV a}`:
  -- - if `a ∉ S`, `cAdj (outV a) (inV a)` is FALSE, so BOTH outer edges are in `C`!
  -- - if `a ∈ S`, `cAdj (outV a) (inV a)` is TRUE, so EXACTLY ONE outer edge is in `C`!
  have hout_nbrs : ∀ a : Fin 5,
      Petersen.neighborFinset (outV a) = {outV (a + 1), outV (a - 1), inV a} := by
    intro a; fin_cases a <;> simp only [outV, inV] <;> decide
  have hin_nbrs : ∀ a : Fin 5,
      Petersen.neighborFinset (inV a) = {inV (a + 2), inV (a - 2), outV a} := by
    intro a; fin_cases a <;> simp only [outV, inV] <;> decide
  have hout_notS : ∀ a : Fin 5, a ∉ S →
      cAdj (outV a) (outV (a + 1)) ∧ cAdj (outV a) (outV (a - 1)) := by
    intro a ha
    have hnot : ¬ cAdj (outV a) (inV a) := fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hsub : Finset.univ.filter (fun w => cAdj (outV a) w) ⊆ {outV (a + 1), outV (a - 1)} := by
      intro w hw
      have hcw := (Finset.mem_filter.mp hw).2
      have hmem : w ∈ Petersen.neighborFinset (outV a) := (mem_neighborFinset _ _ _).mpr (hcAdj_pet hcw)
      rw [hout_nbrs a, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hmem with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hcw hnot
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcDeg2]; exact Finset.card_le_two)
    have hm1 : outV (a + 1) ∈ Finset.univ.filter (fun w => cAdj (outV a) w) := by
      rw [heq]; simp
    have hm2 : outV (a - 1) ∈ Finset.univ.filter (fun w => cAdj (outV a) w) := by
      rw [heq]; simp
    exact ⟨(Finset.mem_filter.mp hm1).2, (Finset.mem_filter.mp hm2).2⟩
  have hin_notS : ∀ a : Fin 5, a ∉ S →
      cAdj (inV a) (inV (a + 2)) ∧ cAdj (inV a) (inV (a - 2)) := by
    intro a ha
    have hnot : ¬ cAdj (inV a) (outV a) := fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcAdj_symm h⟩)
    have hsub : Finset.univ.filter (fun w => cAdj (inV a) w) ⊆ {inV (a + 2), inV (a - 2)} := by
      intro w hw
      have hcw := (Finset.mem_filter.mp hw).2
      have hmem : w ∈ Petersen.neighborFinset (inV a) := (mem_neighborFinset _ _ _).mpr (hcAdj_pet hcw)
      rw [hin_nbrs a, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hmem with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hcw hnot
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hcDeg2]; exact Finset.card_le_two)
    have hm1 : inV (a + 2) ∈ Finset.univ.filter (fun w => cAdj (inV a) w) := by
      rw [heq]; simp
    have hm2 : inV (a - 2) ∈ Finset.univ.filter (fun w => cAdj (inV a) w) := by
      rw [heq]; simp
    exact ⟨(Finset.mem_filter.mp hm1).2, (Finset.mem_filter.mp hm2).2⟩
  have hout_inS_not_both : ∀ a : Fin 5, a ∈ S →
      ¬ (cAdj (outV a) (outV (a + 1)) ∧ cAdj (outV a) (outV (a - 1))) := by
    intro a ha ⟨h1, h2⟩
    have hsp : cAdj (outV a) (inV a) := (Finset.mem_filter.mp ha).2
    have hsub : ({outV (a + 1), outV (a - 1), inV a} : Finset (Fin 10)) ⊆
        Finset.univ.filter (fun w => cAdj (outV a) w) := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hw with rfl | rfl | rfl; exact h1; exact h2; exact hsp
    have hcard3 : ({outV (a + 1), outV (a - 1), inV a} : Finset (Fin 10)).card = 3 := by
      rw [← hout_nbrs a]; exact petersen_isCubic (outV a)
    have := Finset.card_le_card hsub
    rw [hcard3, hcDeg2] at this; omega
  have hin_inS_not_both : ∀ a : Fin 5, a ∈ S →
      ¬ (cAdj (inV a) (inV (a + 2)) ∧ cAdj (inV a) (inV (a - 2))) := by
    intro a ha ⟨h1, h2⟩
    have hsp : cAdj (inV a) (outV a) := hcAdj_symm (Finset.mem_filter.mp ha).2
    have hsub : ({inV (a + 2), inV (a - 2), outV a} : Finset (Fin 10)) ⊆
        Finset.univ.filter (fun w => cAdj (inV a) w) := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hw with rfl | rfl | rfl; exact h1; exact h2; exact hsp
    have hcard3 : ({inV (a + 2), inV (a - 2), outV a} : Finset (Fin 10)).card = 3 := by
      rw [← hin_nbrs a]; exact petersen_isCubic (inV a)
    have := Finset.card_le_card hsub
    rw [hcard3, hcDeg2] at this; omega
  have hout_inS_or : ∀ a : Fin 5, a ∈ S →
      cAdj (outV a) (outV (a + 1)) ∨ cAdj (outV a) (outV (a - 1)) := by
    intro a ha
    by_contra hno; push Not at hno
    have hsub : Finset.univ.filter (fun w => cAdj (outV a) w) ⊆ {inV a} := by
      intro w hw; have hcw := (Finset.mem_filter.mp hw).2
      have hmem := (mem_neighborFinset _ _ _).mpr (hcAdj_pet hcw)
      rw [hout_nbrs a, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact absurd hcw hno.1
      · exact absurd hcw hno.2
      · simp
    have := Finset.card_le_card hsub; rw [hcDeg2] at this; simp at this
  have hin_inS_or : ∀ a : Fin 5, a ∈ S →
      cAdj (inV a) (inV (a + 2)) ∨ cAdj (inV a) (inV (a - 2)) := by
    intro a ha
    by_contra hno; push Not at hno
    have hsub : Finset.univ.filter (fun w => cAdj (inV a) w) ⊆ {outV a} := by
      intro w hw; have hcw := (Finset.mem_filter.mp hw).2
      have hmem := (mem_neighborFinset _ _ _).mpr (hcAdj_pet hcw)
      rw [hin_nbrs a, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact absurd hcw hno.1
      · exact absurd hcw hno.2
      · simp
    have := Finset.card_le_card hsub; rw [hcDeg2] at this; simp at this
  -- Now finish BOTH cases `S.card = 2` and `S.card = 4`!
  rcases hS_24 with hS2 | hS4
  · -- Case `|S| = 2`: say `S = {a, b}` (`a ≠ b`).
    obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hS2
    -- Any `x ∈ S` whose TWO outer neighbors are BOTH outside `S` would have BOTH outer edges in `C`,
    -- contradicting `hout_inS_not_both`! Thus `a` must be adjacent to `b` on the outer `5`-cycle!
    have ha_out : b = a + 1 ∨ b = a - 1 := by
      by_contra hno; push Not at hno
      have ha1 : a + 1 ∉ S := by
        rw [hSab]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(by fin_cases a <;> decide), Ne.symm hno.1⟩
      have ha2 : a - 1 ∉ S := by
        rw [hSab]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(by fin_cases a <;> decide), Ne.symm hno.2⟩
      have h1 : cAdj (outV a) (outV (a + 1)) := by
        have := (hout_notS (a + 1) ha1).2
        have heq : a + 1 - 1 = a := by fin_cases a <;> decide
        rw [heq] at this; exact hcAdj_symm this
      have h2 : cAdj (outV a) (outV (a - 1)) := by
        have := (hout_notS (a - 1) ha2).1
        have heq : a - 1 + 1 = a := by fin_cases a <;> decide
        rw [heq] at this; exact hcAdj_symm this
      exact hout_inS_not_both a (by rw [hSab]; simp) ⟨h1, h2⟩
    -- Symmetrically, `a` must ALSO be adjacent to `b` on the inner `5`-star (`b = a + 2 ∨ b = a - 2`)!
    have ha_in : b = a + 2 ∨ b = a - 2 := by
      by_contra hno; push Not at hno
      have ha1 : a + 2 ∉ S := by
        rw [hSab]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(by fin_cases a <;> decide), Ne.symm hno.1⟩
      have ha2 : a - 2 ∉ S := by
        rw [hSab]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(by fin_cases a <;> decide), Ne.symm hno.2⟩
      have h1 : cAdj (inV a) (inV (a + 2)) := by
        have := (hin_notS (a + 2) ha1).2
        have heq : a + 2 - 2 = a := by fin_cases a <;> decide
        rw [heq] at this; exact hcAdj_symm this
      have h2 : cAdj (inV a) (inV (a - 2)) := by
        have := (hin_notS (a - 2) ha2).1
        have heq : a - 2 + 2 = a := by fin_cases a <;> decide
        rw [heq] at this; exact hcAdj_symm this
      exact hin_inS_not_both a (by rw [hSab]; simp) ⟨h1, h2⟩
    -- Impossible on `Fin 5`!
    have hfin5 : ∀ x y : Fin 5, (y = x + 1 ∨ y = x - 1) → (y = x + 2 ∨ y = x - 2) → False := by decide
    exact hfin5 a b ha_out ha_in
  · -- Case `|S| = 4`: unique `u ∉ S`!
    have hcompl1 : (Finset.univ \ S).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hS4]; decide
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcompl1
    have hu_notS : u ∉ S := by
      have : u ∈ Finset.univ \ S := hu_eq ▸ Finset.mem_singleton_self u
      exact (Finset.mem_sdiff.mp this).2
    have hmem_S_of_ne : ∀ a : Fin 5, a ≠ u → a ∈ S := by
      intro a hne
      by_contra hnot
      have : a ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩
      rw [hu_eq, Finset.mem_singleton] at this
      exact hne this
    -- All four other indices are in `S`:
    have hu1S : u + 1 ∈ S := hmem_S_of_ne (u + 1) (by fin_cases u <;> decide)
    have hum1S : u - 1 ∈ S := hmem_S_of_ne (u - 1) (by fin_cases u <;> decide)
    have hu2S : u + 2 ∈ S := hmem_S_of_ne (u + 2) (by fin_cases u <;> decide)
    have hum2S : u - 2 ∈ S := hmem_S_of_ne (u - 2) (by fin_cases u <;> decide)
    -- The `5`-vertex set `K := {outV u, outV (u+1), outV (u-1), inV (u+1), inV (u-1)}` is CLOSED
    -- under `cAdj`!
    let K : Finset (Fin 10) := {outV u, outV (u + 1), outV (u - 1), inV (u + 1), inV (u - 1)}
    -- 1. `outV u` has `cAdj`-neighbors `{outV (u+1), outV (u-1)} ⊆ K`.
    obtain ⟨hu_o1, hu_om1⟩ := hout_notS u hu_notS
    -- 2. `inV u` has `cAdj`-neighbors `{inV (u+2), inV (u-2)}`, so `inV (u+2)` does NOT connect to `inV (u-1)` (its other inner neighbor is `inV (u+4) = inV (u-1)`)!
    obtain ⟨hu_i2, hu_im2⟩ := hin_notS u hu_notS
    have h_not_u1_u2 : ¬ cAdj (outV (u + 1)) (outV (u + 2)) := by
      intro h
      have hprev : cAdj (outV (u + 1)) (outV (u + 1 - 1)) := by
        have heq : u + 1 - 1 = u := by fin_cases u <;> decide
        rw [heq]; exact hcAdj_symm hu_o1
      have heq2 : u + 1 + 1 = u + 2 := by fin_cases u <;> decide
      exact hout_inS_not_both (u + 1) hu1S ⟨heq2 ▸ h, hprev⟩
    have h_not_um1_um2 : ¬ cAdj (outV (u - 1)) (outV (u - 2)) := by
      intro h
      have hnext : cAdj (outV (u - 1)) (outV (u - 1 + 1)) := by
        have heq : u - 1 + 1 = u := by fin_cases u <;> decide
        rw [heq]; exact hcAdj_symm hu_om1
      have heq2 : u - 1 - 1 = u - 2 := by fin_cases u <;> decide
      exact hout_inS_not_both (u - 1) hum1S ⟨hnext, heq2 ▸ h⟩
    have h_not_in_u1_um2 : ¬ cAdj (inV (u + 1)) (inV (u - 2)) := by
      intro h
      have hother : cAdj (inV (u - 2)) (inV (u - 2 + 2)) := by
        have heq : u - 2 + 2 = u := by fin_cases u <;> decide
        rw [heq]; exact hcAdj_symm hu_im2
      have heq3 : u - 2 - 2 = u + 1 := by fin_cases u <;> decide
      exact hin_inS_not_both (u - 2) hum2S ⟨hother, heq3 ▸ hcAdj_symm h⟩
    have h_not_in_um1_u2 : ¬ cAdj (inV (u - 1)) (inV (u + 2)) := by
      intro h
      have hother : cAdj (inV (u + 2)) (inV (u + 2 - 2)) := by
        have heq : u + 2 - 2 = u := by fin_cases u <;> decide
        rw [heq]; exact hcAdj_symm hu_i2
      have heq3 : u + 2 + 2 = u - 1 := by fin_cases u <;> decide
      exact hin_inS_not_both (u + 2) hu2S ⟨heq3 ▸ hcAdj_symm h, hother⟩
    have hK_closed : ∀ x ∈ K, ∀ y : Fin 10, cAdj x y → y ∈ K := by
      intro x hx y hxy
      have hpet : y ∈ Petersen.neighborFinset x := (mem_neighborFinset _ _ _).mpr (hcAdj_pet hxy)
      simp only [K, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · rw [hout_nbrs u, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hpet
        rcases hpet with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hxy⟩) hu_notS
      · rw [hout_nbrs (u + 1), Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hpet
        rcases hpet with rfl | rfl | rfl
        · have heq : u + 1 + 1 = u + 2 := by fin_cases u <;> decide
          exact absurd (heq ▸ hxy) h_not_u1_u2
        · have heq : u + 1 - 1 = u := by fin_cases u <;> decide
          exact Or.inl (by rw [heq])
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · rw [hout_nbrs (u - 1), Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hpet
        rcases hpet with rfl | rfl | rfl
        · have heq : u - 1 + 1 = u := by fin_cases u <;> decide
          exact Or.inl (by rw [heq])
        · have heq : u - 1 - 1 = u - 2 := by fin_cases u <;> decide
          exact absurd (heq ▸ hxy) h_not_um1_um2
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · rw [hin_nbrs (u + 1), Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hpet
        rcases hpet with rfl | rfl | rfl
        · have heq : u + 1 + 2 = u - 2 := by fin_cases u <;> decide
          exact absurd (heq ▸ hxy) h_not_in_u1_um2
        · have heq : u + 1 - 2 = u - 1 := by fin_cases u <;> decide
          exact Or.inr (Or.inr (Or.inr (Or.inr (by rw [heq]))))
        · exact Or.inr (Or.inl rfl)
      · rw [hin_nbrs (u - 1), Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hpet
        rcases hpet with rfl | rfl | rfl
        · have heq : u - 1 + 2 = u + 1 := by fin_cases u <;> decide
          exact Or.inr (Or.inr (Or.inr (Or.inl (by rw [heq]))))
        · have heq : u - 1 - 2 = u + 2 := by fin_cases u <;> decide
          exact absurd (heq ▸ hxy) h_not_in_um1_u2
        · exact Or.inr (Or.inr (Or.inl rfl))
    -- By induction along `C`, EVERY vertex of `C` lies in `K` (since `outV u ∈ C` and `outV u ∈ K`)!
    obtain ⟨i0, hi0, hCi0⟩ := List.getElem_of_mem (hC_all (outV u))
    have hall_in_K : ∀ k : ℕ, C[(i0 + k) % C.length]'(Nat.mod_lt _ (by omega)) ∈ K := by
      intro k
      induction k with
      | zero =>
        simp only [Nat.add_zero, Nat.mod_eq_of_lt hi0, hCi0]
        simp [K]
      | succ k ih =>
        let idx : Fin C.length := ⟨(i0 + k) % C.length, Nat.mod_lt _ (by omega)⟩
        have hstep : cAdj C[idx.1] (C[(idx.1 + 1) % C.length]'(Nat.mod_lt _ (by omega))) :=
          ⟨idx, Or.inl ⟨rfl, rfl⟩⟩
        have hmod : (idx.1 + 1) % C.length = (i0 + (k + 1)) % C.length := by
          change ((i0 + k) % C.length + 1) % C.length = (i0 + (k + 1)) % C.length
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1
        exact hK_closed _ ih _ (by simpa [hmod] using hstep)
    have huniv_sub : (Finset.univ : Finset (Fin 10)) ⊆ K := by
      intro v _
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hC_all v)
      have hmem := hall_in_K (j + C.length - i0)
      have hmod : (i0 + (j + C.length - i0)) % C.length = j := by
        have : i0 + (j + C.length - i0) = j + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      simpa [hmod] using hmem
    have hcard_le : 10 ≤ K.card := by simpa using Finset.card_le_card huniv_sub
    have hK_le5 : K.card ≤ 5 := by
      calc K.card ≤ ({outV (u + 1), outV (u - 1), inV (u + 1), inV (u - 1)} : Finset (Fin 10)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({outV (u - 1), inV (u + 1), inV (u - 1)} : Finset (Fin 10)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ ({inV (u + 1), inV (u - 1)} : Finset (Fin 10)).card + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
        _ ≤ 2 + 1 + 1 + 1 := by have := Finset.card_le_two (a := inV (u + 1)) (b := inV (u - 1)); omega
        _ = 5 := rfl
    omega

/-- Exact circumference of the Petersen graph: `c(Petersen) = 9`. -/
theorem petersen_circumference_eq_nine : circumference Petersen = 9 := by
  have hge9 : 9 ≤ circumference Petersen := by
    have hcyc : HasCycleOfLength Petersen 9 := ⟨[0, 1, 2, 3, 4, 9, 6, 8, 5], by decide, rfl⟩
    exact hcyc.le_circumference
  have hle10 : circumference Petersen ≤ 10 := by simpa using circumference_le_card Petersen
  have hne10 : circumference Petersen ≠ 10 := by
    intro h
    exact petersen_not_hamiltonian ((isHamiltonian_iff_circumference_eq_card (by decide)).mpr h)
  omega

/-- Exact longest path order of the Petersen graph: `lp_V(Petersen) = 10` (traceable!). -/
theorem petersen_longestPathOrder_eq_ten : longestPathOrder Petersen = 10 := by
  apply le_antisymm (by simpa using longestPathOrder_le_card Petersen)
  have hpath : HasPathOfLength Petersen 10 := ⟨[0, 1, 2, 3, 4, 9, 6, 8, 5, 7], by decide, rfl⟩
  exact hpath.le_longestPathOrder

/-- **Theorem 2A Corollary on Truncated Petersen (`T(Petersen)` on `30` vertices):**
Exact circumference `c(T(Petersen)) = 27`, non-Hamiltonian, and traceable (`lp_V = 30`)! -/
theorem truncPetersen_invariants :
    Fintype.card Petersen.Dart = 30 ∧
    circumference (TriangleTruncation Petersen) = 27 ∧
    ¬ IsHamiltonian (TriangleTruncation Petersen) ∧
    longestPathOrder (TriangleTruncation Petersen) = 30 ∧
    IsTraceable (TriangleTruncation Petersen) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [card_dart_of_isKRegular petersen_isCubic]; decide
  · rw [cubic_truncation_circumference_eq_three_mul petersen_isCubic, petersen_circumference_eq_nine]
  · rw [cubic_truncation_isHamiltonian_iff petersen_isCubic]; exact petersen_not_hamiltonian
  · rw [cubic_truncation_longestPathOrder_eq_three_mul petersen_isCubic, petersen_longestPathOrder_eq_ten]
  · rw [cubic_truncation_isTraceable_iff petersen_isCubic, isTraceable_iff_longestPathOrder_eq_card,
      petersen_longestPathOrder_eq_ten]; decide

end PetersenGraph

/-! ## Section 3: Non-Cayley Group-Theoretic Obstructions (`Theorem 2C(1)`) -/

section NonCayleyObstructions

/-- Every nontrivial involution in `S_5` fixes at least one `2`-element subset of `Fin 5`
(hence `Aut(Petersen) ≅ S_5` contains zero fixed-point-free involutions on `10` vertices). -/
theorem s5_involution_fixes_pair (σ : Equiv.Perm (Fin 5)) (hsq : σ * σ = 1) (hne : σ ≠ 1) :
    ∃ s : Finset (Fin 5), s.card = 2 ∧ s.image σ = s := by
  have hmoved : ∃ a : Fin 5, σ a ≠ a := by
    by_contra hall; push Not at hall
    exact hne (Equiv.ext hall)
  obtain ⟨a, ha⟩ := hmoved
  refine ⟨{a, σ a}, Finset.card_pair ha.symm, ?_⟩
  have hσ2 : σ (σ a) = a := by
    have := congrArg (fun f : Equiv.Perm (Fin 5) => f a) hsq
    simpa using this
  ext x
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨y, rfl | rfl, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl hσ2
  · rintro (hx | hx)
    · exact ⟨σ a, Or.inr rfl, hσ2.trans hx.symm⟩
    · exact ⟨a, Or.inl rfl, hx.symm⟩

/-- **Theorem 2C(1a) (Petersen Non-Cayley Obstruction):**
No subgroup `R ≤ S_5` of order `10` can act freely on the `10` `2`-element subsets of `Fin 5`! -/
theorem s5_no_regular_subgroup_order_10 (R : Subgroup (Equiv.Perm (Fin 5)))
    (hcard : Nat.card R = 10) :
    ¬ (∀ σ ∈ R, σ ≠ 1 → ∀ s : Finset (Fin 5), s.card = 2 → s.image σ ≠ s) := by
  intro hfree
  -- By Cauchy's theorem, `R` has an element of prime order `2`!
  classical
  have hdvd : 2 ∣ Fintype.card R := by rw [← Nat.card_eq_fintype_card, hcard]; decide
  obtain ⟨⟨σ, hσR⟩, hord⟩ := exists_prime_orderOf_dvd_card 2 hdvd
  have hσ_ne : σ ≠ 1 := by
    intro h1
    have : (⟨σ, hσR⟩ : R) = 1 := Subtype.ext h1
    rw [this, orderOf_one] at hord; omega
  have hσ_sq : σ * σ = 1 := by
    have h2 : (⟨σ, hσR⟩ : R) ^ 2 = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
    have := congrArg Subtype.val h2
    simpa [sq] using this
  obtain ⟨s, hs2, hfix⟩ := s5_involution_fixes_pair σ hσ_sq hσ_ne
  exact hfree σ hσR hσ_ne s hs2 hfix

/-- **Theorem 2C(1b) (Truncated Petersen Non-Cayley Obstruction):**
`S_5` (`Equiv.Perm (Fin 5)`) contains ZERO subgroups of order `30`! -/
theorem s5_no_subgroup_order_30 (R : Subgroup (Equiv.Perm (Fin 5))) :
    Nat.card R ≠ 30 := by
  classical
  intro hcard
  -- `R` has index `4` in `S_5`: let `S_5` act by left multiplication on the `4`-element coset space `S_5 / R`!
  have hS5 : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  have hidx : R.index = 4 := by
    have hlag := R.index_mul_card
    rw [hS5, hcard] at hlag
    omega
  -- The action homomorphism `φ : S_5 →* Equiv.Perm (S_5 ⧸ R)` has kernel `K := φ.ker ≤ R`!
  let φ : Equiv.Perm (Fin 5) →* Equiv.Perm (Equiv.Perm (Fin 5) ⧸ R) :=
    MulAction.toPermHom (Equiv.Perm (Fin 5)) (Equiv.Perm (Fin 5) ⧸ R)
  have hker_le : φ.ker ≤ R := by
    intro g hg
    let q1 : Equiv.Perm (Fin 5) ⧸ R := QuotientGroup.mk 1
    have hact : g • q1 = q1 := by
      have := congrArg (fun f : Equiv.Perm (Equiv.Perm (Fin 5) ⧸ R) => f q1) hg
      simpa [φ] using this
    change QuotientGroup.mk (g * 1) = QuotientGroup.mk 1 at hact
    rw [mul_one, QuotientGroup.eq] at hact
    simpa using hact
  -- `|φ.ker| ≤ |R| = 30`, while `|S_5 / φ.ker| = |φ.range| ≤ |S_4| = 24`, forcing `5 ≤ |φ.ker| ≤ 30`!
  have hker_le30 : Nat.card φ.ker ≤ 30 := by
    rw [← hcard]
    exact Subgroup.card_le_of_le hker_le
  have hrange_le24 : Nat.card φ.range ≤ 24 := by
    have hq_card : Nat.card (Equiv.Perm (Fin 5) ⧸ R) = 4 := by
      rw [← hidx]; exact rfl
    have hperm4 : Nat.card (Equiv.Perm (Equiv.Perm (Fin 5) ⧸ R)) = 24 := by
      let _ : Fintype (Equiv.Perm (Fin 5) ⧸ R) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_perm]
      rw [Nat.card_eq_fintype_card] at hq_card
      rw [hq_card]; decide
    have hle := Subgroup.card_le_card_group φ.range
    omega
  have hker_ge5 : 5 ≤ Nat.card φ.ker := by
    have hmul : Nat.card φ.range * Nat.card φ.ker = 120 := by
      rw [← hS5]
      have h1 := φ.ker.index_mul_card
      have h2 : Nat.card φ.range = φ.ker.index := by
        rw [Subgroup.index_eq_card]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).symm
      rw [h2]; exact h1
    nlinarith
  -- Intersect normal `φ.ker` with the simple group `A_5 = alternatingGroup (Fin 5)` (order `60`)!
  let K_alt : Subgroup (alternatingGroup (Fin 5)) := φ.ker.comap (alternatingGroup (Fin 5)).subtype
  have hK_norm : K_alt.Normal :=
    { conj_mem := fun n hn g => by
        change g.1 * n.1 * g.1⁻¹ ∈ φ.ker
        exact φ.normal_ker.conj_mem n.1 hn g.1 }
  have : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin])
  rcases hK_norm.eq_bot_or_eq_top with hbot | htop
  · -- If `φ.ker ∩ A_5 = {1}`, then `φ.ker` embeds injectively into `ℤˣ` (via `Equiv.Perm.sign`), so `|φ.ker| ≤ 2 < 5`!
    have hinj : Function.Injective (fun x : φ.ker => Equiv.Perm.sign x.1) := by
      intro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ hsign
      apply Subtype.ext
      have hmul_ker : g₁⁻¹ * g₂ ∈ φ.ker := φ.ker.mul_mem (φ.ker.inv_mem hg₁) hg₂
      have hmul_alt : g₁⁻¹ * g₂ ∈ alternatingGroup (Fin 5) := by
        rw [Equiv.Perm.mem_alternatingGroup]
        have hs : Equiv.Perm.sign g₁ = Equiv.Perm.sign g₂ := hsign
        simp [map_mul, map_inv, hs]
      have hmem_K : (⟨g₁⁻¹ * g₂, hmul_alt⟩ : alternatingGroup (Fin 5)) ∈ K_alt := hmul_ker
      rw [hbot, Subgroup.mem_bot] at hmem_K
      have heq1 : g₁⁻¹ * g₂ = 1 := congrArg Subtype.val hmem_K
      exact eq_of_inv_mul_eq_one heq1
    have hle2 : Nat.card φ.ker ≤ Nat.card ℤˣ := Nat.card_le_card_of_injective _ hinj
    have hcardZ : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
    omega
  · -- If `A_5 ≤ φ.ker`, then `60 = |A_5| ≤ |φ.ker| ≤ 30`, contradiction!
    have hA5_le : alternatingGroup (Fin 5) ≤ φ.ker := by
      intro g hg
      have : (⟨g, hg⟩ : alternatingGroup (Fin 5)) ∈ K_alt := htop.symm ▸ Subgroup.mem_top _
      exact this
    have hcardA5 : Nat.card (alternatingGroup (Fin 5)) = 60 := by
      rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; decide
    have h60_le : 60 ≤ Nat.card φ.ker := by
      rw [← hcardA5]; exact Subgroup.card_le_of_le hA5_le
    omega

/-- **Theorem 2C(1c) (Coxeter & Truncated Coxeter Sylow-`7` Obstruction in `PGL_2(7)`):**
In ANY finite group `G` of order `336` whose Sylow-`7` subgroup `P` has normalizer of order `42`
(specifically `PGL_2(7) ≅ Aut(Coxeter) ≅ Aut(T(Coxeter))`), `G` contains ZERO subgroups of order
`28` and ZERO subgroups of order `84`! -/
theorem group336_no_subgroup_order_28_or_84 {G : Type*} [Group G] [Fintype G]
    (hG : Fintype.card G = 336)
    (hnorm : ∀ P : Sylow 7 G, Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) = 42)
    (R : Subgroup G) :
    Nat.card R ≠ 28 ∧ Nat.card R ≠ 84 := by
  classical
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hno : ∀ m : ℕ, (m = 28 ∨ m = 84) → Nat.card R = m → False := by
    intro m hm hR
    -- Let `Q` be a Sylow `7`-subgroup of `R` (order `7`, since `7 ∣ m` and `7^2 ∤ m`).
    obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 7 R))
    have hQ_card : Nat.card Q = 7 := by
      have h1 := Q.card_eq_multiplicity
      rw [h1, hR]
      rcases hm with rfl | rfl
      · have hfac : Nat.factorization 28 7 = 1 := by
          rw [Nat.factorization_def _ (by decide)]
          have h28 : (28 : ℕ) = 7 ^ 1 * 4 := by norm_num
          rw [h28, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
            padicValNat.eq_zero_of_not_dvd (by norm_num)]
        rw [hfac, pow_one]
      · have hfac : Nat.factorization 84 7 = 1 := by
          rw [Nat.factorization_def _ (by decide)]
          have h84 : (84 : ℕ) = 7 ^ 1 * 12 := by norm_num
          rw [h84, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
            padicValNat.eq_zero_of_not_dvd (by norm_num)]
        rw [hfac, pow_one]
    -- By Sylow's third theorem in `R`, `n_7(R) ≡ 1 [MOD 7]` and `n_7(R) ∣ m / 7 ∈ {4, 12}` ⇒ `n_7(R) = 1`!
    have hn7_mod : Nat.card (Sylow 7 R) ≡ 1 [MOD 7] := by
      simpa [Nat.card_eq_fintype_card] using card_sylow_modEq_one 7 R
    have hn7_dvd : Nat.card (Sylow 7 R) ∣ (Nat.card R / 7) := by
      have h1 : Nat.card (Sylow 7 R) ∣ Q.toSubgroup.index := Sylow.card_dvd_index Q
      have h2 := Q.toSubgroup.index_mul_card
      rw [hQ_card] at h2
      have hidx_eq : Q.toSubgroup.index = Nat.card R / 7 := by omega
      rwa [← hidx_eq]
    have hn7_pos : 0 < Nat.card (Sylow 7 R) := Nat.card_pos
    have hn7_le : Nat.card (Sylow 7 R) ≤ 12 := by
      have hdiv_le : Nat.card R / 7 ≤ 12 := by rcases hm with rfl | rfl <;> omega
      exact (Nat.le_of_dvd (by rcases hm with rfl | rfl <;> omega) hn7_dvd).trans hdiv_le
    have hn7_eq1 : Nat.card (Sylow 7 R) = 1 := by
      rw [Nat.ModEq] at hn7_mod
      have : Nat.card (Sylow 7 R) = 1 ∨ Nat.card (Sylow 7 R) = 8 := by omega
      rcases this with h1 | h8
      · exact h1
      · rw [h8, hR] at hn7_dvd
        rcases hm with rfl | rfl <;> norm_num at hn7_dvd
    -- Since `n_7(R) = 1`, `Q` is NORMAL in `R`!
    have hQ_subsingleton : Subsingleton (Sylow 7 R) :=
      Finite.card_le_one_iff_subsingleton.mp hn7_eq1.le
    have hQ_norm_R : Q.toSubgroup.Normal := Sylow.normal_of_subsingleton Q
    -- Push `Q` forward to a subgroup `P₀ := Q.toSubgroup.map R.subtype` of `G` of order `7`,
    -- which is a Sylow `7`-subgroup of `G` (since `336 = 48 * 7`, `7^2 ∤ 336`)!
    let P₀ : Subgroup G := Q.toSubgroup.map R.subtype
    have hP₀_card : Nat.card P₀ = 7 := by
      rw [← hQ_card]
      exact Nat.card_congr (Subgroup.equivMapOfInjective Q.toSubgroup R.subtype Subtype.val_injective).symm
    have hP₀_isP : IsPGroup 7 P₀ := IsPGroup.of_card (by rw [hP₀_card]; exact (pow_one 7).symm)
    obtain ⟨P, hP₀_le_P⟩ := hP₀_isP.exists_le_sylow
    have hP_card : Nat.card P = 7 := by
      have h1 := P.card_eq_multiplicity
      rw [h1, Nat.card_eq_fintype_card, hG]
      have hfac : Nat.factorization 336 7 = 1 := by
        rw [Nat.factorization_def _ (by decide)]
        have h336 : (336 : ℕ) = 7 ^ 1 * 48 := by norm_num
        rw [h336, padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
          padicValNat.eq_zero_of_not_dvd (by norm_num)]
      rw [hfac, pow_one]
    have hP₀_eq_P : P₀ = (P : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge hP₀_le_P (by rw [hP₀_card, hP_card])
    -- Since `Q` is normal in `R`, `R ≤ Subgroup.normalizer P₀ = Subgroup.normalizer P`!
    have hR_le_norm : R ≤ Subgroup.normalizer ((P : Subgroup G) : Set G) := by
      rw [← hP₀_eq_P]
      intro r hr
      rw [Subgroup.mem_normalizer_iff]
      intro x
      simp only [P₀, Subgroup.mem_map, Subgroup.coe_subtype]
      constructor
      · rintro ⟨q, hq, rfl⟩
        have hconj : ⟨r, hr⟩ * q * ⟨r, hr⟩⁻¹ ∈ Q.toSubgroup := hQ_norm_R.conj_mem q hq ⟨r, hr⟩
        exact ⟨⟨r, hr⟩ * q * ⟨r, hr⟩⁻¹, hconj, rfl⟩
      · intro h
        obtain ⟨q, hq, hqe⟩ := h
        have hconj : ⟨r, hr⟩⁻¹ * q * ⟨r, hr⟩ ∈ Q.toSubgroup := by
          have := hQ_norm_R.conj_mem q hq ⟨r, hr⟩⁻¹
          simpa using this
        refine ⟨⟨r, hr⟩⁻¹ * q * ⟨r, hr⟩, hconj, ?_⟩
        change r⁻¹ * q.1 * r = x
        rw [hqe]; group
    -- By Lagrange, `Nat.card R ∣ Nat.card (Subgroup.normalizer P) = 42`, contradicting `28 ∤ 42` and `84 ∤ 42`!
    have hdvd42 : Nat.card R ∣ 42 := by
      rw [← hnorm P]
      exact Subgroup.card_dvd_of_le hR_le_norm
    rw [hR] at hdvd42
    rcases hm with rfl | rfl <;> norm_num at hdvd42
  exact ⟨hno 28 (Or.inl rfl), hno 84 (Or.inr rfl)⟩

end NonCayleyObstructions

/-! ## Section 4: Line Graph of Petersen (`LinePetersen : SimpleGraph (Fin 15)`) -/

section LinePetersenGraph

theorem lpAdjBool_symm (i j : Fin 15) : lpAdjBool i j = lpAdjBool j i := by
  decide +revert

theorem lpAdjBool_irrefl (i : Fin 15) : lpAdjBool i i = false := by
  simp [lpAdjBool]

theorem linePetersen_adj_iff (i j : Fin 15) :
    LinePetersen.Adj i j ↔ lpAdjBool i j = true := by
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rwa [lpAdjBool_symm] at h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    simp [lpAdjBool_irrefl] at h

theorem linePetersen_isKRegular_four : IsKRegular LinePetersen 4 := by
  decide

/-- A family of `15` automorphisms of `LinePetersen`, one sending `0` to each vertex.
Composing the inverse of the map for `u` with the map for `v` sends `u` to `v`. -/
def lpAutFn (i : Fin 15) (v : Fin 15) : Fin 15 :=
  match i.1 with
  | 0 => v
  | 1 => ![1, 0, 2, 7, 9, 5, 8, 3, 6, 4, 11, 10, 14, 13, 12] v
  | 2 => ![2, 0, 1, 10, 11, 6, 14, 3, 5, 4, 9, 7, 8, 12, 13] v
  | 3 => ![3, 0, 4, 5, 6, 7, 8, 1, 9, 2, 12, 13, 14, 10, 11] v
  | 4 => ![4, 0, 3, 12, 13, 11, 8, 2, 10, 1, 5, 6, 14, 9, 7] v
  | 5 => ![5, 3, 6, 7, 8, 1, 9, 0, 2, 4, 14, 10, 11, 12, 13] v
  | 6 => ![6, 3, 5, 10, 14, 2, 11, 0, 1, 4, 8, 7, 9, 13, 12] v
  | 7 => ![7, 1, 9, 5, 8, 3, 6, 0, 4, 2, 14, 13, 12, 11, 10] v
  | 8 => ![8, 5, 7, 11, 12, 10, 2, 6, 14, 3, 1, 9, 13, 4, 0] v
  | 9 => ![9, 1, 7, 13, 14, 4, 12, 0, 3, 2, 8, 5, 6, 10, 11] v
  | 10 => ![10, 2, 11, 6, 14, 3, 5, 0, 4, 1, 8, 12, 13, 9, 7] v
  | 11 => ![11, 2, 10, 8, 12, 7, 5, 1, 9, 0, 6, 14, 13, 4, 3] v
  | 12 => ![12, 4, 13, 8, 11, 5, 7, 3, 6, 0, 9, 14, 10, 2, 1] v
  | 13 => ![13, 4, 12, 9, 14, 1, 7, 0, 2, 3, 8, 11, 10, 6, 5] v
  | _ => ![14, 6, 10, 9, 13, 7, 1, 5, 8, 3, 2, 11, 12, 4, 0] v

theorem lpAutFn_inj (i : Fin 15) : Function.Injective (lpAutFn i) := by
  decide +revert

theorem lpAutFn_adj (i : Fin 15) :
    ∀ u v : Fin 15, lpAdjBool (lpAutFn i u) (lpAutFn i v) = lpAdjBool u v := by
  decide +revert

theorem lpAutFn_zero (i : Fin 15) : lpAutFn i 0 = i := by
  decide +revert

noncomputable def lpAut (i : Fin 15) : LinePetersen ≃g LinePetersen :=
  ⟨Equiv.ofBijective (lpAutFn i) (Finite.injective_iff_bijective.mp (lpAutFn_inj i)),
    by
      intro u v
      rw [linePetersen_adj_iff, linePetersen_adj_iff]
      change lpAdjBool (lpAutFn i u) (lpAutFn i v) = true ↔ lpAdjBool u v = true
      rw [lpAutFn_adj]⟩

theorem linePetersen_isVertexTransitive : IsVertexTransitive LinePetersen := by
  intro u v
  refine ⟨(lpAut u).symm.trans (lpAut v), ?_⟩
  simp only [RelIso.trans_apply]
  have h1 : (lpAut u).symm u = 0 := by
    apply (lpAut u).injective
    simp only [RelIso.apply_symm_apply]
    exact (lpAutFn_zero u).symm
  rw [h1]
  exact lpAutFn_zero v

/-- Explicit Hamiltonian `15`-cycle in `LinePetersen`. -/
def lpHamCycle : List (Fin 15) :=
  [0, 1, 2, 10, 11, 8, 7, 5, 3, 6, 14, 9, 13, 12, 4]

theorem linePetersen_isHamiltonian : IsHamiltonian LinePetersen :=
  ⟨lpHamCycle, by decide, rfl⟩

theorem linePetersen_circumference_eq_15 : circumference LinePetersen = 15 :=
  (isHamiltonian_iff_circumference_eq_card (by decide)).mp linePetersen_isHamiltonian

theorem linePetersen_connected : LinePetersen.Connected := by
  have hP : IsSimplePath LinePetersen lpHamCycle := by decide
  obtain ⟨w, _, hw⟩ := hP.exists_walk_isPath
  have hall : ∀ v : Fin 15, v ∈ lpHamCycle := by decide
  refine ⟨fun u v => ?_⟩
  exact ⟨(w.takeUntil u (hw.symm ▸ hall u)).reverse.append (w.takeUntil v (hw.symm ▸ hall v))⟩

/-- Explicit Hamiltonian path witnesses `0 → u` for every nonzero `u : Fin 15` in `LinePetersen`. -/
def lpHamPathFromZero (u : Fin 15) : List (Fin 15) :=
  match u.1 with
  | 1 => [0, 2, 10, 6, 3, 5, 7, 8, 11, 12, 4, 13, 14, 9, 1]
  | 2 => [0, 1, 7, 5, 3, 6, 10, 14, 9, 13, 4, 12, 8, 11, 2]
  | 3 => [0, 1, 2, 10, 6, 14, 9, 7, 5, 8, 11, 12, 13, 4, 3]
  | 4 => [0, 1, 2, 10, 6, 14, 9, 13, 12, 11, 8, 7, 5, 3, 4]
  | 5 => [0, 1, 2, 10, 6, 14, 9, 7, 8, 11, 12, 13, 4, 3, 5]
  | 6 => [0, 1, 2, 10, 11, 8, 5, 7, 9, 14, 13, 12, 4, 3, 6]
  | 7 => [0, 1, 2, 10, 6, 3, 5, 8, 11, 12, 4, 13, 14, 9, 7]
  | 8 => [0, 1, 2, 10, 6, 3, 5, 7, 9, 14, 13, 4, 12, 11, 8]
  | 9 => [0, 1, 2, 10, 6, 3, 5, 7, 8, 11, 12, 4, 13, 14, 9]
  | 10 => [0, 1, 2, 11, 8, 5, 7, 9, 13, 12, 4, 3, 6, 14, 10]
  | 11 => [0, 1, 2, 10, 6, 3, 4, 12, 13, 14, 9, 7, 5, 8, 11]
  | 12 => [0, 1, 2, 10, 6, 3, 4, 13, 14, 9, 7, 5, 8, 11, 12]
  | 13 => [0, 1, 2, 10, 6, 3, 4, 12, 11, 8, 5, 7, 9, 14, 13]
  | _ => [0, 1, 2, 10, 6, 3, 4, 12, 11, 8, 5, 7, 9, 13, 14]

/-- **Prong 3 Hamilton-Connectedness (`H^*`-Connectedness) of `LinePetersen`:**
Between EVERY pair of distinct vertices `u ≠ v` of `LinePetersen`, there exists a spanning
`15`-vertex Hamiltonian path starting at `u` and ending at `v`! -/
theorem linePetersen_hamilton_connected :
    ∀ u v : Fin 15, u ≠ v →
      ∃ P : List (Fin 15), IsSimplePath LinePetersen P ∧ P.length = 15 ∧
        ∃ h : P ≠ [], P.head h = u ∧ P.getLast h = v := by
  have hfrom0 : ∀ t : Fin 15, t ≠ 0 →
      IsSimplePath LinePetersen (lpHamPathFromZero t) ∧
      (lpHamPathFromZero t).length = 15 ∧
      ∃ h : lpHamPathFromZero t ≠ [],
        (lpHamPathFromZero t).head h = 0 ∧ (lpHamPathFromZero t).getLast h = t := by
    decide
  intro u v huv
  let σ : LinePetersen ≃g LinePetersen := lpAut u
  let t : Fin 15 := σ.symm v
  have ht0 : t ≠ 0 := by
    intro h0
    apply huv
    have h1 := congrArg σ h0
    simp only [t, RelIso.apply_symm_apply] at h1
    exact (lpAutFn_zero u).symm.trans h1.symm
  obtain ⟨hP, hlen, hne, hhead, hlast⟩ := hfrom0 t ht0
  refine ⟨(lpHamPathFromZero t).map σ, hP.map_iso σ, by simpa using hlen,
    by simp [hne], ?_, ?_⟩
  · rw [List.head_map, hhead]; exact lpAutFn_zero u
  · rw [List.getLast_map, hlast]; exact σ.apply_symm_apply v

/-- Explicit 4-element neighbor list of each vertex of `LinePetersen`. -/
def lpNbrs (v : Fin 15) : List (Fin 15) :=
  match v.1 with
  | 0  => [1, 2, 3, 4]
  | 1  => [0, 2, 7, 9]
  | 2  => [0, 1, 10, 11]
  | 3  => [0, 4, 5, 6]
  | 4  => [0, 3, 12, 13]
  | 5  => [3, 6, 7, 8]
  | 6  => [3, 5, 10, 14]
  | 7  => [1, 5, 8, 9]
  | 8  => [5, 7, 11, 12]
  | 9  => [1, 7, 13, 14]
  | 10 => [2, 6, 11, 14]
  | 11 => [2, 8, 10, 12]
  | 12 => [4, 8, 11, 13]
  | 13 => [4, 9, 12, 14]
  | _  => [6, 9, 10, 13]

theorem lpNbrs_nodup (v : Fin 15) : (lpNbrs v).Nodup := by
  decide +revert

theorem mem_lpNbrs_iff (u w : Fin 15) : w ∈ lpNbrs u ↔ LinePetersen.Adj u w := by
  decide +revert

/-- Compact O(1)-projection visited mask on `Fin 15` for pure-kernel DFS enumeration. -/
structure Vis15 where
  b0  : Bool
  b1  : Bool
  b2  : Bool
  b3  : Bool
  b4  : Bool
  b5  : Bool
  b6  : Bool
  b7  : Bool
  b8  : Bool
  b9  : Bool
  b10 : Bool
  b11 : Bool
  b12 : Bool
  b13 : Bool
  b14 : Bool
deriving DecidableEq

def Vis15.get (m : Vis15) (v : Fin 15) : Bool :=
  match v.1 with
  | 0  => m.b0
  | 1  => m.b1
  | 2  => m.b2
  | 3  => m.b3
  | 4  => m.b4
  | 5  => m.b5
  | 6  => m.b6
  | 7  => m.b7
  | 8  => m.b8
  | 9  => m.b9
  | 10 => m.b10
  | 11 => m.b11
  | 12 => m.b12
  | 13 => m.b13
  | _  => m.b14

def Vis15.set (m : Vis15) (v : Fin 15) : Vis15 :=
  match v.1 with
  | 0  => { m with b0  := true }
  | 1  => { m with b1  := true }
  | 2  => { m with b2  := true }
  | 3  => { m with b3  := true }
  | 4  => { m with b4  := true }
  | 5  => { m with b5  := true }
  | 6  => { m with b6  := true }
  | 7  => { m with b7  := true }
  | 8  => { m with b8  := true }
  | 9  => { m with b9  := true }
  | 10 => { m with b10 := true }
  | 11 => { m with b11 := true }
  | 12 => { m with b12 := true }
  | 13 => { m with b13 := true }
  | _  => { m with b14 := true }

def visEmpty : Vis15 :=
  ⟨false, false, false, false, false, false, false, false, false, false, false, false, false, false, false⟩

theorem Vis15.get_empty (v : Fin 15) : visEmpty.get v = false := by
  decide +revert

theorem Vis15.get_set_self (m : Vis15) (v : Fin 15) : (m.set v).get v = true := by
  fin_cases v <;> rfl

theorem Vis15.get_set_ne (m : Vis15) {v w : Fin 15} (h : w ≠ v) :
    (m.set v).get w = m.get w := by
  fin_cases v <;> fin_cases w <;> first | exact absurd rfl h | rfl

/-- When `vis.get u = true` and `vis.get t = false`, `lpDfs t k u vis` enumerates the simple
`(k + 2)`-vertex paths from `u` to `t` in `LinePetersen` whose tails avoid `vis`. -/
def lpDfs (t : Fin 15) : ℕ → Fin 15 → Vis15 → List (List (Fin 15))
  | 0, u, _ => if t ∈ lpNbrs u then [[u, t]] else []
  | k + 1, u, vis =>
      ((lpNbrs u).filter (fun w => !vis.get w && w != t)).flatMap fun w =>
        (lpDfs t k w (vis.set w)).map (u :: ·)

theorem lpDfs_head? (t : Fin 15) (k : ℕ) (u : Fin 15) (vis : Vis15) {P : List (Fin 15)}
    (hP : P ∈ lpDfs t k u vis) : P.head? = some u := by
  cases k with
  | zero =>
    unfold lpDfs at hP
    split_ifs at hP with hmem
    · rw [List.mem_singleton] at hP; subst hP; rfl
    · cases hP
  | succ k =>
    unfold lpDfs at hP
    rw [List.mem_flatMap] at hP
    obtain ⟨w, _, hmap⟩ := hP
    rw [List.mem_map] at hmap
    obtain ⟨Q, _, rfl⟩ := hmap
    rfl

theorem lpDfs_nodup (t : Fin 15) (k : ℕ) (u : Fin 15) (vis : Vis15) :
    (lpDfs t k u vis).Nodup := by
  induction k generalizing u vis with
  | zero =>
    unfold lpDfs
    split_ifs <;> simp
  | succ k ih =>
    unfold lpDfs
    rw [List.nodup_flatMap]
    refine ⟨fun w _ => (ih w (vis.set w)).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    refine ((lpNbrs_nodup u).filter _).imp (fun {w₁ w₂} hne => ?_)
    intro P h1 h2
    rw [List.mem_map] at h1 h2
    obtain ⟨Q₁, hQ₁, rfl⟩ := h1
    obtain ⟨Q₂, hQ₂, hQeq⟩ := h2
    cases hQeq
    have e1 := lpDfs_head? t k w₁ (vis.set w₁) hQ₁
    have e2 := lpDfs_head? t k w₂ (vis.set w₂) hQ₂
    exact hne (Option.some.inj (e1.symm.trans e2))

/-- Exact soundness and completeness of `lpDfs`: for `vis.get u = true` and `vis.get t = false`,
`lpDfs t k u vis` contains `P` iff `P` is a `(k + 2)`-vertex simple path in `LinePetersen`
from `u` to `t` whose tail avoids `vis`. -/
theorem mem_lpDfs_iff (t : Fin 15) (k : ℕ) (u : Fin 15) (vis : Vis15)
    (hvu : vis.get u = true) (hvt : vis.get t = false) (P : List (Fin 15)) :
    P ∈ lpDfs t k u vis ↔
      IsSimplePath LinePetersen P ∧ P.length = k + 2 ∧ P.head? = some u ∧
      P.getLast? = some t ∧ ∀ x ∈ P.tail, vis.get x = false := by
  induction k generalizing u vis P with
  | zero =>
    constructor
    · intro hP
      unfold lpDfs at hP
      split_ifs at hP with hmem
      · rw [List.mem_singleton] at hP; subst hP
        have hadj : LinePetersen.Adj u t := (mem_lpNbrs_iff u t).mp hmem
        refine ⟨⟨by simp, by simp [hadj.ne], ?_⟩, rfl, rfl, rfl, by simp [hvt]⟩
        intro i hi
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        exact hadj
      · cases hP
    · rintro ⟨hPpath, hPlen, hPhead, hPlast, _⟩
      rcases P with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · simp at hPlen
      · simp at hPlen
      · simp only [List.head?_cons, Option.some.injEq] at hPhead
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hPlast
        subst hPhead; subst hPlast
        have hadj : LinePetersen.Adj a b := hPpath.2.2 0 (by simp)
        have hmem : b ∈ lpNbrs a := (mem_lpNbrs_iff a b).mpr hadj
        unfold lpDfs
        simp [hmem]
      · simp at hPlen
  | succ k ih =>
    constructor
    · intro hP
      unfold lpDfs at hP
      rw [List.mem_flatMap] at hP
      obtain ⟨w, hw_filt, hmap⟩ := hP
      rw [List.mem_filter] at hw_filt
      obtain ⟨hw_nbr, hwb⟩ := hw_filt
      simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hwb
      obtain ⟨hw_vis, hw_t⟩ := hwb
      rw [List.mem_map] at hmap
      obtain ⟨Q, hQ, rfl⟩ := hmap
      have hvt' : (vis.set w).get t = false := by
        rw [vis.get_set_ne (Ne.symm hw_t)]; exact hvt
      obtain ⟨hQpath, hQlen, hQhead, hQlast, hQvis⟩ := (ih w (vis.set w) (vis.get_set_self w) hvt' Q).mp hQ
      cases Q with
      | nil => simp at hQlen
      | cons q Q' =>
        simp only [List.head?_cons, Option.some.injEq] at hQhead
        subst hQhead
        have hall_vis : ∀ x ∈ q :: Q', vis.get x = false := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hw_vis
          · have hxw : (vis.set q).get x = false := hQvis x hx'
            by_cases hxq : x = q
            · subst hxq; rw [vis.get_set_self] at hxw; cases hxw
            · rwa [vis.get_set_ne hxq] at hxw
        have huQ : u ∉ q :: Q' := by
          intro hu_in
          have := hall_vis u hu_in
          rw [hvu] at this; cases this
        have hadj_uq : LinePetersen.Adj u q := (mem_lpNbrs_iff u q).mp hw_nbr
        refine ⟨⟨by simp, List.nodup_cons.mpr ⟨huQ, hQpath.2.1⟩, ?_⟩, by simpa using hQlen,
          rfl, by simpa using hQlast, hall_vis⟩
        intro i hi
        cases i with
        | zero => exact hadj_uq
        | succ j => exact hQpath.2.2 j (by simp only [List.length_cons] at hi ⊢; omega)
    · rintro ⟨hPpath, hPlen, hPhead, hPlast, hPvis⟩
      cases P with
      | nil => simp at hPlen
      | cons a Q =>
        simp only [List.head?_cons, Option.some.injEq] at hPhead
        subst hPhead
        cases Q with
        | nil => simp at hPlen
        | cons w Q' =>
          have hQlen : (w :: Q').length = k + 2 := by simp only [List.length_cons] at hPlen ⊢; omega
          have hadj_uw : LinePetersen.Adj a w := hPpath.2.2 0 (by simp)
          have hw_nbr : w ∈ lpNbrs a := (mem_lpNbrs_iff a w).mpr hadj_uw
          have hw_vis : vis.get w = false := hPvis w (by simp)
          have hQ'ne : Q' ≠ [] := by intro h; rw [h] at hQlen; simp at hQlen
          have hQlast : (w :: Q').getLast? = some t := by
            simpa [List.getLast?_cons_cons] using hPlast
          have hQ'last : Q'.getLast? = some t := by
            rwa [List.getLast?_cons_of_ne_nil hQ'ne] at hQlast
          have htQ' : t ∈ Q' := List.mem_of_getLast? hQ'last
          have hQnodup : (w :: Q').Nodup := (List.nodup_cons.mp hPpath.2.1).2
          have hw_t : w ≠ t := fun heq => (List.nodup_cons.mp hQnodup).1 (heq ▸ htQ')
          have hQpath : IsSimplePath LinePetersen (w :: Q') :=
            ⟨by simp, hQnodup, fun i hi => hPpath.2.2 (i + 1) (by simp at hi ⊢; omega)⟩
          have hQvis : ∀ x ∈ Q', (vis.set w).get x = false := by
            intro x hx
            have hxw : x ≠ w := fun heq => (List.nodup_cons.mp hQnodup).1 (heq ▸ hx)
            rw [vis.get_set_ne hxw]
            exact hPvis x (List.mem_cons_of_mem w hx)
          have hvt' : (vis.set w).get t = false := by
            rw [vis.get_set_ne hw_t.symm]; exact hvt
          have hQmem : w :: Q' ∈ lpDfs t k w (vis.set w) :=
            (ih w (vis.set w) (vis.get_set_self w) hvt' (w :: Q')).mpr
              ⟨hQpath, hQlen, rfl, hQlast, hQvis⟩
          unfold lpDfs
          rw [List.mem_flatMap]
          refine ⟨w, List.mem_filter.mpr ⟨hw_nbr, by simp [hw_vis, hw_t]⟩,
            List.mem_map.mpr ⟨w :: Q', hQmem, rfl⟩⟩

/-- Canonical representative of an undirected Hamiltonian `15`-cycle in `LinePetersen`:
starts at vertex `0` with `C[1] < C[14]`. -/
def IsCanonicalLPHamCycle (C : List (Fin 15)) : Prop :=
  IsSimpleCycle LinePetersen C ∧ C.length = 15 ∧ C.head? = some 0 ∧
    ∃ (h1 : 1 < C.length) (h14 : 14 < C.length), (C[1]'h1).1 < (C[14]'h14).1

/-- Hamiltonian `15`-cycles in `LinePetersen` with `C[0] = 0`, `C[1] = s` and `C[14] = t`.
Such a cycle is canonical exactly when `s < t`. -/
def IsLPHamCyclePair (s t : Fin 15) (C : List (Fin 15)) : Prop :=
  IsSimpleCycle LinePetersen C ∧ C.length = 15 ∧ C.head? = some 0 ∧
    ∃ (h1 : 1 < C.length) (h14 : 14 < C.length), C[1]'h1 = s ∧ C[14]'h14 = t

/-- Exact characterization of `IsLPHamCyclePair s t C` via `lpDfs`! -/
theorem isLPHamCyclePair_iff_mem_dfs {s t : Fin 15}
    (hs : LinePetersen.Adj 0 s) (ht : LinePetersen.Adj 0 t) (hst : s ≠ t) (C : List (Fin 15)) :
    IsLPHamCyclePair s t C ↔
      C ∈ (lpDfs t 12 s ((visEmpty.set 0).set s)).map (0 :: ·) := by
  let vis0 : Vis15 := (visEmpty.set 0).set s
  have hvs : vis0.get s = true := Vis15.get_set_self _ s
  have hvt : vis0.get t = false := by
    rw [Vis15.get_set_ne _ hst.symm, Vis15.get_set_ne _ ht.ne.symm, Vis15.get_empty]
  have hvis0_false : ∀ x : Fin 15, vis0.get x = false ↔ x ≠ 0 ∧ x ≠ s := by
    intro x
    by_cases hxs : x = s
    · subst hxs; simp [vis0, Vis15.get_set_self]
    · by_cases hx0 : x = 0
      · subst hx0; simp [vis0, Vis15.get_set_ne _ hxs, Vis15.get_set_self]
      · simp [vis0, Vis15.get_set_ne _ hxs, Vis15.get_set_ne _ hx0, Vis15.get_empty, hx0, hxs]
  rw [List.mem_map]
  constructor
  · rintro ⟨hC, hClen, hChead, h1, h14, hC1, hC14⟩
    cases C with
    | nil => simp at hClen
    | cons c P =>
      simp only [List.head?_cons, Option.some.injEq] at hChead
      subst hChead
      have hPlen : P.length = 14 := by simp at hClen; omega
      have hPhead : P.head? = some s := by
        cases P with
        | nil => simp at hPlen
        | cons p P' =>
          simp only [List.head?_cons, Option.some.injEq]
          exact hC1
      have hPlast : P.getLast? = some t := by
        have hPne : P ≠ [] := by intro h; rw [h] at hPlen; simp at hPlen
        rw [List.getLast?_eq_some_getLast hPne, Option.some.injEq, List.getLast_eq_getElem]
        have hidx : (0 :: P)[14]'h14 = P[P.length - 1]'(by omega) := by
          simp only [List.getElem_cons_succ]; congr 1; omega
        exact hidx.symm.trans hC14
      have hPpath : IsSimplePath LinePetersen P := by
        refine ⟨by intro h; rw [h] at hPlen; simp at hPlen, (List.nodup_cons.mp hC.2.1).2, ?_⟩
        intro i hi
        have hstep := hC.2.2 ⟨i + 1, by simp; omega⟩
        have hmod : (i + 1 + 1) % (0 :: P).length = i + 2 :=
          Nat.mod_eq_of_lt (by simp; omega)
        have hget : (0 :: P)[(i + 1 + 1) % (0 :: P).length]'(Nat.mod_lt _ (by simp)) = P[i + 1]'hi := by
          trans (0 :: P)[i + 2]'(by simp; omega)
          · congr 1
          · rfl
        rw [hget] at hstep
        exact hstep
      have hPvis : ∀ x ∈ P.tail, vis0.get x = false := by
        intro x hx
        rw [hvis0_false]
        cases P with
        | nil => simp at hPlen
        | cons p P' =>
          simp only [List.head?_cons, Option.some.injEq] at hPhead
          subst hPhead
          simp only [List.tail_cons] at hx
          have h0not : (0 : Fin 15) ∉ p :: P' := (List.nodup_cons.mp hC.2.1).1
          have hpnot : p ∉ P' := (List.nodup_cons.mp (List.nodup_cons.mp hC.2.1).2).1
          exact ⟨fun h0 => h0not (List.mem_cons_of_mem p (h0 ▸ hx)),
                 fun hp => hpnot (hp ▸ hx)⟩
      refine ⟨P, (mem_lpDfs_iff t 12 s vis0 hvs hvt P).mpr ⟨hPpath, hPlen, hPhead, hPlast, hPvis⟩, rfl⟩
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨hPpath, hPlen, hPhead, hPlast, hPvis⟩ := (mem_lpDfs_iff t 12 s vis0 hvs hvt P).mp hP
    cases P with
    | nil => simp at hPlen
    | cons p P' =>
      simp only [List.head?_cons, Option.some.injEq] at hPhead
      subst hPhead
      have h0not : (0 : Fin 15) ∉ p :: P' := by
        intro hmem
        rcases List.mem_cons.mp hmem with h0 | h0
        · exact hs.ne h0
        · exact ((hvis0_false 0).mp (hPvis 0 h0)).1 rfl
      have hlen15 : (0 :: p :: P').length = 15 := by simpa using hPlen
      have hC14 : (0 :: p :: P')[14]'(by omega) = t := by
        have hne : p :: P' ≠ [] := by simp
        rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem] at hPlast
        have hidx : (0 :: p :: P')[14]'(by omega) = (p :: P')[(p :: P').length - 1]'(by omega) := by
          rw [List.getElem_cons_succ]; congr 1; rw [hPlen]
        exact hidx.trans hPlast
      refine ⟨⟨by omega, List.nodup_cons.mpr ⟨h0not, hPpath.2.1⟩, ?_⟩, hlen15, rfl,
        by omega, by omega, rfl, hC14⟩
      intro i
      by_cases hi0 : i.1 = 0
      · have hget0 : (0 :: p :: P')[i.1] = 0 := by
          trans (0 :: p :: P')[0]'(by simp)
          · congr 1
          · rfl
        have hget1 : (0 :: p :: P')[(i.1 + 1) % (0 :: p :: P').length]'(Nat.mod_lt _ (by simp)) = p := by
          trans (0 :: p :: P')[1]'(by omega)
          · congr 1; rw [hi0]; simp [hlen15]
          · rfl
        rw [hget0, hget1]; exact hs
      · by_cases hi14 : i.1 = 14
        · have hget14 : (0 :: p :: P')[i.1] = t := by
            trans (0 :: p :: P')[14]'(by omega)
            · congr 1
            · exact hC14
          have hget0 : (0 :: p :: P')[(i.1 + 1) % (0 :: p :: P').length]'(Nat.mod_lt _ (by simp)) = 0 := by
            trans (0 :: p :: P')[0]'(by simp)
            · congr 1; rw [hi14, hlen15]
            · rfl
          rw [hget14, hget0]; exact ht.symm
        · have hj : i.1 - 1 + 1 < (p :: P').length := by omega
          have hstep := hPpath.2.2 (i.1 - 1) hj
          have hgetA : (0 :: p :: P')[i.1] = (p :: P')[i.1 - 1]'(by omega) := by
            have : i.1 = (i.1 - 1) + 1 := by omega
            trans (0 :: p :: P')[(i.1 - 1) + 1]'(by omega)
            · congr 1
            · rfl
          have hgetB : (0 :: p :: P')[(i.1 + 1) % (0 :: p :: P').length]'(Nat.mod_lt _ (by simp)) =
              (p :: P')[i.1 - 1 + 1]'hj := by
            have hmod : (i.1 + 1) % (0 :: p :: P').length = (i.1 - 1 + 1) + 1 := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            trans (0 :: p :: P')[(i.1 - 1 + 1) + 1]'(by omega)
            · congr 1
            · rfl
          rw [hgetA, hgetB]; exact hstep

/-- Four explicit graph automorphisms fixing vertex `0` (elements of the vertex stabilizer
`Stab_{Aut(LinePetersen)}(0)`, which as background context is isomorphic to `D_4` although that
full group isomorphism is not formalized here) mapping:
- `k = 0`: `(1, 2) ↦ (3, 4)`
- `k = 1`: `(1, 3) ↦ (1, 4)`
- `k = 2`: `(1, 3) ↦ (2, 3)`
- `k = 3`: `(1, 3) ↦ (2, 4)`. -/
def lpStabFn (k : Fin 4) (v : Fin 15) : Fin 15 :=
  match k.1 with
  | 0 => ![0, 3, 4, 1, 2, 7, 9, 5, 8, 6, 13, 12, 11, 10, 14] v
  | 1 => ![0, 1, 2, 4, 3, 13, 12, 9, 14, 7, 11, 10, 6, 5, 8] v
  | 2 => ![0, 2, 1, 3, 4, 6, 5, 10, 14, 11, 7, 9, 13, 12, 8] v
  | _ => ![0, 2, 1, 4, 3, 12, 13, 11, 8, 10, 9, 7, 5, 6, 14] v

theorem lpStabFn_inj (k : Fin 4) : Function.Injective (lpStabFn k) := by
  decide +revert

theorem lpStabFn_adj (k : Fin 4) :
    ∀ u v : Fin 15, lpAdjBool (lpStabFn k u) (lpStabFn k v) = lpAdjBool u v := by
  decide +revert

theorem lpStabFn_zero (k : Fin 4) : lpStabFn k 0 = 0 := by
  decide +revert

noncomputable def lpStab (k : Fin 4) : LinePetersen ≃g LinePetersen :=
  ⟨Equiv.ofBijective (lpStabFn k) (Finite.injective_iff_bijective.mp (lpStabFn_inj k)),
    by
      intro u v
      rw [linePetersen_adj_iff, linePetersen_adj_iff]
      change lpAdjBool (lpStabFn k u) (lpStabFn k v) = true ↔ lpAdjBool u v = true
      rw [lpStabFn_adj]⟩

theorem isLPHamCyclePair_map_stab (k : Fin 4) {s₁ t₁ s₂ t₂ : Fin 15}
    (hs : lpStabFn k s₁ = s₂) (ht : lpStabFn k t₁ = t₂) (C : List (Fin 15)) :
    IsLPHamCyclePair s₂ t₂ C ↔ ∃ D, IsLPHamCyclePair s₁ t₁ D ∧ D.map (lpStabFn k) = C := by
  let σ : LinePetersen ≃g LinePetersen := lpStab k
  have hσ_coe : ∀ x : Fin 15, σ x = lpStabFn k x := fun _ => rfl
  have hσ0 : σ 0 = 0 := lpStabFn_zero k
  have hσs : σ s₁ = s₂ := hs
  have hσt : σ t₁ = t₂ := ht
  constructor
  · rintro ⟨hC, hClen, hChead, h1, h14, hC1, hC14⟩
    refine ⟨C.map σ.symm, ⟨hC.map_iso σ.symm, by simpa using hClen, ?_,
      by simpa using h1, by simpa using h14, ?_, ?_⟩, ?_⟩
    · rw [List.head?_map, hChead]; simp [σ.symm_apply_eq.mpr hσ0.symm]
    · simp only [List.getElem_map, hC1]; exact σ.symm_apply_eq.mpr hσs.symm
    · simp only [List.getElem_map, hC14]; exact σ.symm_apply_eq.mpr hσt.symm
    · rw [List.map_map]
      have hcomp : lpStabFn k ∘ σ.symm = id := funext fun x => σ.apply_symm_apply x
      rw [hcomp, List.map_id]
  · rintro ⟨D, ⟨hD, hDlen, hDhead, h1, h14, hD1, hD14⟩, rfl⟩
    have hmap : D.map (lpStabFn k) = D.map σ := rfl
    rw [hmap]
    refine ⟨hD.map_iso σ, by simpa using hDlen, ?_, by simpa using h1, by simpa using h14, ?_, ?_⟩
    · rw [List.head?_map, hDhead]; simp [hσ0]
    · simp only [List.getElem_map, hD1, hσs]
    · simp only [List.getElem_map, hD14, hσt]

/-- The `32` directed `14`-vertex Hamiltonian paths from `1` to `2` in `LinePetersen \ {0}`. -/
def lpPaths12 : List (List (Fin 15)) :=
  lpDfs 2 12 1 ((visEmpty.set 0).set 1)

/-- The `24` directed `14`-vertex Hamiltonian paths from `1` to `3` in `LinePetersen \ {0}`. -/
def lpPaths13 : List (List (Fin 15)) :=
  lpDfs 3 12 1 ((visEmpty.set 0).set 1)

theorem lpPaths12_length : lpPaths12.length = 32 := by decide

theorem lpPaths13_length : lpPaths13.length = 24 := by decide

/-- Complete `160`-element list of canonical undirected Hamiltonian `15`-cycles in `LinePetersen`,
assembled by transporting the two kernel-enumerated representative path lists for neighbor pairs
`(1, 2)` (`32`) and `(1, 3)` (`24`) across all six unordered neighbor pairs of `0` via the four
explicit automorphisms `lpStabFn 0..3`: `160 = 2 · 32 + 4 · 24`. -/
def lpCanonicalHamCycles : List (List (Fin 15)) :=
  lpPaths12.map (0 :: ·) ++
  lpPaths13.map (0 :: ·) ++
  (lpPaths13.map (0 :: ·)).map (List.map (lpStabFn 1)) ++
  (lpPaths13.map (0 :: ·)).map (List.map (lpStabFn 2)) ++
  (lpPaths13.map (0 :: ·)).map (List.map (lpStabFn 3)) ++
  (lpPaths12.map (0 :: ·)).map (List.map (lpStabFn 0))

/-- Undirected edge-set `Finset (Sym2 (Fin 15))` of a cycle list `C`. -/
def lpCycleEdgeFinset (C : List (Fin 15)) : Finset (Sym2 (Fin 15)) :=
  (Finset.univ : Finset (Fin C.length)).image fun i =>
    s(C[i.1], C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)))

private theorem lpCycleEdgeFinset_rotate (C : List (Fin 15)) (r : ℕ) :
    lpCycleEdgeFinset (C.rotate r) = lpCycleEdgeFinset C := by
  by_cases hC0 : C.length = 0
  · have hCnil : C = [] := List.eq_nil_of_length_eq_zero hC0
    subst hCnil; simp [lpCycleEdgeFinset]
  · have hpos : 0 < C.length := Nat.pos_of_ne_zero hC0
    ext e
    simp only [lpCycleEdgeFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      let j : Fin C.length := ⟨(i.1 + r) % C.length, Nat.mod_lt _ hpos⟩
      refine ⟨j, ?_⟩
      have h1 : (C.rotate r)[i.1] = C[j.1] := List.getElem_rotate C r i.1 i.2
      have h2 : (C.rotate r)[(i.1 + 1) % (C.rotate r).length]'(Nat.mod_lt _ (by simp; omega)) =
          C[(j.1 + 1) % C.length]'(Nat.mod_lt _ hpos) := by
        rw [List.getElem_rotate]
        congr 1
        simp only [List.length_rotate, j]
        rw [Nat.add_mod ((i.1 + 1) % C.length) r, Nat.mod_mod, ← Nat.add_mod]
        rw [Nat.add_mod ((i.1 + r) % C.length) 1, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [h1, h2]
    · rintro ⟨j, rfl⟩
      let i : Fin (C.rotate r).length :=
        ⟨(j.1 + C.length - r % C.length) % C.length, by rw [List.length_rotate]; exact Nat.mod_lt _ hpos⟩
      refine ⟨i, ?_⟩
      have hi_mod : (i.1 + r) % C.length = j.1 := by
        dsimp only [i]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        let q := r / C.length
        have hrm : r = r % C.length + C.length * q := (Nat.mod_add_div r C.length).symm
        have hlt : r % C.length < C.length := Nat.mod_lt _ hpos
        have hsum : j.1 + C.length - r % C.length + r = j.1 + C.length * (q + 1) := by
          have : j.1 + C.length - r % C.length + r % C.length = j.1 + C.length := by omega
          nlinarith
        rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
      have h1 : (C.rotate r)[i.1] = C[j.1] := by
        rw [List.getElem_rotate]; congr 1
      have h2 : (C.rotate r)[(i.1 + 1) % (C.rotate r).length]'(Nat.mod_lt _ (by simp; omega)) =
          C[(j.1 + 1) % C.length]'(Nat.mod_lt _ hpos) := by
        rw [List.getElem_rotate]
        congr 1
        simp only [List.length_rotate]
        rw [Nat.add_mod ((i.1 + 1) % C.length) r, Nat.mod_mod, ← Nat.add_mod]
        have heq : i.1 + 1 + r = (i.1 + r) + 1 := by omega
        rw [heq, Nat.add_mod (i.1 + r) 1, hi_mod, Nat.add_mod j.1 1, Nat.mod_eq_of_lt j.2]
      rw [h1, h2]

private theorem lpCycleEdgeFinset_reverse (C : List (Fin 15)) :
    lpCycleEdgeFinset C.reverse = lpCycleEdgeFinset C := by
  by_cases hC0 : C.length = 0
  · have hCnil : C = [] := List.eq_nil_of_length_eq_zero hC0
    subst hCnil; rfl
  · have hpos : 0 < C.length := Nat.pos_of_ne_zero hC0
    ext e
    simp only [lpCycleEdgeFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      have hi : i.1 < C.length := by simpa using i.2
      by_cases hlast : i.1 + 1 = C.length
      · refine ⟨⟨C.length - 1, by omega⟩, ?_⟩
        have h1 : C.reverse[i.1] = C[0]'(by omega) := by
          rw [List.getElem_reverse]; congr 1; omega
        have h2 : C.reverse[(i.1 + 1) % C.reverse.length]'(Nat.mod_lt _ (by simp; omega)) =
            C[C.length - 1]'(by omega) := by
          rw [List.getElem_reverse]; congr 1; simp [hlast]
        have h3 : (C.length - 1 + 1) % C.length = 0 := by
          rw [show C.length - 1 + 1 = C.length by omega, Nat.mod_self]
        have h4 : C[(C.length - 1 + 1) % C.length]'(Nat.mod_lt _ hpos) = C[0]'(by omega) := by congr 1
        rw [h1, h2, h4, Sym2.eq_swap]
      · refine ⟨⟨C.length - 2 - i.1, by omega⟩, ?_⟩
        have h1 : C.reverse[i.1] = C[C.length - 1 - i.1]'(by omega) := List.getElem_reverse _
        have h2 : C.reverse[(i.1 + 1) % C.reverse.length]'(Nat.mod_lt _ (by simp; omega)) =
            C[C.length - 2 - i.1]'(by omega) := by
          rw [List.getElem_reverse]; congr 1
          have hlt_rev : i.1 + 1 < C.reverse.length :=
            lt_of_lt_of_eq (by omega : i.1 + 1 < C.length) (List.length_reverse.symm)
          have hmod : (i.1 + 1) % C.reverse.length = i.1 + 1 := Nat.mod_eq_of_lt hlt_rev
          rw [hmod]; omega
        have h3 : (C.length - 2 - i.1 + 1) % C.length = C.length - 1 - i.1 := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        have h4 : C[(C.length - 2 - i.1 + 1) % C.length]'(Nat.mod_lt _ hpos) =
            C[C.length - 1 - i.1]'(by omega) := by congr 1
        rw [h1, h2, h4, Sym2.eq_swap]
    · rintro ⟨j, rfl⟩
      by_cases hlast : j.1 + 1 = C.length
      · refine ⟨⟨C.length - 1, by rw [List.length_reverse]; omega⟩, ?_⟩
        have h1 : C.reverse[C.length - 1]'(by rw [List.length_reverse]; omega) = C[0]'(by omega) := by
          rw [List.getElem_reverse]; congr 1; omega
        have h2 : C.reverse[(C.length - 1 + 1) % C.reverse.length]'(Nat.mod_lt _ (by simp; omega)) =
            C[j.1] := by
          rw [List.getElem_reverse]; congr 1
          rw [List.length_reverse, show C.length - 1 + 1 = C.length by omega, Nat.mod_self]; omega
        have h3 : C[(j.1 + 1) % C.length]'(Nat.mod_lt _ hpos) = C[0]'(by omega) := by
          congr 1; rw [hlast, Nat.mod_self]
        rw [h1, h2, h3, Sym2.eq_swap]
      · refine ⟨⟨C.length - 2 - j.1, by rw [List.length_reverse]; omega⟩, ?_⟩
        have h1 : C.reverse[C.length - 2 - j.1]'(by rw [List.length_reverse]; omega) =
            C[j.1 + 1]'(by omega) := by
          rw [List.getElem_reverse]; congr 1; omega
        have h2 : C.reverse[(C.length - 2 - j.1 + 1) % C.reverse.length]'(Nat.mod_lt _ (by simp; omega)) =
            C[j.1] := by
          rw [List.getElem_reverse]; congr 1
          rw [List.length_reverse, Nat.mod_eq_of_lt (by omega)]; omega
        have h3 : C[(j.1 + 1) % C.length]'(Nat.mod_lt _ hpos) = C[j.1 + 1]'(by omega) := by
          congr 1; exact Nat.mod_eq_of_lt (by omega)
        rw [h1, h2, h3, Sym2.eq_swap]

private theorem lpCycleEdgeFinset_inj_canonical {C₁ C₂ : List (Fin 15)}
    (h1 : IsCanonicalLPHamCycle C₁) (h2 : IsCanonicalLPHamCycle C₂)
    (heq : lpCycleEdgeFinset C₁ = lpCycleEdgeFinset C₂) : C₁ = C₂ := by
  obtain ⟨hC₁, hlen₁, hhead₁, h1_1, h1_14, hlt₁⟩ := h1
  obtain ⟨hC₂, hlen₂, hhead₂, h2_1, h2_14, hlt₂⟩ := h2
  -- For any `15`-cycle `C`, the neighbors of `C[i]` in `lpCycleEdgeFinset C` are `{C[(i+1)%15], C[(i+14)%15]}`!
  have hmem_edge : ∀ (C : List (Fin 15)) (hC : IsSimpleCycle LinePetersen C) (hlen : C.length = 15)
      (i : ℕ) (hi : i < 15) (y : Fin 15),
      s(C[i]'(by omega), y) ∈ lpCycleEdgeFinset C ↔
        y = C[(i + 1) % 15]'(by omega) ∨ y = C[(i + 14) % 15]'(by omega) := by
    intro C hC hlen i hi y
    simp only [lpCycleEdgeFinset, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩
      rw [Sym2.eq_iff] at hj
      rcases hj with ⟨hja, hjb⟩ | ⟨hja, hjb⟩
      · have hji : j.1 = i := (List.Nodup.getElem_inj_iff hC.2.1).mp hja
        left; rw [← hjb]; congr 1; simp [hlen, hji]
      · have hj1 : (j.1 + 1) % C.length = i := (List.Nodup.getElem_inj_iff hC.2.1).mp hjb
        have hjlt : j.1 < 15 := lt_of_lt_of_eq j.2 hlen
        have hj1' : (j.1 + 1) % 15 = i := (congrArg ((j.1 + 1) % ·) hlen).symm.trans hj1
        have hjeq : j.1 = (i + 14) % 15 := by omega
        right; rw [← hja]; congr 1
    · rintro (rfl | rfl)
      · refine ⟨⟨i, by omega⟩, ?_⟩
        congr 1; congr 1; simp [hlen]
      · refine ⟨⟨(i + 14) % 15, by omega⟩, ?_⟩
        rw [Sym2.eq_swap]; congr 1
        have hmod : ((i + 14) % 15 + 1) % C.length = i := by rw [hlen]; omega
        congr 1
  -- Show `C₁[k] = C₂[k]` for all `k < 15` by strong induction!
  have h0_eq : C₁[0]'(by omega) = C₂[0]'(by omega) := by
    have a1 : C₁[0]'(by omega) = 0 := by
      cases C₁ with | nil => simp at hlen₁ | cons a _ => simp at hhead₁; exact hhead₁
    have a2 : C₂[0]'(by omega) = 0 := by
      cases C₂ with | nil => simp at hlen₂ | cons a _ => simp at hhead₂; exact hhead₂
    exact a1.trans a2.symm
  have h1_eq : C₁[1]'(by omega) = C₂[1]'(by omega) := by
    have hm1 : s(C₁[0]'(by omega), C₁[1]'(by omega)) ∈ lpCycleEdgeFinset C₂ := by
      rw [← heq, hmem_edge C₁ hC₁ hlen₁ 0 (by omega)]; left; rfl
    have hm14 : s(C₁[0]'(by omega), C₁[14]'(by omega)) ∈ lpCycleEdgeFinset C₂ := by
      rw [← heq, hmem_edge C₁ hC₁ hlen₁ 0 (by omega)]; right; rfl
    rw [h0_eq, hmem_edge C₂ hC₂ hlen₂ 0 (by omega)] at hm1 hm14
    simp only [Nat.zero_add, Nat.mod_eq_of_lt (by decide : 1 < 15),
      Nat.mod_eq_of_lt (by decide : 14 < 15)] at hm1 hm14
    rcases hm1 with h1a | h1b
    · exact h1a
    · rcases hm14 with h14a | h14b
      · rw [h1b, h14a] at hlt₁; omega
      · have hne : C₁[1]'(by omega) ≠ C₁[14]'(by omega) := fun h => by
          have := (List.Nodup.getElem_inj_iff hC₁.2.1).mp h; omega
        exact absurd (h1b.trans h14b.symm) hne
  have hall_eq : ∀ k : ℕ, (hk : k < 15) → C₁[k]'(by omega) = C₂[k]'(by omega) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      rcases k with _ | _ | j
      · exact h0_eq
      · exact h1_eq
      · have hprev1 : C₁[j + 1]'(by omega) = C₂[j + 1]'(by omega) := ih (j + 1) (by omega) (by omega)
        have hprev0 : C₁[j]'(by omega) = C₂[j]'(by omega) := ih j (by omega) (by omega)
        have hmem : s(C₁[j + 1]'(by omega), C₁[j + 2]'(by omega)) ∈ lpCycleEdgeFinset C₂ := by
          rw [← heq, hmem_edge C₁ hC₁ hlen₁ (j + 1) (by omega)]
          left; congr 1; exact (Nat.mod_eq_of_lt (by omega : j + 2 < 15)).symm
        rw [hprev1, hmem_edge C₂ hC₂ hlen₂ (j + 1) (by omega)] at hmem
        have hmod1 : (j + 1 + 1) % 15 = j + 2 := Nat.mod_eq_of_lt (by omega)
        have hmod2 : (j + 1 + 14) % 15 = j := by omega
        have hget1 : C₂[(j + 1 + 1) % 15]'(by omega) = C₂[j + 2]'(by omega) := by congr 1
        have hget2 : C₂[(j + 1 + 14) % 15]'(by omega) = C₂[j]'(by omega) := by congr 1
        rw [hget1, hget2] at hmem
        rcases hmem with hgood | hbad
        · exact hgood
        · exfalso
          have h12 : C₁[j + 2]'(by omega) = C₁[j]'(by omega) := hbad.trans hprev0.symm
          have := (List.Nodup.getElem_inj_iff hC₁.2.1).mp h12
          omega
  exact List.ext_getElem (by omega) (fun i hi1 _ => hall_eq i (by omega))

/-- **Prong 3 Exact Hamiltonian Cycle Count of `LinePetersen` (`linePetersen_hamCycle_count_eq_160`):**
Certifies in the pure Lean 4 kernel (ZERO `native_decide`) that `LinePetersen` (`n = 15, d = 4`)
has **exact** undirected Hamiltonian cycle count **`160 = 2 · 32 + 4 · 24`** by transporting two
kernel-enumerated path lists across the six unordered neighbor pairs of `0` using four explicit
automorphisms fixing `0` (`lpStabFn 0..3`; as background context only, the full vertex stabilizer
is isomorphic to `D_4`, which is not formalized as a group isomorphism here):
1. `lpCanonicalHamCycles` has length `160` and `Nodup`;
2. The four explicit automorphisms `lpStabFn 0..3` fixing `0` map the two representative neighbor
   pairs `(1, 2)` and `(1, 3)` to the remaining four unordered neighbor pairs of `0`, partitioning
   the `6` unordered neighbor pairs into two families of sizes `2` and `4`; kernel-evaluated
   depth-first path enumeration (`lpPaths12`, `lpPaths13`) yields exact path counts
   `lpPaths12.length = 32` and `lpPaths13.length = 24` for the two representatives, giving
   `2 * 32 + 4 * 24 = 160` canonical Hamiltonian cycles;
3. `lpCanonicalHamCycles` is sound and complete for `IsCanonicalLPHamCycle`;
4. Every Hamiltonian `15`-cycle in `LinePetersen` shares its exact undirected edge set with a
   unique canonical cycle in `lpCanonicalHamCycles`, so the set of all undirected Hamiltonian
   `15`-cycle edge-sets of `LinePetersen` has exact cardinality `160`! -/
theorem linePetersen_hamCycle_count_eq_160 :
    lpCanonicalHamCycles.length = 160 ∧
    lpCanonicalHamCycles.Nodup ∧
    (lpPaths12.length = 32 ∧ lpPaths13.length = 24 ∧ 2 * lpPaths12.length + 4 * lpPaths13.length = 160) ∧
    (∀ C : List (Fin 15), IsCanonicalLPHamCycle C ↔ C ∈ lpCanonicalHamCycles) ∧
    (lpCanonicalHamCycles.map lpCycleEdgeFinset).toFinset.card = 160 ∧
    (∀ C : List (Fin 15), IsSimpleCycle LinePetersen C → C.length = 15 →
      ∃! C₀, C₀ ∈ lpCanonicalHamCycles ∧ lpCycleEdgeFinset C = lpCycleEdgeFinset C₀) := by
  -- 1. Membership of each of the 6 disjoint `Stab(0)` blocks!
  let B12 := lpPaths12.map (0 :: ·)
  let B13 := lpPaths13.map (0 :: ·)
  let B14 := B13.map (List.map (lpStabFn 1))
  let B23 := B13.map (List.map (lpStabFn 2))
  let B24 := B13.map (List.map (lpStabFn 3))
  let B34 := B12.map (List.map (lpStabFn 0))
  have hB12 : ∀ C, C ∈ B12 ↔ IsLPHamCyclePair 1 2 C := fun C =>
    (isLPHamCyclePair_iff_mem_dfs (by decide) (by decide) (by decide) C).symm
  have hB13 : ∀ C, C ∈ B13 ↔ IsLPHamCyclePair 1 3 C := fun C =>
    (isLPHamCyclePair_iff_mem_dfs (by decide) (by decide) (by decide) C).symm
  have hB14 : ∀ C, C ∈ B14 ↔ IsLPHamCyclePair 1 4 C := fun C => by
    rw [isLPHamCyclePair_map_stab 1 (s₁ := 1) (t₁ := 3) (by decide) (by decide) C, List.mem_map]
    exact exists_congr fun D => by rw [hB13]
  have hB23 : ∀ C, C ∈ B23 ↔ IsLPHamCyclePair 2 3 C := fun C => by
    rw [isLPHamCyclePair_map_stab 2 (s₁ := 1) (t₁ := 3) (by decide) (by decide) C, List.mem_map]
    exact exists_congr fun D => by rw [hB13]
  have hB24 : ∀ C, C ∈ B24 ↔ IsLPHamCyclePair 2 4 C := fun C => by
    rw [isLPHamCyclePair_map_stab 3 (s₁ := 1) (t₁ := 3) (by decide) (by decide) C, List.mem_map]
    exact exists_congr fun D => by rw [hB13]
  have hB34 : ∀ C, C ∈ B34 ↔ IsLPHamCyclePair 3 4 C := fun C => by
    rw [isLPHamCyclePair_map_stab 0 (s₁ := 1) (t₁ := 2) (by decide) (by decide) C, List.mem_map]
    exact exists_congr fun D => by rw [hB12]
  -- 2. Disjointness helper from distinct `(C[1], C[14])` pairs!
  have hpair_disj : ∀ {s₁ t₁ s₂ t₂ : Fin 15} {L₁ L₂ : List (List (Fin 15))},
      (s₁ ≠ s₂ ∨ t₁ ≠ t₂) →
      (∀ C, C ∈ L₁ ↔ IsLPHamCyclePair s₁ t₁ C) →
      (∀ C, C ∈ L₂ ↔ IsLPHamCyclePair s₂ t₂ C) →
      ∀ a ∈ L₁, ∀ b ∈ L₂, a ≠ b := by
    rintro s₁ t₁ s₂ t₂ L₁ L₂ hne hL₁ hL₂ C h1 _ h2 rfl
    obtain ⟨_, _, _, _, _, hs₁, ht₁⟩ := (hL₁ C).mp h1
    obtain ⟨_, _, _, _, _, hs₂, ht₂⟩ := (hL₂ C).mp h2
    rcases hne with hs | ht
    · exact hs (hs₁.symm.trans hs₂)
    · exact ht (ht₁.symm.trans ht₂)
  -- 3. `Nodup` of each block and of the full `lpCanonicalHamCycles`!
  have hB12_nd : B12.Nodup := (lpDfs_nodup 2 12 1 _).map (fun _ _ h => (List.cons.inj h).2)
  have hB13_nd : B13.Nodup := (lpDfs_nodup 3 12 1 _).map (fun _ _ h => (List.cons.inj h).2)
  have hB14_nd : B14.Nodup := hB13_nd.map (List.map_injective_iff.mpr (lpStabFn_inj 1))
  have hB23_nd : B23.Nodup := hB13_nd.map (List.map_injective_iff.mpr (lpStabFn_inj 2))
  have hB24_nd : B24.Nodup := hB13_nd.map (List.map_injective_iff.mpr (lpStabFn_inj 3))
  have hB34_nd : B34.Nodup := hB12_nd.map (List.map_injective_iff.mpr (lpStabFn_inj 0))
  have hnodup : lpCanonicalHamCycles.Nodup := by
    change (B12 ++ B13 ++ B14 ++ B23 ++ B24 ++ B34).Nodup
    simp only [List.nodup_append, List.mem_append]
    refine ⟨⟨⟨⟨⟨hB12_nd, hB13_nd, hpair_disj (Or.inr (by decide)) hB12 hB13⟩,
      hB14_nd, fun C h => by rcases h with h | h; exact hpair_disj (Or.inr (by decide)) hB12 hB14 C h; exact hpair_disj (Or.inr (by decide)) hB13 hB14 C h⟩,
      hB23_nd, fun C h => by rcases h with (h | h) | h; exact hpair_disj (Or.inl (by decide)) hB12 hB23 C h; exact hpair_disj (Or.inl (by decide)) hB13 hB23 C h; exact hpair_disj (Or.inl (by decide)) hB14 hB23 C h⟩,
      hB24_nd, fun C h => by rcases h with ((h | h) | h) | h; exact hpair_disj (Or.inl (by decide)) hB12 hB24 C h; exact hpair_disj (Or.inl (by decide)) hB13 hB24 C h; exact hpair_disj (Or.inl (by decide)) hB14 hB24 C h; exact hpair_disj (Or.inr (by decide)) hB23 hB24 C h⟩,
      hB34_nd, fun C h => by rcases h with (((h | h) | h) | h) | h; exact hpair_disj (Or.inl (by decide)) hB12 hB34 C h; exact hpair_disj (Or.inl (by decide)) hB13 hB34 C h; exact hpair_disj (Or.inl (by decide)) hB14 hB34 C h; exact hpair_disj (Or.inl (by decide)) hB23 hB34 C h; exact hpair_disj (Or.inl (by decide)) hB24 hB34 C h⟩
  -- 4. Exact length `160`!
  have hlen160 : lpCanonicalHamCycles.length = 160 := by
    change (B12 ++ B13 ++ B14 ++ B23 ++ B24 ++ B34).length = 160
    simp only [List.length_append, List.length_map, B12, B13, B14, B23, B24, B34,
      lpPaths12_length, lpPaths13_length]
  -- 5. Soundness and completeness for `IsCanonicalLPHamCycle`!
  have hcanon_iff : ∀ C : List (Fin 15), IsCanonicalLPHamCycle C ↔ C ∈ lpCanonicalHamCycles := by
    intro C
    change IsCanonicalLPHamCycle C ↔ C ∈ B12 ++ B13 ++ B14 ++ B23 ++ B24 ++ B34
    simp only [List.mem_append, hB12, hB13, hB14, hB23, hB24, hB34]
    constructor
    · rintro ⟨hC, hClen, hChead, h1, h14, hlt⟩
      have h0 : C[0]'(by omega) = 0 := by
        cases C with | nil => simp at hClen | cons a _ => simp at hChead; exact hChead
      have hadj1 : LinePetersen.Adj 0 (C[1]'h1) := by
        have hstep := hC.2.2 ⟨0, by omega⟩
        have hmod : (0 + 1) % C.length = 1 := Nat.mod_eq_of_lt (by omega)
        have hget1 : C[(0 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C[1]'h1 := by congr 1
        rw [h0, hget1] at hstep; exact hstep
      have hadj14 : LinePetersen.Adj 0 (C[14]'h14) := by
        have hstep := hC.2.2 ⟨14, by omega⟩
        have hmod : (14 + 1) % C.length = 0 := by rw [hClen]
        have hget0 : C[(14 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C[0]'(by omega) := by congr 1
        rw [hget0, h0] at hstep; exact hstep.symm
      have hm1 : C[1]'h1 ∈ ([1, 2, 3, 4] : List (Fin 15)) := (mem_lpNbrs_iff 0 _).mpr hadj1
      have hm14 : C[14]'h14 ∈ ([1, 2, 3, 4] : List (Fin 15)) := (mem_lpNbrs_iff 0 _).mpr hadj14
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm1 hm14
      rcases hm1 with h1v | h1v | h1v | h1v <;> rcases hm14 with h14v | h14v | h14v | h14v
      all_goals try (rw [h1v, h14v] at hlt; simp at hlt)
      · left; left; left; left; left; exact ⟨hC, hClen, hChead, h1, h14, h1v, h14v⟩
      · left; left; left; left; right; exact ⟨hC, hClen, hChead, h1, h14, h1v, h14v⟩
      · left; left; left; right; exact ⟨hC, hClen, hChead, h1, h14, h1v, h14v⟩
      · left; left; right; exact ⟨hC, hClen, hChead, h1, h14, h1v, h14v⟩
      · left; right; exact ⟨hC, hClen, hChead, h1, h14, h1v, h14v⟩
      · right; exact ⟨hC, hClen, hChead, h1, h14, h1v, h14v⟩
    · intro hmem
      rcases hmem with ((((⟨hC, hl, hh, h1, h14, hs, ht⟩ | ⟨hC, hl, hh, h1, h14, hs, ht⟩) |
        ⟨hC, hl, hh, h1, h14, hs, ht⟩) | ⟨hC, hl, hh, h1, h14, hs, ht⟩) |
        ⟨hC, hl, hh, h1, h14, hs, ht⟩) | ⟨hC, hl, hh, h1, h14, hs, ht⟩
      all_goals exact ⟨hC, hl, hh, h1, h14, by rw [hs, ht]; decide⟩
  -- 6. Edge-set injectivity and canonical representative for every Hamiltonian `15`-cycle!
  have hedges_card : (lpCanonicalHamCycles.map lpCycleEdgeFinset).toFinset.card = 160 := by
    have hmap_nd : (lpCanonicalHamCycles.map lpCycleEdgeFinset).Nodup := by
      rw [List.nodup_map_iff_inj_on hnodup]
      intro C₁ hC₁ C₂ hC₂ heq
      exact lpCycleEdgeFinset_inj_canonical ((hcanon_iff C₁).mpr hC₁) ((hcanon_iff C₂).mpr hC₂) heq
    rw [List.toFinset_card_of_nodup hmap_nd, List.length_map, hlen160]
  refine ⟨hlen160, hnodup, ⟨lpPaths12_length, lpPaths13_length, by rw [lpPaths12_length, lpPaths13_length]⟩,
    hcanon_iff, hedges_card, ?_⟩
  intro C hC hClen
  -- Rotate `C` to start at `0`, then reverse+rotate if needed so `C₀[1] < C₀[14]`!
  have h0_in : (0 : Fin 15) ∈ C := by
    have huniv : C.toFinset = Finset.univ :=
      Finset.eq_univ_of_card C.toFinset (by rw [List.toFinset_card_of_nodup hC.2.1, hClen]; simp)
    exact List.mem_toFinset.mp (huniv.symm ▸ Finset.mem_univ 0)
  obtain ⟨r, hr, hCr⟩ := List.getElem_of_mem h0_in
  let R := C.rotate r
  have hR_cyc : IsSimpleCycle LinePetersen R := hC.rotate r
  have hR_len : R.length = 15 := by simp [R, hClen]
  have hR_head : R.head? = some 0 := by
    cases hReq : R with
    | nil => simp [hReq] at hR_len
    | cons a _ =>
      simp only [List.head?_cons, Option.some.injEq]
      have h0 : R[0]'(by omega) = a := by simp [hReq]
      rw [← h0, List.getElem_rotate]
      have : (0 + r) % C.length = r := by simpa using Nat.mod_eq_of_lt hr
      trans C[r]'hr
      · congr 1
      · exact hCr
  have hR_edges : lpCycleEdgeFinset R = lpCycleEdgeFinset C := lpCycleEdgeFinset_rotate C r
  have hR1_ne_14 : R[1]'(by omega) ≠ R[14]'(by omega) := fun h => by
    have := (List.Nodup.getElem_inj_iff hR_cyc.2.1).mp h; omega
  have hex : ∃ C₀, C₀ ∈ lpCanonicalHamCycles ∧ lpCycleEdgeFinset C = lpCycleEdgeFinset C₀ := by
    by_cases hlt : (R[1]'(by omega)).1 < (R[14]'(by omega)).1
    · refine ⟨R, (hcanon_iff R).mp ⟨hR_cyc, hR_len, hR_head, by omega, by omega, hlt⟩, hR_edges.symm⟩
    · let R' := R.reverse.rotate 14
      have hR'_cyc : IsSimpleCycle LinePetersen R' := hR_cyc.reverse.rotate 14
      have hR'_len : R'.length = 15 := by simp [R', hR_len]
      have hR'_edges : lpCycleEdgeFinset R' = lpCycleEdgeFinset C := by
        rw [lpCycleEdgeFinset_rotate, lpCycleEdgeFinset_reverse, hR_edges]
      have hidx_eq : ∀ {L : List (Fin 15)} {a b : ℕ} (_ : a = b) (ha : a < L.length) (hb : b < L.length),
          L[a]'ha = L[b]'hb := by rintro L a _ rfl _ _; rfl
      have hR0 : R[0]'(by omega) = 0 := by
        dsimp only [R]
        rw [List.getElem_rotate]
        have hmod : (0 + r) % C.length = r := by simpa using Nat.mod_eq_of_lt hr
        exact (hidx_eq hmod _ _).trans hCr
      have hR'_0 : R'[0]'(by omega) = R[0]'(by omega) := by
        dsimp only [R']
        rw [List.getElem_rotate, List.getElem_reverse]
        exact hidx_eq (by simp only [List.length_reverse, hR_len]) _ _
      have hR'_1 : R'[1]'(by omega) = R[14]'(by omega) := by
        dsimp only [R']
        rw [List.getElem_rotate, List.getElem_reverse]
        exact hidx_eq (by simp only [List.length_reverse, hR_len]) _ _
      have hR'_14 : R'[14]'(by omega) = R[1]'(by omega) := by
        dsimp only [R']
        rw [List.getElem_rotate, List.getElem_reverse]
        exact hidx_eq (by simp only [List.length_reverse, hR_len]) _ _
      have hR'_head : R'.head? = some 0 := by
        rw [List.head?_eq_some_head (by intro h; rw [h] at hR'_len; simp at hR'_len),
          Option.some.injEq, List.head_eq_getElem_zero, hR'_0, hR0]
      have hlt' : (R'[1]'(by omega)).1 < (R'[14]'(by omega)).1 := by
        rw [hR'_1, hR'_14]
        have : (R[1]'(by omega)).1 ≠ (R[14]'(by omega)).1 := fun h => hR1_ne_14 (Fin.ext h)
        omega
      refine ⟨R', (hcanon_iff R').mp ⟨hR'_cyc, hR'_len, hR'_head, by omega, by omega, hlt'⟩, hR'_edges.symm⟩
  obtain ⟨C₀, hC₀_mem, hC₀_eq⟩ := hex
  refine ⟨C₀, ⟨hC₀_mem, hC₀_eq⟩, fun C₁ ⟨hC₁_mem, hC₁_eq⟩ => ?_⟩
  exact lpCycleEdgeFinset_inj_canonical ((hcanon_iff C₁).mpr hC₁_mem) ((hcanon_iff C₀).mpr hC₀_mem)
    (hC₁_eq.symm.trans hC₀_eq)

end LinePetersenGraph

/-! ## Section 5: Coxeter Graph (`n = 28, c ≥ 27`) & Truncated Coxeter (`n = 84, c ≥ 81`) -/

section CoxeterGraph

theorem coxeterAdjBool_symm (u v : Fin 28) : coxeterAdjBool u v = coxeterAdjBool v u := by
  decide +revert

theorem coxeterAdjBool_irrefl (u : Fin 28) : coxeterAdjBool u u = false := by
  simp [coxeterAdjBool]

theorem coxeter_adj_iff (u v : Fin 28) :
    Coxeter.Adj u v ↔ coxeterAdjBool u v = true := by
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rwa [coxeterAdjBool_symm] at h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    simp [coxeterAdjBool_irrefl] at h

theorem coxeter_isCubic : IsCubic Coxeter := by
  decide

/-- Explicit `27`-cycle witness in `Coxeter`. -/
def coxeterCycle27 : List (Fin 28) :=
  [1, 2, 3, 4, 5, 6, 27, 13, 8, 10, 24, 17, 20, 16, 23, 9, 11, 25, 18, 14, 21, 7, 12, 26, 19, 15, 22]

/-- Explicit `28`-vertex Hamiltonian path witness in `Coxeter`. -/
def coxeterPath28 : List (Fin 28) :=
  [0, 1, 2, 3, 4, 5, 6, 27, 13, 8, 22, 15, 19, 26, 12, 10, 24, 17, 20, 16, 23, 9, 7, 21, 14, 18, 25, 11]

/-- **Theorem 2A Application to Coxeter (`n = 28 → 84`, `c = 27 → 81`):**
Certifies `27 ≤ c(Coxeter)`, `lp_V(Coxeter) = 28`, and via Theorem 2A:
`81 ≤ c(T(Coxeter))`, `c(Coxeter) = 27 → c(T(Coxeter)) = 81`, and `IsTraceable (T(Coxeter))`! -/
theorem coxeter_and_truncCoxeter_invariants :
    Fintype.card Coxeter.Dart = 84 ∧
    27 ≤ circumference Coxeter ∧
    81 ≤ circumference (TriangleTruncation Coxeter) ∧
    (circumference Coxeter = 27 → circumference (TriangleTruncation Coxeter) = 81) ∧
    IsTraceable Coxeter ∧
    IsTraceable (TriangleTruncation Coxeter) := by
  have hcyc27 : HasCycleOfLength Coxeter 27 := ⟨coxeterCycle27, by decide, rfl⟩
  have hpath28 : IsTraceable Coxeter := ⟨coxeterPath28, by decide, rfl⟩
  refine ⟨?_, hcyc27.le_circumference, ?_, ?_, hpath28, ?_⟩
  · rw [card_dart_of_isKRegular coxeter_isCubic]; decide
  · rw [cubic_truncation_circumference_eq_three_mul coxeter_isCubic]
    have := hcyc27.le_circumference; omega
  · intro h27
    rw [cubic_truncation_circumference_eq_three_mul coxeter_isCubic, h27]
  · exact (cubic_truncation_isTraceable_iff coxeter_isCubic).mpr hpath28

end CoxeterGraph

/-! ## Section 6: Prong 2B Healing Contrast Witnesses (`G17` Heals vs Bridged `B14` Fails) -/

section HealingContrastWitnesses

theorem g17AdjBool_symm (u v : Fin 17) : g17AdjBool u v = g17AdjBool v u := by
  decide +revert

theorem g17AdjBool_irrefl (u : Fin 17) : g17AdjBool u u = false := by
  simp [g17AdjBool]

theorem g17_adj_iff (u v : Fin 17) :
    G17.Adj u v ↔ g17AdjBool u v = true := by
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rwa [g17AdjBool_symm] at h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    simp [g17AdjBool_irrefl] at h

theorem g17_heals_under_cliqueReplacement :
    IsKRegular G17 4 ∧ Fintype.card G17.Dart = 68 ∧ IsHamiltonian (CliqueReplacement G17) := by
  have hreg : IsKRegular G17 4 := by decide
  have hconn : G17.Connected := by
    -- Prove reachability from `0` separately for each vertex of `G17`.
    have hreach0 : ∀ v : Fin 17, G17.Reachable 0 v := by
      intro v
      -- Explicit 2-step or 1-step reachability from `0`!
      fin_cases v
      · exact Reachable.refl _
      · exact SimpleGraph.Adj.reachable (by decide : G17.Adj 0 1)
      · exact SimpleGraph.Adj.reachable (by decide : G17.Adj 0 2)
      · exact (SimpleGraph.Adj.reachable (by decide : G17.Adj 0 1)).trans (SimpleGraph.Adj.reachable (by decide : G17.Adj 1 3))
      · exact (SimpleGraph.Adj.reachable (by decide : G17.Adj 0 2)).trans (SimpleGraph.Adj.reachable (by decide : G17.Adj 2 4))
      · exact (SimpleGraph.Adj.reachable (by decide : G17.Adj 0 2)).trans (SimpleGraph.Adj.reachable (by decide : G17.Adj 2 5))
      · exact (SimpleGraph.Adj.reachable (by decide : G17.Adj 0 2)).trans (SimpleGraph.Adj.reachable (by decide : G17.Adj 2 6))
      · exact SimpleGraph.Adj.reachable (by decide : G17.Adj 0 7)
      · exact (SimpleGraph.Adj.reachable (by decide : G17.Adj 0 1)).trans (SimpleGraph.Adj.reachable (by decide : G17.Adj 1 8))
      · exact (SimpleGraph.Adj.reachable (by decide : G17.Adj 0 7)).trans (SimpleGraph.Adj.reachable (by decide : G17.Adj 7 9))
      · exact (SimpleGraph.Adj.reachable (by decide : G17.Adj 0 7)).trans (SimpleGraph.Adj.reachable (by decide : G17.Adj 7 10))
      · exact (SimpleGraph.Adj.reachable (by decide : G17.Adj 0 7)).trans (SimpleGraph.Adj.reachable (by decide : G17.Adj 7 11))
      · exact SimpleGraph.Adj.reachable (by decide : G17.Adj 0 12)
      · exact (SimpleGraph.Adj.reachable (by decide : G17.Adj 0 1)).trans (SimpleGraph.Adj.reachable (by decide : G17.Adj 1 13))
      · exact (SimpleGraph.Adj.reachable (by decide : G17.Adj 0 12)).trans (SimpleGraph.Adj.reachable (by decide : G17.Adj 12 14))
      · exact (SimpleGraph.Adj.reachable (by decide : G17.Adj 0 12)).trans (SimpleGraph.Adj.reachable (by decide : G17.Adj 12 15))
      · exact (SimpleGraph.Adj.reachable (by decide : G17.Adj 0 12)).trans (SimpleGraph.Adj.reachable (by decide : G17.Adj 12 16))
    exact ⟨fun u v => (hreach0 u).symm.trans (hreach0 v)⟩
  refine ⟨hreg, by rw [card_dart_of_isKRegular hreg]; decide, ?_⟩
  exact cliqueReplacement_even_regular_hamiltonian (m := 2) le_rfl hconn hreg

theorem b14AdjBool_symm (u v : Fin 14) : b14AdjBool u v = b14AdjBool v u := by
  decide +revert

theorem b14AdjBool_irrefl (u : Fin 14) : b14AdjBool u u = false := by
  simp [b14AdjBool]

theorem b14_adj_iff (u v : Fin 14) :
    B14.Adj u v ↔ b14AdjBool u v = true := by
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rwa [b14AdjBool_symm] at h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    simp [b14AdjBool_irrefl] at h

/-- **Non-Healing Connected `5`-Regular Contrast Witness (`B14`):**
By construction `B14` is connected with bridge `(0, 7)`. The theorem proves that `B14` is
`5`-regular with `70` darts, that `B14` is not supereulerian and that `CliqueReplacement B14`
is not Hamiltonian. -/
theorem b14_bridged_not_hamiltonian :
    IsKRegular B14 5 ∧ Fintype.card B14.Dart = 70 ∧
    ¬ IsSupereulerian B14 ∧ ¬ IsHamiltonian (CliqueReplacement B14) := by
  have hreg : IsKRegular B14 5 := by decide
  have hnot_sup : ¬ IsSupereulerian B14 := by
    rintro ⟨H, hHB, hHconn, hHeven⟩
    classical
    have hHeven' : ∀ v : Fin 14, Even (H.degree v) := (allEvenDegree_iff H).mp hHeven
    let A : Finset (Fin 14) := Finset.univ.filter (fun v : Fin 14 => v.1 < 7)
    -- In `B14`, the ONLY edge crossing `A` is `s(0, 7)`!
    have hbd_B14 : edgeBoundary B14 A = {s(0, 7)} := by
      change edgeBoundary B14 (Finset.univ.filter (fun v : Fin 14 => v.1 < 7)) = {s(0, 7)}
      decide
    -- Since `H ≤ B14`, `edgeBoundary H A ⊆ {s(0, 7)}`.
    have hbd_sub : edgeBoundary H A ⊆ {s(0, 7)} := by
      rw [← hbd_B14]
      intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [mem_edgeBoundary_mk] at he ⊢
        exact ⟨hHB he.1, he.2⟩
    -- Since `H` is connected and `0 ∈ A`, `7 ∉ A`, `edgeBoundary H A` is nonempty, hence `= {s(0, 7)}`!
    have hbd_ne : (edgeBoundary H A).Nonempty := by
      obtain ⟨p⟩ := hHconn 0 7
      have hcross : ∀ {x y : Fin 14} (q : H.Walk x y), x ∈ A → y ∉ A →
          ∃ a ∈ A, ∃ b ∉ A, H.Adj a b := by
        intro x y q
        induction q with
        | nil => intro hx hy; exact absurd hx hy
        | @cons x y z hxy _ ih =>
          intro hx hz
          by_cases hy : y ∈ A
          · exact ih hy hz
          · exact ⟨x, hx, y, hy, hxy⟩
      obtain ⟨a, ha, b, hb, hab⟩ := hcross p (by simp [A]) (by simp [A])
      exact ⟨s(a, b), mem_edgeBoundary_mk.mpr ⟨hab, Or.inl ⟨ha, hb⟩⟩⟩
    have hbd_card : (edgeBoundary H A).card = 1 := by
      have hle := Finset.card_le_card hbd_sub
      have hpos := Finset.card_pos.mpr hbd_ne
      simp at hle; omega
    -- Yet summing even `H.degree v` over `v ∈ A` gives `∑_{v ∈ A} H.degree v = 2 * |E(H[A])| + |∂_H(A)|`,
    -- which forces `|∂_H(A)|` to be EVEN, contradicting `|∂_H(A)| = 1`!
    have hsum_even : Even (∑ v ∈ A, H.degree v) := by
      have h1 : ∀ S : Finset (Fin 14), (∀ v ∈ S, Even (H.degree v)) → Even (∑ v ∈ S, H.degree v) := by
        intro S
        induction S using Finset.induction_on with
        | empty => intro _; exact ⟨0, rfl⟩
        | insert a s ha ih =>
          intro hall
          rw [Finset.sum_insert ha]
          obtain ⟨x, hx⟩ := hall a (Finset.mem_insert_self a s)
          obtain ⟨y, hy⟩ := ih (fun v hv => hall v (Finset.mem_insert_of_mem hv))
          exact ⟨x + y, by omega⟩
      exact h1 A (fun v _ => hHeven' v)
    have hsplit : ∑ v ∈ A, H.degree v =
        ∑ v ∈ A, (H.neighborFinset v ∩ A).card + ∑ v ∈ A, (H.neighborFinset v \ A).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      exact (Finset.card_inter_add_card_sdiff (H.neighborFinset v) A).symm
    have hin_even : Even (∑ v ∈ A, (H.neighborFinset v ∩ A).card) := by
      -- Induced subgraph `H.induce A` has handshaking sum `= 2 * |E(H[A])|`!
      let HA := H.induce (A : Set (Fin 14))
      have hdeg_eq : ∑ v ∈ A, (H.neighborFinset v ∩ A).card = ∑ x : (A : Set (Fin 14)), HA.degree x := by
        rw [← Finset.sum_coe_sort A (fun v => (H.neighborFinset v ∩ A).card)]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_inter.mp hw).2⟩) ?_ ?_ ?_
        · intro w hw
          exact (SimpleGraph.mem_neighborFinset HA x ⟨w, (Finset.mem_inter.mp hw).2⟩).mpr
            ((SimpleGraph.mem_neighborFinset H x.1 w).mp (Finset.mem_inter.mp hw).1)
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro y hy
          exact ⟨y.1, Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset H x.1 y.1).mpr ((SimpleGraph.mem_neighborFinset HA x y).mp hy),
             y.2⟩, rfl⟩
      rw [hdeg_eq, SimpleGraph.sum_degrees_eq_twice_card_edges]
      exact ⟨HA.edgeFinset.card, by ring⟩
    rw [sum_sdiff_neighbors_eq_edgeBoundary, hbd_card] at hsplit
    obtain ⟨a, ha⟩ := hsum_even
    obtain ⟨b, hb⟩ := hin_even
    omega
  refine ⟨hreg, by rw [card_dart_of_isKRegular hreg]; decide, hnot_sup, ?_⟩
  rw [cliqueReplacement_hamiltonian_iff_supereulerian (by omega) hreg (by decide)]
  exact hnot_sup

end HealingContrastWitnesses

end LovaszVT
