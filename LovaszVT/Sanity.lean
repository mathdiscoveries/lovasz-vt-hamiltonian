/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import LovaszVT

public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Kernel Sanity Tests & Hypothesis-Satisfiability / Binder-Inhabitation Checks for `LovaszVT`

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Every test below is a named `theorem` with zero `sorry` and zero `native_decide`, depending solely
on `{propext, Classical.choice, Quot.sound}`:
1. Canonical `∃ b₁, …, ∃ bₙ, True` checks for all `32` binder-bearing compared theorems in
   `Challenge.lean`: `23` hypothesis-satisfiability witnesses for compared theorems carrying
   propositional hypotheses, and `9` binder-inhabitation checks for compared theorems whose
   binders (including head-unfolded definitions such as `IsCubic`, `IsKRegular`, and
   `IsVertexTransitive`) carry only domain/type parameters without propositional hypotheses.
2. Affirmative AND negative (`¬ …`, `≠`, `… → False`) definition tests exercising every `def` and
   `abbrev` in `Challenge.lean`.
3. Targeted false-strengthening refutations covering the Theorem 1 arithmetic envelope `bNew(1125)`
   (not a graph witness: for non-Hamiltonian finite connected vertex-transitive simple graphs of
   order `n` at least three and circumference `t`, the identity term `t` exceeds the minimum
   intersection `k` of two longest cycles with different vertex sets, so orbit averaging gives
   `k * n < t^2` and a strict graph inequality; no theorem here states this) as well as
   concrete checks on the Petersen truncation multiplier, Coxeter circumference, and the degree
   of `GenPetersen 11 2`.
-/

@[expose] public section

namespace LovaszVT.Sanity

open Finset SimpleGraph LovaszVT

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

/-! ## Helper Concrete Graphs & Dihedral Group `D_5 ≤ S_5` -/

def path3 : SimpleGraph (Fin 3) where
  Adj u v := u ≠ v ∧ (((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)) ∨ ((v = 0 ∧ u = 1) ∨ (v = 1 ∧ u = 2)))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelPath3 : DecidableRel path3.Adj :=
  fun u v => inferInstanceAs (Decidable
    (u ≠ v ∧ (((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)) ∨ ((v = 0 ∧ u = 1) ∨ (v = 1 ∧ u = 2)))))

private def d5Fn (a : Fin 5) (b : Fin 2) (x : Fin 5) : Fin 5 :=
  if b.1 = 0 then ⟨(x.1 + a.1) % 5, Nat.mod_lt _ (by omega)⟩
  else ⟨(a.1 + 5 - x.1) % 5, Nat.mod_lt _ (by omega)⟩

private def sanityPetC₁ : List (Fin 10) := [0, 1, 2, 3, 4, 9, 6, 8, 5]
private def sanityPetC₂ : List (Fin 10) := [1, 0, 4, 3, 2, 7, 5, 8, 6]

/-! ## Section 1: Hypothesis-Satisfiability Witnesses (23) & Binder-Inhabitation Checks (9) -/

theorem menger_vertex_transversal_nonvacuous :
    ∃ (V : Type), ∃ _ : Fintype V, ∃ _ : DecidableEq V, ∃ G : SimpleGraph V,
      ∃ A B : Finset V, ∃ k : ℕ, ∃ _ : (∀ S : Finset V, IsABSeparator G A B S → k ≤ S.card),
        True :=
  ⟨Fin 1, inferInstance, inferInstance, ⊥, ∅, ∅, 0, fun _ _ => Nat.zero_le _, trivial⟩

theorem transitive_hitting_card_mul_ge_nonvacuous :
    ∃ (V : Type), ∃ _ : Fintype V, ∃ _ : DecidableEq V, ∃ G : SimpleGraph V,
      ∃ _ : Nonempty V, ∃ _ : IsVertexTransitive G, ∃ A B : Finset V, ∃ r : ℕ,
      ∃ _ : (∀ σ : G ≃g G, r ≤ (A ∩ B.image σ).card), True :=
  ⟨Fin 10, inferInstance, inferInstance, Petersen, inferInstance, petersen_isVertexTransitive,
    ∅, ∅, 0, fun _ => Nat.zero_le _, trivial⟩

theorem vt_three_connected_nonvacuous :
    ∃ (V : Type), ∃ _ : Fintype V, ∃ _ : DecidableEq V, ∃ G : SimpleGraph V,
      ∃ _ : DecidableRel G.Adj, ∃ _ : G.Connected, ∃ _ : IsVertexTransitive G,
      ∃ _ : (∀ v : V, 3 ≤ G.degree v), True :=
  ⟨Fin 10, inferInstance, inferInstance, Petersen, inferInstance, petersen_connected,
    petersen_isVertexTransitive, fun v => le_of_eq (petersen_isCubic v).symm, trivial⟩

theorem two_longest_cycles_inter_ge_three_nonvacuous :
    ∃ (V : Type), ∃ _ : Fintype V, ∃ _ : DecidableEq V, ∃ G : SimpleGraph V,
      ∃ _ : DecidableRel G.Adj, ∃ _ : IsKVertexConnected G 3,
      ∃ C₁ C₂ : List V, ∃ _ : IsSimpleCycle G C₁, ∃ _ : IsSimpleCycle G C₂,
      ∃ _ : C₁.length = circumference G, ∃ _ : C₂.length = circumference G,
      ∃ _ : C₁.toFinset ≠ C₂.toFinset, True := by
  have h3 : IsKVertexConnected Petersen 3 :=
    vt_three_connected petersen_connected petersen_isVertexTransitive (fun v => le_of_eq (petersen_isCubic v).symm)
  have hne : sanityPetC₁.toFinset ≠ sanityPetC₂.toFinset := by
    intro h
    have h7 : (7 : Fin 10) ∈ sanityPetC₁.toFinset :=
      h.symm ▸ List.mem_toFinset.mpr (by decide : (7 : Fin 10) ∈ sanityPetC₂)
    exact absurd (List.mem_toFinset.mp h7) (by decide)
  exact ⟨Fin 10, inferInstance, inferInstance, Petersen, inferInstance, h3,
    sanityPetC₁, sanityPetC₂, by decide, by decide, by rw [petersen_circumference_eq_nine]; rfl,
    by rw [petersen_circumference_eq_nine]; rfl, hne, trivial⟩

theorem exists_refined_separator_hit_ge_two_nonvacuous :
    ∃ (V : Type), ∃ _ : Fintype V, ∃ _ : DecidableEq V, ∃ G : SimpleGraph V,
      ∃ _ : DecidableRel G.Adj, ∃ _ : IsKVertexConnected G 3,
      ∃ C₁ C₂ : List V, ∃ _ : IsSimpleCycle G C₁, ∃ _ : IsSimpleCycle G C₂,
      ∃ _ : C₁.length = circumference G, ∃ _ : C₂.length = circumference G,
      ∃ _ : C₁.toFinset ≠ C₂.toFinset,
      ∃ _ : (∀ D₁ D₂ : List V, IsSimpleCycle G D₁ → IsSimpleCycle G D₂ →
        D₁.length = circumference G → D₂.length = circumference G →
        D₁.toFinset ≠ D₂.toFinset →
        (C₁.toFinset ∩ C₂.toFinset).card ≤ (D₁.toFinset ∩ D₂.toFinset).card), True := by
  have h3 : IsKVertexConnected Petersen 3 :=
    vt_three_connected petersen_connected petersen_isVertexTransitive (fun v => le_of_eq (petersen_isCubic v).symm)
  have hne : sanityPetC₁.toFinset ≠ sanityPetC₂.toFinset := by
    intro h
    have h7 : (7 : Fin 10) ∈ sanityPetC₁.toFinset :=
      h.symm ▸ List.mem_toFinset.mpr (by decide : (7 : Fin 10) ∈ sanityPetC₂)
    exact absurd (List.mem_toFinset.mp h7) (by decide)
  have hmin : ∀ D₁ D₂ : List (Fin 10), IsSimpleCycle Petersen D₁ → IsSimpleCycle Petersen D₂ →
      D₁.length = circumference Petersen → D₂.length = circumference Petersen →
      D₁.toFinset ≠ D₂.toFinset →
      (sanityPetC₁.toFinset ∩ sanityPetC₂.toFinset).card ≤ (D₁.toFinset ∩ D₂.toFinset).card := by
    intro D₁ D₂ hD₁ hD₂ hl₁ hl₂ _
    have hc12 : (sanityPetC₁.toFinset ∩ sanityPetC₂.toFinset).card = 8 := by
      have hc1 : sanityPetC₁.toFinset.card = 9 := by
        rw [List.toFinset_card_of_nodup (by decide)]; rfl
      have hc2 : sanityPetC₂.toFinset.card = 9 := by
        rw [List.toFinset_card_of_nodup (by decide)]; rfl
      have hunion : sanityPetC₁.toFinset ∪ sanityPetC₂.toFinset = Finset.univ := by
        ext x
        simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_univ, iff_true]
        fin_cases x <;> decide
      have hie := Finset.card_union_add_card_inter sanityPetC₁.toFinset sanityPetC₂.toFinset
      rw [hunion, hc1, hc2, Finset.card_univ, Fintype.card_fin] at hie
      omega
    have hd1 : D₁.toFinset.card = 9 := by
      rw [List.toFinset_card_of_nodup hD₁.2.1, hl₁, petersen_circumference_eq_nine]
    have hd2 : D₂.toFinset.card = 9 := by
      rw [List.toFinset_card_of_nodup hD₂.2.1, hl₂, petersen_circumference_eq_nine]
    have hu : (D₁.toFinset ∪ D₂.toFinset).card ≤ 10 := by
      simpa using Finset.card_le_univ (D₁.toFinset ∪ D₂.toFinset)
    have hie := Finset.card_union_add_card_inter D₁.toFinset D₂.toFinset
    omega
  exact ⟨Fin 10, inferInstance, inferInstance, Petersen, inferInstance, h3,
    sanityPetC₁, sanityPetC₂, by decide, by decide, by rw [petersen_circumference_eq_nine]; rfl,
    by rw [petersen_circumference_eq_nine]; rfl, hne, hmin, trivial⟩

theorem theorem1A_universal_3c5_ge_5n3_nonvacuous :
    ∃ (V : Type), ∃ _ : Fintype V, ∃ _ : DecidableEq V, ∃ G : SimpleGraph V,
      ∃ _ : DecidableRel G.Adj, ∃ _ : G.Connected, ∃ _ : IsVertexTransitive G,
      ∃ _ : 3 ≤ Fintype.card V, True :=
  ⟨Fin 10, inferInstance, inferInstance, Petersen, inferInstance, petersen_connected,
    petersen_isVertexTransitive, by decide, trivial⟩

theorem theorem1A_unique_equality_1125_nonvacuous :
    ∃ k n t : ℕ, ∃ _ : 3 ≤ k, ∃ _ : 1 ≤ n, ∃ _ : 1 ≤ t,
      ∃ _ : k * n ≤ t ^ 2, ∃ _ : 2 * n ≤ sElem k * t, True :=
  ⟨5, 1125, 75, by decide, by decide, by decide, by decide, by decide, trivial⟩

theorem cubic_truncation_circumference_eq_three_mul_nonvacuous :
    ∃ (V : Type), ∃ _ : Fintype V, ∃ _ : DecidableEq V, ∃ G : SimpleGraph V,
      ∃ _ : DecidableRel G.Adj, ∃ _ : Nonempty V, ∃ _ : IsCubic G, True :=
  ⟨Fin 10, inferInstance, inferInstance, Petersen, inferInstance, inferInstance,
    petersen_isCubic, trivial⟩

theorem cubic_truncation_isHamiltonian_iff_nonvacuous :
    ∃ (V : Type), ∃ _ : Fintype V, ∃ _ : DecidableEq V, ∃ G : SimpleGraph V,
      ∃ _ : DecidableRel G.Adj, ∃ _ : Nonempty V, ∃ _ : IsCubic G, True :=
  ⟨Fin 10, inferInstance, inferInstance, Petersen, inferInstance, inferInstance,
    petersen_isCubic, trivial⟩

theorem cubic_truncation_longestPathOrder_eq_three_mul_nonvacuous :
    ∃ (V : Type), ∃ _ : Fintype V, ∃ _ : DecidableEq V, ∃ G : SimpleGraph V,
      ∃ _ : DecidableRel G.Adj, ∃ _ : Nonempty V, ∃ _ : IsCubic G, True :=
  ⟨Fin 10, inferInstance, inferInstance, Petersen, inferInstance, inferInstance,
    petersen_isCubic, trivial⟩

theorem cubic_truncation_isTraceable_iff_nonvacuous :
    ∃ (V : Type), ∃ _ : Fintype V, ∃ _ : DecidableEq V, ∃ G : SimpleGraph V,
      ∃ _ : DecidableRel G.Adj, ∃ _ : Nonempty V, ∃ _ : IsCubic G, True :=
  ⟨Fin 10, inferInstance, inferInstance, Petersen, inferInstance, inferInstance,
    petersen_isCubic, trivial⟩

theorem petersen_isCubic_nonvacuous : ∃ _ : Fin 10, True :=
  ⟨0, trivial⟩

theorem petersen_isVertexTransitive_nonvacuous : ∃ _ : Fin 10, ∃ _ : Fin 10, True :=
  ⟨0, 1, trivial⟩

theorem coxeter_isVertexTransitive_nonvacuous : ∃ _ : Fin 28, ∃ _ : Fin 28, True :=
  ⟨0, 21, trivial⟩

theorem cliqueReplacement_hamiltonian_iff_supereulerian_nonvacuous :
    ∃ (V : Type), ∃ _ : Fintype V, ∃ _ : DecidableEq V, ∃ G : SimpleGraph V,
      ∃ _ : DecidableRel G.Adj, ∃ d : ℕ, ∃ _ : 3 ≤ d, ∃ _ : IsKRegular G d,
      ∃ _ : 2 ≤ Fintype.card V, True :=
  ⟨Fin 10, inferInstance, inferInstance, Petersen, inferInstance, 3, le_rfl,
    petersen_isCubic, by decide, trivial⟩

theorem cliqueReplacement_even_regular_hamiltonian_nonvacuous :
    ∃ (V : Type), ∃ _ : Fintype V, ∃ _ : DecidableEq V, ∃ G : SimpleGraph V,
      ∃ _ : DecidableRel G.Adj, ∃ m : ℕ, ∃ _ : 2 ≤ m, ∃ _ : G.Connected,
      ∃ _ : IsKRegular G (2 * m), True :=
  ⟨Fin 15, inferInstance, inferInstance, LinePetersen, inferInstance, 2, le_rfl,
    linePetersen_connected, linePetersen_isKRegular_four, trivial⟩

theorem mader_vt_edge_connectivity_nonvacuous :
    ∃ (V : Type), ∃ _ : Fintype V, ∃ _ : DecidableEq V, ∃ G : SimpleGraph V,
      ∃ _ : DecidableRel G.Adj, ∃ d : ℕ, ∃ _ : G.Connected, ∃ _ : IsVertexTransitive G,
      ∃ _ : IsKRegular G d, ∃ A : Finset V, ∃ _ : A.Nonempty, ∃ _ : A ≠ Finset.univ, True := by
  have hne : ({0} : Finset (Fin 10)) ≠ Finset.univ := by
    intro h
    have h1 : (1 : Fin 10) ∈ ({0} : Finset (Fin 10)) := h.symm ▸ Finset.mem_univ (1 : Fin 10)
    rw [Finset.mem_singleton] at h1
    exact absurd h1 (by decide)
  exact ⟨Fin 10, inferInstance, inferInstance, Petersen, inferInstance, 3, petersen_connected,
    petersen_isVertexTransitive, petersen_isCubic, {0}, Finset.singleton_nonempty 0, hne, trivial⟩

theorem exists_two_edge_disjoint_spanning_trees_nonvacuous :
    ∃ (V : Type), ∃ _ : Fintype V, ∃ _ : DecidableEq V, ∃ _ : Nonempty V,
      ∃ G : SimpleGraph V, ∃ _ : DecidableRel G.Adj, ∃ _ : IsKEdgeCutConnected G 4, True :=
  ⟨Fin 15, inferInstance, inferInstance, inferInstance, LinePetersen, inferInstance,
    mader_vt_edge_connectivity linePetersen_connected linePetersen_isVertexTransitive
      linePetersen_isKRegular_four, trivial⟩

theorem jaeger_supereulerian_of_two_spanning_trees_nonvacuous :
    ∃ (V : Type), ∃ _ : Fintype V, ∃ G T₁ T₂ : SimpleGraph V,
      ∃ _ : T₁ ≤ G, ∃ _ : T₂ ≤ G, ∃ _ : T₁.IsTree, ∃ _ : T₂.IsTree,
      ∃ _ : Disjoint T₁.edgeSet T₂.edgeSet, True := by
  obtain ⟨T₁, T₂, h1, h2, ht1, ht2, hd⟩ := exists_two_edge_disjoint_spanning_trees LinePetersen
    (mader_vt_edge_connectivity linePetersen_connected linePetersen_isVertexTransitive
      linePetersen_isKRegular_four)
  exact ⟨Fin 15, inferInstance, LinePetersen, T₁, T₂, h1, h2, ht1, ht2, hd, trivial⟩

theorem vt_deg_ge_four_cliqueReplacement_hamiltonian_nonvacuous :
    ∃ (V : Type), ∃ _ : Fintype V, ∃ _ : DecidableEq V, ∃ G : SimpleGraph V,
      ∃ _ : DecidableRel G.Adj, ∃ d : ℕ, ∃ _ : 4 ≤ d, ∃ _ : G.Connected,
      ∃ _ : IsVertexTransitive G, ∃ _ : IsKRegular G d, True :=
  ⟨Fin 15, inferInstance, inferInstance, LinePetersen, inferInstance, 4, le_rfl,
    linePetersen_connected, linePetersen_isVertexTransitive, linePetersen_isKRegular_four, trivial⟩

theorem cliqueReplacement_aut_equiv_nonvacuous :
    ∃ (V : Type), ∃ _ : Fintype V, ∃ _ : DecidableEq V, ∃ G : SimpleGraph V,
      ∃ _ : DecidableRel G.Adj, ∃ _ : (∀ v : V, 3 ≤ G.degree v), True :=
  ⟨Fin 10, inferInstance, inferInstance, Petersen, inferInstance,
    fun v => le_of_eq (petersen_isCubic v).symm, trivial⟩

theorem cliqueReplacement_isVertexTransitive_iff_isArcTransitive_nonvacuous :
    ∃ (V : Type), ∃ _ : Fintype V, ∃ _ : DecidableEq V, ∃ G : SimpleGraph V,
      ∃ _ : DecidableRel G.Adj, ∃ _ : (∀ v : V, 3 ≤ G.degree v), True :=
  ⟨Fin 10, inferInstance, inferInstance, Petersen, inferInstance,
    fun v => le_of_eq (petersen_isCubic v).symm, trivial⟩

theorem s5_no_regular_subgroup_order_10_nonvacuous :
    ∃ R : Subgroup (Equiv.Perm (Fin 5)), ∃ _ : Nat.card R = 10, True := by
  have hd5_inj : ∀ (a : Fin 5) (b : Fin 2), Function.Injective (d5Fn a b) := by decide
  let d5Perm : Fin 5 → Fin 2 → Equiv.Perm (Fin 5) := fun a b =>
    Equiv.ofBijective (d5Fn a b) (Finite.injective_iff_bijective.mp (hd5_inj a b))
  have hmul : ∀ (a₁ a₂ : Fin 5) (b₁ b₂ : Fin 2),
      ∃ (a₃ : Fin 5) (b₃ : Fin 2), d5Perm a₁ b₁ * d5Perm a₂ b₂ = d5Perm a₃ b₃ := by
    intro a₁ a₂ b₁ b₂
    have h : ∀ (a₁ a₂ : Fin 5) (b₁ b₂ : Fin 2),
        ∃ (a₃ : Fin 5) (b₃ : Fin 2), ∀ x : Fin 5, d5Fn a₁ b₁ (d5Fn a₂ b₂ x) = d5Fn a₃ b₃ x := by
      decide
    obtain ⟨a₃, b₃, h3⟩ := h a₁ a₂ b₁ b₂
    exact ⟨a₃, b₃, Equiv.ext h3⟩
  have hinv : ∀ (a : Fin 5) (b : Fin 2),
      ∃ (a' : Fin 5) (b' : Fin 2), (d5Perm a b)⁻¹ = d5Perm a' b' := by
    intro a b
    have h : ∀ (a : Fin 5) (b : Fin 2),
        ∃ (a' : Fin 5) (b' : Fin 2), ∀ x : Fin 5, d5Fn a b (d5Fn a' b' x) = x := by
      decide
    obtain ⟨a', b', h'⟩ := h a b
    have hprod : d5Perm a b * d5Perm a' b' = 1 := Equiv.ext h'
    refine ⟨a', b', ?_⟩
    calc (d5Perm a b)⁻¹ = (d5Perm a b)⁻¹ * (d5Perm a b * d5Perm a' b') := by rw [hprod, mul_one]
      _ = d5Perm a' b' := by group
  have hone : d5Perm 0 0 = 1 := Equiv.ext (by decide : ∀ x : Fin 5, d5Fn 0 0 x = x)
  let R : Subgroup (Equiv.Perm (Fin 5)) :=
    { carrier := {σ | ∃ (a : Fin 5) (b : Fin 2), σ = d5Perm a b}
      mul_mem' := by rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩; exact hmul a₁ a₂ b₁ b₂
      one_mem' := ⟨0, 0, hone.symm⟩
      inv_mem' := by rintro _ ⟨a, b, rfl⟩; exact hinv a b }
  have hcard : Nat.card R = 10 := by
    let f : Fin 5 × Fin 2 → R := fun p => ⟨d5Perm p.1 p.2, p.1, p.2, rfl⟩
    have hinj : Function.Injective f := by
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
      have h0 : d5Fn a₁ b₁ 0 = d5Fn a₂ b₂ 0 := congrArg (fun g : R => g.1 0) heq
      have h1 : d5Fn a₁ b₁ 1 = d5Fn a₂ b₂ 1 := congrArg (fun g : R => g.1 1) heq
      have hdec : ∀ (a₁ a₂ : Fin 5) (b₁ b₂ : Fin 2),
          d5Fn a₁ b₁ 0 = d5Fn a₂ b₂ 0 → d5Fn a₁ b₁ 1 = d5Fn a₂ b₂ 1 → a₁ = a₂ ∧ b₁ = b₂ := by
        decide
      obtain ⟨ha, hb⟩ := hdec a₁ a₂ b₁ b₂ h0 h1
      exact Prod.ext ha hb
    have hsurj : Function.Surjective f := by
      rintro ⟨σ, a, b, rfl⟩
      exact ⟨(a, b), rfl⟩
    rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact ⟨R, hcard, trivial⟩

theorem s5_no_subgroup_order_30_nonvacuous :
    ∃ _ : Subgroup (Equiv.Perm (Fin 5)), True :=
  ⟨⊥, trivial⟩

theorem group336_no_subgroup_order_28_or_84_nonvacuous :
    ∃ (G : Type), ∃ _ : Group G, ∃ _ : Fintype G, ∃ _ : Fintype.card G = 336,
      ∃ _ : (∀ P : Sylow 7 G, Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) = 42),
      ∃ _ : Subgroup G, True := by
  let : Fintype (AutGroup Coxeter) := Fintype.ofFinite _
  have hG : Fintype.card (AutGroup Coxeter) = 336 := by
    rw [← Nat.card_eq_fintype_card]; exact coxeter_aut_card_eq_336
  exact ⟨AutGroup Coxeter, inferInstance, inferInstance, hG,
    coxeter_sylow7_normalizer_card_eq_42, ⊥, trivial⟩

theorem coxeter_sylow7_normalizer_card_eq_42_nonvacuous :
    ∃ _ : Sylow 7 (AutGroup Coxeter), True := by
  let : Fintype (AutGroup Coxeter) := Fintype.ofFinite _
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 7 (AutGroup Coxeter)))
  exact ⟨P, trivial⟩

theorem genPetersen_isCubic_nonvacuous :
    ∃ n k : ℕ, ∃ _ : 3 ≤ n, ∃ _ : 1 ≤ k, ∃ _ : 2 * k < n, ∃ _ : Fin (2 * n), True :=
  ⟨5, 2, by decide, by decide, by decide, 0, trivial⟩

theorem genPetersen_alspach_iso_exists_nonvacuous : ∃ _ : ℕ, True :=
  ⟨0, trivial⟩

theorem gp_fgw_alspach_arithmetic_collision_nonvacuous : ∃ _ : ℕ, True :=
  ⟨0, trivial⟩

theorem linePetersen_isKRegular_four_nonvacuous : ∃ _ : Fin 15, True :=
  ⟨0, trivial⟩

theorem linePetersen_isVertexTransitive_nonvacuous : ∃ _ : Fin 15, ∃ _ : Fin 15, True :=
  ⟨0, 1, trivial⟩

theorem linePetersen_hamilton_connected_nonvacuous :
    ∃ u v : Fin 15, ∃ _ : u ≠ v, True :=
  ⟨0, 1, by decide, trivial⟩

/-! ## Section 2: Affirmative & Negative Definition Tests Covering Every `Challenge.lean` Definition -/

theorem sanity_IsVertexTransitive_pos : IsVertexTransitive Petersen :=
  petersen_isVertexTransitive

theorem sanity_IsVertexTransitive_neg : ¬ IsVertexTransitive path3 := by
  intro hvt
  obtain ⟨σ, hσ⟩ := hvt 0 1
  have hd := degree_map_iso σ 0
  rw [hσ] at hd
  have h0 : path3.degree 0 = 1 := by decide
  have h1 : path3.degree 1 = 2 := by decide
  omega

theorem sanity_IsKRegular_pos : IsKRegular LinePetersen 4 :=
  linePetersen_isKRegular_four

theorem sanity_IsKRegular_neg : ¬ IsKRegular Petersen 4 := by
  intro h
  have h1 := h 0
  have h2 := petersen_isCubic 0
  omega

theorem sanity_IsCubic_pos : IsCubic Petersen :=
  petersen_isCubic

theorem sanity_IsCubic_neg : ¬ IsCubic LinePetersen := by
  intro h
  have h1 := h 0
  have h2 := linePetersen_isKRegular_four 0
  omega

theorem sanity_IsSimpleCycle_pos : IsSimpleCycle Petersen [0, 1, 2, 3, 4] := by
  decide

theorem sanity_IsSimpleCycle_neg : ¬ IsSimpleCycle Petersen [0, 1] := by
  decide

theorem sanity_IsSimplePath_pos : IsSimplePath Petersen [0, 1, 2] := by
  decide

theorem sanity_IsSimplePath_neg : ¬ IsSimplePath Petersen [] := by
  decide

theorem sanity_HasCycleOfLength_pos : HasCycleOfLength Petersen 5 :=
  petersen_girth_five.2.2

theorem sanity_HasCycleOfLength_neg : ¬ HasCycleOfLength Petersen 10 :=
  petersen_not_hamiltonian

theorem sanity_HasPathOfLength_pos : HasPathOfLength Petersen 10 :=
  ⟨[0, 1, 2, 3, 4, 9, 6, 8, 5, 7], by decide, rfl⟩

theorem sanity_HasPathOfLength_neg : ¬ HasPathOfLength Petersen 11 := by
  rintro ⟨L, hL, hlen⟩
  have := hL.length_le_card
  simp at this
  omega

theorem sanity_circumference_pos : circumference Petersen = 9 :=
  petersen_circumference_eq_nine

theorem sanity_circumference_neg : circumference Petersen ≠ 10 := by
  rw [petersen_circumference_eq_nine]
  decide

theorem sanity_longestPathOrder_pos : longestPathOrder Petersen = 10 :=
  petersen_longestPathOrder_eq_ten

theorem sanity_longestPathOrder_neg : longestPathOrder Petersen ≠ 9 := by
  rw [petersen_longestPathOrder_eq_ten]
  decide

theorem sanity_IsHamiltonian_pos : IsHamiltonian LinePetersen :=
  linePetersen_isHamiltonian

theorem sanity_IsHamiltonian_neg : ¬ IsHamiltonian Petersen :=
  petersen_not_hamiltonian

theorem sanity_IsTraceable_pos : IsTraceable Coxeter :=
  coxeter_and_truncCoxeter_exact.2.2.2.2.2.1

theorem sanity_IsTraceable_neg : ¬ IsTraceable G26 :=
  g26_not_traceable

theorem sanity_AutGroup_pos : Nat.card (AutGroup Coxeter) = 336 :=
  coxeter_aut_card_eq_336

theorem sanity_AutGroup_neg : Nat.card (AutGroup Coxeter) ≠ 335 := by
  rw [coxeter_aut_card_eq_336]
  decide

theorem sanity_IsArcTransitive_pos : IsArcTransitive (⊥ : SimpleGraph (Fin 1)) :=
  fun d => False.elim d.adj

theorem sanity_IsArcTransitive_neg : ¬ IsArcTransitive path3 := by
  intro harc
  let d₁ : path3.Dart := ⟨(0, 1), by decide⟩
  let d₂ : path3.Dart := ⟨(1, 0), by decide⟩
  obtain ⟨σ, hfst, _⟩ := harc d₁ d₂
  have hd := degree_map_iso σ 0
  change path3.degree (σ 0) = path3.degree 0 at hd
  rw [show σ 0 = 1 from hfst] at hd
  have h0 : path3.degree 0 = 1 := by decide
  have h1 : path3.degree 1 = 2 := by decide
  omega

theorem sanity_IsCayleyGraph_pos : IsCayleyGraph (⊥ : SimpleGraph (Fin 1)) := by
  refine ⟨⊥, fun u v => ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩, fun σ hσ hne => ?_⟩
  exact absurd (Subgroup.mem_bot.mp hσ) hne

theorem sanity_IsCayleyGraph_neg : ¬ IsCayleyGraph Petersen :=
  petersen_not_cayley

theorem sanity_cycleEdgeFinset_pos :
    (cycleEdgeFinset ([0, 1, 2, 3, 4] : List (Fin 10))).card = 5 := by
  change ((Finset.univ : Finset (Fin 5)).image fun i : Fin 5 =>
    s(([0, 1, 2, 3, 4] : List (Fin 10))[i.1],
      ([0, 1, 2, 3, 4] : List (Fin 10))[(i.1 + 1) % 5]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)))).card = 5
  have hinj : Function.Injective (fun i : Fin 5 =>
      s(([0, 1, 2, 3, 4] : List (Fin 10))[i.1],
        ([0, 1, 2, 3, 4] : List (Fin 10))[(i.1 + 1) % 5]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)))) := by
    intro i j heq
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | (dsimp only at heq; rw [Sym2.eq_iff] at heq; exact absurd heq (by decide))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

theorem sanity_cycleEdgeFinset_neg :
    (cycleEdgeFinset ([0, 1, 2, 3, 4] : List (Fin 10))).card ≠ 4 := by
  rw [sanity_cycleEdgeFinset_pos]
  decide

theorem sanity_IsABPath_pos : IsABPath Petersen {0} {1} [0, 1] :=
  ⟨by decide, by decide, Finset.mem_singleton_self 0, Finset.mem_singleton_self 1⟩

theorem sanity_IsABPath_neg : ¬ IsABPath Petersen {0} {2} [0, 1] := by
  rintro ⟨_, _, _, h⟩
  change (1 : Fin 10) ∈ ({2} : Finset (Fin 10)) at h
  rw [Finset.mem_singleton] at h
  exact absurd h (by decide)

theorem sanity_IsABSeparator_pos : IsABSeparator Petersen {0} {1} {0} :=
  fun P ⟨_, hne, hh, _⟩ => ⟨P.head hne, List.head_mem hne, hh⟩

theorem sanity_IsABSeparator_neg : ¬ IsABSeparator Petersen {0} {1} ∅ := by
  intro h
  obtain ⟨_, _, hv⟩ := h [0, 1] sanity_IsABPath_pos
  exact Finset.notMem_empty _ hv

theorem sanity_IsKVertexConnected_pos : IsKVertexConnected Petersen 3 :=
  vt_three_connected petersen_connected petersen_isVertexTransitive
    (fun v => le_of_eq (petersen_isCubic v).symm)

theorem sanity_IsKVertexConnected_neg : ¬ IsKVertexConnected Petersen 10 := by
  intro h
  have := h.1
  simp at this

theorem sanity_sElem_pos : sElem 3 = 9 ∧ sElem 4 = 18 ∧ sElem 5 = 30 := by
  decide

theorem sanity_sElem_neg : sElem 3 ≠ 12 := by
  decide

theorem sanity_ceilSqrt_pos : ceilSqrt 0 = 0 ∧ ceilSqrt 10 = 4 := by
  refine ⟨by simp [ceilSqrt], le_antisymm (le_ceilSqrt_iff.mpr (by norm_num)) ?_⟩
  by_contra hlt
  have hle : ceilSqrt 10 ≤ 3 := by omega
  have := le_ceilSqrt_iff.mp hle
  omega

theorem sanity_ceilSqrt_neg : ceilSqrt 10 ≠ 3 := by
  rw [sanity_ceilSqrt_pos.2]
  decide

theorem sanity_ceilDiv_pos : ceilDiv 128 9 = 15 := by
  decide

theorem sanity_ceilDiv_neg : ceilDiv 128 9 ≠ 14 := by
  decide

theorem sanity_babaiBound_pos : babaiBound 64 = 14 :=
  theorem1A_babai_crossover_64.2.2.1

theorem sanity_babaiBound_neg : babaiBound 64 ≠ 15 := by
  rw [theorem1A_babai_crossover_64.2.2.1]
  decide

theorem sanity_newCand_pos : newCand 64 3 = 15 := by
  have hcs : ceilSqrt (3 * 64) = 14 := by
    apply le_antisymm (le_ceilSqrt_iff.mpr (by norm_num))
    by_contra hlt
    have hle : ceilSqrt (3 * 64) ≤ 13 := by omega
    have := le_ceilSqrt_iff.mp hle
    omega
  unfold newCand ceilDiv
  rw [sElem_three, hcs]
  norm_num

theorem sanity_newCand_neg : newCand 64 3 ≠ 14 := by
  rw [sanity_newCand_pos]
  decide

theorem sanity_devosCand_pos : devosCand 445 3 = 38 := by
  have hcs : ceilSqrt (3 * 445) = 37 := by
    apply le_antisymm (le_ceilSqrt_iff.mpr (by norm_num))
    by_contra hlt
    have hle : ceilSqrt (3 * 445) ≤ 36 := by omega
    have := le_ceilSqrt_iff.mp hle
    omega
  unfold devosCand ceilDiv
  rw [hcs]
  norm_num

theorem sanity_devosCand_neg : devosCand 445 3 ≠ 37 := by
  rw [sanity_devosCand_pos]
  decide

theorem sanity_bNew_pos : bNew 64 = 15 :=
  theorem1A_babai_crossover_64.2.1

theorem sanity_bNew_neg : bNew 64 ≠ 14 := by
  rw [theorem1A_babai_crossover_64.2.1]
  decide

theorem sanity_bDevos_pos : bDevos 445 = 38 :=
  theorem1A_devos_crossover_445.2.1

theorem sanity_bDevos_neg : bDevos 445 ≠ 37 := by
  rw [theorem1A_devos_crossover_445.2.1]
  decide

theorem sanity_CliqueReplacement_pos : IsHamiltonian (CliqueReplacement G17) :=
  g17_nonhamiltonian_heals_under_cliqueReplacement.2.2.2.2.2

theorem sanity_CliqueReplacement_neg : ¬ IsHamiltonian (CliqueReplacement B14) :=
  b14_bridged_not_hamiltonian.2.2.2

theorem sanity_TriangleTruncation_pos : circumference (TriangleTruncation Petersen) = 27 :=
  truncPetersen_invariants.2.1

theorem sanity_TriangleTruncation_neg : ¬ IsHamiltonian (TriangleTruncation Petersen) :=
  truncPetersen_invariants.2.2.1

theorem sanity_AllEvenDegree_pos : AllEvenDegree LinePetersen :=
  (allEvenDegree_iff LinePetersen).mpr (fun v => ⟨2, by rw [linePetersen_isKRegular_four v]⟩)

theorem sanity_AllEvenDegree_neg : ¬ AllEvenDegree Petersen := by
  intro h
  have h0 := ((allEvenDegree_iff Petersen).mp h) 0
  rw [petersen_isCubic 0] at h0
  obtain ⟨k, hk⟩ := h0
  omega

theorem sanity_IsSupereulerian_pos : IsSupereulerian G26 :=
  g26_nontraceable_heals_under_cliqueReplacement.2.2.2.1

theorem sanity_IsSupereulerian_neg : ¬ IsSupereulerian B14 :=
  b14_bridged_not_hamiltonian.2.2.1

theorem sanity_edgeBoundary_pos : (edgeBoundary Petersen {0}).card = 3 := by
  rw [edgeBoundary_singleton, petersen_isCubic 0]

theorem sanity_edgeBoundary_neg : (edgeBoundary Petersen {0}).card ≠ 2 := by
  rw [edgeBoundary_singleton, petersen_isCubic 0]
  decide

theorem sanity_IsKEdgeCutConnected_pos : IsKEdgeCutConnected Petersen 3 :=
  mader_vt_edge_connectivity petersen_connected petersen_isVertexTransitive petersen_isCubic

theorem sanity_IsKEdgeCutConnected_neg : ¬ IsKEdgeCutConnected Petersen 4 := by
  intro h
  have hne : ({0} : Finset (Fin 10)) ≠ Finset.univ := by
    intro heq
    have h1 : (1 : Fin 10) ∈ ({0} : Finset (Fin 10)) := heq.symm ▸ Finset.mem_univ (1 : Fin 10)
    rw [Finset.mem_singleton] at h1
    exact absurd h1 (by decide)
  have h0 := h {0} (Finset.singleton_nonempty 0) hne
  rw [edgeBoundary_singleton, petersen_isCubic 0] at h0
  omega

theorem sanity_gpAdjBool_pos : gpAdjBool 5 2 0 1 = true := by decide
theorem sanity_gpAdjBool_neg : gpAdjBool 5 2 0 2 ≠ true := by decide

theorem sanity_GenPetersen_pos : (GenPetersen 5 2).Adj 0 1 := by decide
theorem sanity_GenPetersen_neg : ¬ (GenPetersen 5 2).Adj 0 2 := by decide

theorem sanity_Petersen_pos : Petersen.Adj 0 5 := by decide
theorem sanity_Petersen_neg : ¬ Petersen.Adj 0 2 := by decide

theorem sanity_petersenEdgeList_pos : petersenEdgeList 0 = (0, 1) := rfl
theorem sanity_petersenEdgeList_neg : petersenEdgeList 0 ≠ (0, 2) := by decide

theorem sanity_lpAdjBool_pos : lpAdjBool 0 1 = true := by decide
theorem sanity_lpAdjBool_neg : lpAdjBool 0 5 ≠ true := by decide

theorem sanity_LinePetersen_pos : LinePetersen.Adj 0 1 := by decide
theorem sanity_LinePetersen_neg : ¬ LinePetersen.Adj 0 5 := by decide

theorem sanity_coxeterAdjBool_pos : coxeterAdjBool 0 1 = true := by decide
theorem sanity_coxeterAdjBool_neg : coxeterAdjBool 0 2 ≠ true := by decide

theorem sanity_Coxeter_pos : Coxeter.Adj 0 21 := by decide
theorem sanity_Coxeter_neg : ¬ Coxeter.Adj 21 22 := by decide

theorem sanity_g17AdjBool_pos : g17AdjBool 0 1 = true := by decide
theorem sanity_g17AdjBool_neg : g17AdjBool 2 7 ≠ true := by decide

theorem sanity_G17_pos : G17.Adj 0 2 := by decide
theorem sanity_G17_neg : ¬ G17.Adj 2 7 := by decide

theorem sanity_b14AdjBool_pos : b14AdjBool 0 7 = true := by decide
theorem sanity_b14AdjBool_neg : b14AdjBool 1 7 ≠ true := by decide

theorem sanity_B14_pos : B14.Adj 0 7 := by decide
theorem sanity_B14_neg : ¬ B14.Adj 1 7 := by decide

theorem sanity_g26AdjBool_pos : g26AdjBool 0 2 = true := by decide
theorem sanity_g26AdjBool_neg : g26AdjBool 2 8 ≠ true := by decide

theorem sanity_G26_pos : G26.Adj 0 2 := by decide
theorem sanity_G26_neg : ¬ G26.Adj 2 8 := by decide

/-! ## Section 3: Arithmetic-Envelope & Mutant-Refutation Tests

Note on the first two checks (`sanity_theorem1A_strict_ineq_refuted`,
`sanity_theorem1A_coeff_6_refuted`): both substitute the arithmetic envelope `bNew 1125 = 75`
(which attains `5 * 1125^3 = 3 * 75^5`) rather than an actual graph circumference `c(G)`.
The equality tuple `(k, n, t) = (5, 1125, 75)` is NOT a graph witness: for non-Hamiltonian finite
connected vertex-transitive simple graphs `G` of order `n` at least three with `t = c(G)`, the
identity term `t` exceeds the minimum intersection `k` of two longest cycles with different vertex
sets, so orbit averaging gives `k * n < t^2` and a strict inequality `5 * n^3 < 3 * c(G)^5`.
No theorem here states this strictness. -/

-- Arithmetic-envelope check at `n = 1125` (`bNew 1125 = 75`, not a graph witness):
theorem sanity_theorem1A_strict_ineq_refuted :
    ¬ (5 * 1125 ^ 3 < 3 * (bNew 1125) ^ 5) := by
  rw [theorem1A_babai_crossover_64.2.2.2.2.2.2.2.1]
  decide

-- Arithmetic-envelope coefficient check at `n = 1125` (`bNew 1125 = 75`, not a graph witness):
theorem sanity_theorem1A_coeff_6_refuted :
    ¬ (6 * 1125 ^ 3 ≤ 3 * (bNew 1125) ^ 5) := by
  rw [theorem1A_babai_crossover_64.2.2.2.2.2.2.2.1]
  decide

theorem sanity_truncPetersen_four_mul_refuted :
    circumference (TriangleTruncation Petersen) ≠ 4 * circumference Petersen := by
  rw [truncPetersen_invariants.2.1, petersen_circumference_eq_nine]
  decide

theorem sanity_coxeter_circumference_not_28 : circumference Coxeter ≠ 28 := by
  rw [coxeter_and_truncCoxeter_exact.2.2.2.1]
  decide

theorem sanity_gp11_not_four_regular : ¬ IsKRegular (GenPetersen 11 2) 4 := by
  intro h
  have h1 := h 0
  have h2 := genPetersen_isCubic (n := 11) (k := 2) (by decide) (by decide) (by decide) 0
  omega

end LovaszVT.Sanity
