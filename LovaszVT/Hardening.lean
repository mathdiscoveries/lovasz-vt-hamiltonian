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
public import LovaszVT.NonCayleyExtremals
public import Mathlib.GroupTheory.Sylow

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SimpRw
public import Mathlib.Tactic.SplitIfs

/-!
# Max-Compared-Lean Hardening for `LovaszVT`

Generated and checked by AI systems.

Closes the six non-census claims left outside the initial formalization:
1. **Clique-Replacement Automorphism & Arc-Transitivity Scope:**
   For every finite simple graph `G` of minimum degree `≥ 3`,
   `AutGroup (CliqueReplacement G) ≃* AutGroup G` and
   `IsVertexTransitive (CliqueReplacement G) ↔ IsArcTransitive G`.
2. **Constructive Healing Contrast Witnesses (`G17` & `G26`):**
   - `g17_not_hamiltonian`, `g17_circumference_eq_12`,
     `g17_nonhamiltonian_heals_under_cliqueReplacement` (`G17` is non-Hamiltonian with `c = 12`
     and heals to a `68`-cycle in `CliqueReplacement G17`).
   - `G26 : SimpleGraph (Fin 26)` (`5`-regular, connected, non-traceable by Chvátal's bound,
     supereulerian via a connected `4`-regular spanning subgraph, healing to a `130`-cycle in
     `CliqueReplacement G26`).
3. **Unconditional Non-Hamiltonicity & Exact Circumference of `Coxeter` (`n = 28`) and
   `TriangleTruncation Coxeter` (`n = 84`):**
   Pure-kernel proof of `¬ IsHamiltonian Coxeter`, `circumference Coxeter = 27`,
   `circumference (TriangleTruncation Coxeter) = 81`, and
   `¬ IsHamiltonian (TriangleTruncation Coxeter)`.
4. **Graph-Level Non-Cayleyness of All Four Nontrivial Sporadic VT Graphs:**
   - `petersen_not_cayley`, `truncPetersen_not_cayley` via `AutGroup Petersen →* Equiv.Perm (Fin 5)`.
   - `coxeter_isVertexTransitive`, `coxeter_aut_card_eq_336`, `coxeter_sylow7_normalizer_card_eq_42`,
     `coxeter_not_cayley`, `truncCoxeter_not_cayley`.
5. **Implementation-Independent Palomar Wrappers:**
   - `genPetersen_alspach_iso_exists`
   - `linePetersen_undirected_hamCycle_card_eq_160`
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

/-! ## Section 1: Clique-Replacement Automorphism Equivalence & Arc-Transitivity Scope -/

section CliqueReplacementSymmetry

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- In `CliqueReplacement G` for a graph with minimum degree `≥ 3`, two adjacent darts share a
common neighbor if and only if they lie in the same vertex clique fiber `C_v`. -/
theorem cliqueReplacement_same_fiber_iff_common_neighbor
    (hdeg : ∀ v : V, 3 ≤ G.degree v) {d₁ d₂ : G.Dart}
    (hadj : (CliqueReplacement G).Adj d₁ d₂) :
    d₁.fst = d₂.fst ↔
      ∃ w : G.Dart, (CliqueReplacement G).Adj d₁ w ∧ (CliqueReplacement G).Adj d₂ w := by
  constructor
  · intro hfst
    have hcard : 3 ≤ (dartFiber (G := G) d₁.fst).card := by
      rw [card_dartFiber]; exact hdeg d₁.fst
    have hd₁ : d₁ ∈ dartFiber (G := G) d₁.fst := mem_dartFiber.mpr rfl
    have hd₂ : d₂ ∈ (dartFiber (G := G) d₁.fst).erase d₁ :=
      Finset.mem_erase.mpr ⟨hadj.1.symm, mem_dartFiber.mpr hfst.symm⟩
    have hpos : 0 < (((dartFiber (G := G) d₁.fst).erase d₁).erase d₂).card := by
      rw [Finset.card_erase_of_mem hd₂, Finset.card_erase_of_mem hd₁]
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_erase, mem_dartFiber] at hw
    obtain ⟨hw2, hw1, hwfst⟩ := hw
    exact ⟨w, ⟨Ne.symm hw1, Or.inl hwfst.symm⟩, ⟨Ne.symm hw2, Or.inl (hfst.symm.trans hwfst.symm)⟩⟩
  · rintro ⟨w, h1, h2⟩
    rcases hadj.2 with hfst | hsymm
    · exact hfst
    · exfalso
      have hfst_ne : d₁.fst ≠ d₂.fst := by
        rw [hsymm]
        exact d₂.snd_ne_fst
      rcases h1.2 with h1f | h1s
      · rcases h2.2 with h2f | h2s
        · exact hfst_ne (h1f.trans h2f.symm)
        · have : w = d₁ := by rw [hsymm, h2s, Dart.symm_symm]
          exact h1.1 this.symm
      · have : w = d₂ := by rw [← Dart.symm_symm d₂, ← hsymm, h1s, Dart.symm_symm]
        exact h2.1 this.symm

/-- Every automorphism of `CliqueReplacement G` (`δ(G) ≥ 3`) preserves vertex fibers. -/
theorem cliqueReplacement_aut_preserves_fst
    (hdeg : ∀ v : V, 3 ≤ G.degree v) (φ : AutGroup (CliqueReplacement G))
    {d₁ d₂ : G.Dart} (hfst : d₁.fst = d₂.fst) :
    (φ.1 d₁).fst = (φ.1 d₂).fst := by
  by_cases heq : d₁ = d₂
  · rw [heq]
  · have hadj : (CliqueReplacement G).Adj d₁ d₂ := ⟨heq, Or.inl hfst⟩
    have hadj' : (CliqueReplacement G).Adj (φ.1 d₁) (φ.1 d₂) := (φ.2 d₁ d₂).mpr hadj
    obtain ⟨w, hw1, hw2⟩ := (cliqueReplacement_same_fiber_iff_common_neighbor hdeg hadj).mp hfst
    exact (cliqueReplacement_same_fiber_iff_common_neighbor hdeg hadj').mpr
      ⟨φ.1 w, (φ.2 d₁ w).mpr hw1, (φ.2 d₂ w).mpr hw2⟩

/-- Every automorphism of `CliqueReplacement G` (`δ(G) ≥ 3`) commutes with dart reversal `symm`. -/
theorem cliqueReplacement_aut_map_symm
    (hdeg : ∀ v : V, 3 ≤ G.degree v) (φ : AutGroup (CliqueReplacement G)) (d : G.Dart) :
    φ.1 d.symm = (φ.1 d).symm := by
  have hadj : (CliqueReplacement G).Adj d d.symm := ⟨d.symm_ne.symm, Or.inr d.symm_symm.symm⟩
  have hadj' : (CliqueReplacement G).Adj (φ.1 d) (φ.1 d.symm) := (φ.2 d d.symm).mpr hadj
  rcases hadj'.2 with hfst | hsymm
  · exfalso
    have hinv : (φ⁻¹.1 (φ.1 d)).fst = (φ⁻¹.1 (φ.1 d.symm)).fst :=
      cliqueReplacement_aut_preserves_fst hdeg φ⁻¹ hfst
    have h1 : φ⁻¹.1 (φ.1 d) = d := φ.1.symm_apply_apply d
    have h2 : φ⁻¹.1 (φ.1 d.symm) = d.symm := φ.1.symm_apply_apply d.symm
    rw [h1, h2] at hinv
    exact d.snd_ne_fst hinv.symm
  · exact ((congrArg (fun x : G.Dart => x.symm) hsymm).trans (Dart.symm_symm (φ.1 d.symm))).symm

/-- Lift an automorphism `σ : AutGroup G` to a permutation of `G.Dart`. -/
def cliqueReplacementLiftDart (σ : AutGroup G) (d : G.Dart) : G.Dart :=
  ⟨(σ.1 d.fst, σ.1 d.snd), (σ.2 d.fst d.snd).mpr d.adj⟩

/-- Lift `AutGroup G` to `AutGroup (CliqueReplacement G)`. -/
def cliqueReplacementLiftAut (σ : AutGroup G) : AutGroup (CliqueReplacement G) :=
  ⟨{ toFun := cliqueReplacementLiftDart σ
     invFun := cliqueReplacementLiftDart σ⁻¹
     left_inv := fun d => by
       apply Dart.ext; apply Prod.ext
       · exact σ.1.symm_apply_apply d.fst
       · exact σ.1.symm_apply_apply d.snd
     right_inv := fun d => by
       apply Dart.ext; apply Prod.ext
       · exact σ.1.apply_symm_apply d.fst
       · exact σ.1.apply_symm_apply d.snd },
   by
     intro d₁ d₂
     let liftP : Equiv.Perm G.Dart :=
       { toFun := cliqueReplacementLiftDart σ
         invFun := cliqueReplacementLiftDart σ⁻¹
         left_inv := fun d => by
           apply Dart.ext; apply Prod.ext
           · exact σ.1.symm_apply_apply d.fst
           · exact σ.1.symm_apply_apply d.snd
         right_inv := fun d => by
           apply Dart.ext; apply Prod.ext
           · exact σ.1.apply_symm_apply d.fst
           · exact σ.1.apply_symm_apply d.snd }
     have hsymm_eq : (liftP d₂).symm = liftP d₂.symm := by
       apply Dart.ext; apply Prod.ext <;> rfl
     change (liftP d₁ ≠ liftP d₂ ∧
       ((liftP d₁).fst = (liftP d₂).fst ∨ liftP d₁ = (liftP d₂).symm)) ↔
       (d₁ ≠ d₂ ∧ (d₁.fst = d₂.fst ∨ d₁ = d₂.symm))
     rw [hsymm_eq, liftP.injective.ne_iff, liftP.injective.eq_iff]
     change (d₁ ≠ d₂ ∧ (σ.1 d₁.fst = σ.1 d₂.fst ∨ d₁ = d₂.symm)) ↔
       (d₁ ≠ d₂ ∧ (d₁.fst = d₂.fst ∨ d₁ = d₂.symm))
     rw [σ.1.injective.eq_iff]⟩

/-- Explicit group isomorphism `AutGroup (CliqueReplacement G) ≃* AutGroup G` whenever every vertex
of `G` has degree at least `3` (Alspach–Dobson 2015). -/
noncomputable def cliqueReplacementAutEquiv
    (hdeg : ∀ v : V, 3 ≤ G.degree v) :
    AutGroup (CliqueReplacement G) ≃* AutGroup G := by
  classical
  have hex_dart : ∀ v : V, ∃ d : G.Dart, d.fst = v := by
    intro v
    have hpos : 0 < (dartFiber (G := G) v).card := by
      rw [card_dartFiber]; have := hdeg v; omega
    obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
    exact ⟨d, mem_dartFiber.mp hd⟩
  let pick : V → G.Dart := fun v => Classical.choose (hex_dart v)
  have hpick : ∀ v : V, (pick v).fst = v := fun v => Classical.choose_spec (hex_dart v)
  let descFn : AutGroup (CliqueReplacement G) → V → V := fun φ v => (φ.1 (pick v)).fst
  have hdesc_dart : ∀ (φ : AutGroup (CliqueReplacement G)) (d : G.Dart),
      (φ.1 d).fst = descFn φ d.fst := fun φ d =>
    cliqueReplacement_aut_preserves_fst hdeg φ (hpick d.fst).symm
  have hdesc_mul : ∀ (φ ψ : AutGroup (CliqueReplacement G)) (v : V),
      descFn (φ * ψ) v = descFn φ (descFn ψ v) := by
    intro φ ψ v
    change (φ.1 (ψ.1 (pick v))).fst = descFn φ (ψ.1 (pick v)).fst
    exact hdesc_dart φ (ψ.1 (pick v))
  have hdesc_one : ∀ v : V, descFn 1 v = v := by
    intro v; change (pick v).fst = v; exact hpick v
  let descPerm : AutGroup (CliqueReplacement G) → Equiv.Perm V := fun φ =>
    { toFun := descFn φ
      invFun := descFn φ⁻¹
      left_inv := fun v => by rw [← hdesc_mul, inv_mul_cancel, hdesc_one]
      right_inv := fun v => by rw [← hdesc_mul, mul_inv_cancel, hdesc_one] }
  have hdesc_adj : ∀ (φ : AutGroup (CliqueReplacement G)) (u v : V),
      G.Adj (descPerm φ u) (descPerm φ v) ↔ G.Adj u v := by
    intro φ u v
    constructor
    · intro huv
      let d : G.Dart := ⟨(descPerm φ u, descPerm φ v), huv⟩
      have hfst : (φ⁻¹.1 d).fst = u := by
        calc (φ⁻¹.1 d).fst = descFn φ⁻¹ d.fst := hdesc_dart φ⁻¹ d
          _ = descFn φ⁻¹ (descFn φ u) := rfl
          _ = descFn (φ⁻¹ * φ) u := (hdesc_mul φ⁻¹ φ u).symm
          _ = u := by rw [inv_mul_cancel, hdesc_one]
      have hsnd : (φ⁻¹.1 d).snd = v := by
        calc (φ⁻¹.1 d).snd = (φ⁻¹.1 d).symm.fst := rfl
          _ = (φ⁻¹.1 d.symm).fst := by rw [cliqueReplacement_aut_map_symm hdeg φ⁻¹ d]
          _ = descFn φ⁻¹ d.symm.fst := hdesc_dart φ⁻¹ d.symm
          _ = descFn φ⁻¹ (descFn φ v) := rfl
          _ = descFn (φ⁻¹ * φ) v := (hdesc_mul φ⁻¹ φ v).symm
          _ = v := by rw [inv_mul_cancel, hdesc_one]
      rw [← hfst, ← hsnd]
      exact (φ⁻¹.1 d).adj
    · intro huv
      let d : G.Dart := ⟨(u, v), huv⟩
      have hfst : (φ.1 d).fst = descPerm φ u := hdesc_dart φ d
      have hsnd : (φ.1 d).snd = descPerm φ v := by
        calc (φ.1 d).snd = (φ.1 d).symm.fst := rfl
          _ = (φ.1 d.symm).fst := by rw [cliqueReplacement_aut_map_symm hdeg φ d]
          _ = descFn φ d.symm.fst := hdesc_dart φ d.symm
          _ = descPerm φ v := rfl
      rw [← hfst, ← hsnd]
      exact (φ.1 d).adj
  let toAut : AutGroup (CliqueReplacement G) → AutGroup G :=
    fun φ => ⟨descPerm φ, hdesc_adj φ⟩
  refine
    { toFun := toAut
      invFun := cliqueReplacementLiftAut
      left_inv := fun φ => ?_
      right_inv := fun σ => ?_
      map_mul' := fun φ ψ => ?_ }
  · apply Subtype.ext; apply Equiv.ext; intro d
    apply Dart.ext; apply Prod.ext
    · change descFn φ d.fst = (φ.1 d).fst
      exact (hdesc_dart φ d).symm
    · change descFn φ d.snd = (φ.1 d).snd
      calc descFn φ d.snd = descFn φ d.symm.fst := rfl
        _ = (φ.1 d.symm).fst := (hdesc_dart φ d.symm).symm
        _ = (φ.1 d).symm.fst := by rw [cliqueReplacement_aut_map_symm hdeg φ d]
        _ = (φ.1 d).snd := rfl
  · apply Subtype.ext; apply Equiv.ext; intro v
    change σ.1 (pick v).fst = σ.1 v
    rw [hpick v]
  · apply Subtype.ext; apply Equiv.ext; intro v
    exact hdesc_mul φ ψ v

theorem cliqueReplacementAutEquiv_symm_eq (hdeg : ∀ v : V, 3 ≤ G.degree v) (σ : AutGroup G) :
    (cliqueReplacementAutEquiv hdeg).symm σ = cliqueReplacementLiftAut σ := rfl

end CliqueReplacementSymmetry

/-- **Theorem 3(3) Symmetry Scope (`cliqueReplacement_aut_equiv`; Alspach–Dobson 2015):**
For every finite simple graph `G` with minimum degree `≥ 3`, `Aut(K(G)) ≃* Aut(G)`. -/
theorem cliqueReplacement_aut_equiv {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, 3 ≤ G.degree v) :
    Nonempty (AutGroup (CliqueReplacement G) ≃* AutGroup G) :=
  ⟨cliqueReplacementAutEquiv hdeg⟩

/-- **Theorem 3(3) Vertex-Transitivity Scope (`cliqueReplacement_isVertexTransitive_iff_isArcTransitive`;
Alspach–Dobson 2015):**
For every finite simple graph `G` with minimum degree `≥ 3`, `CliqueReplacement G` is
vertex-transitive if and only if `G` is arc-transitive. -/
theorem cliqueReplacement_isVertexTransitive_iff_isArcTransitive {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, 3 ≤ G.degree v) :
    IsVertexTransitive (CliqueReplacement G) ↔ IsArcTransitive G := by
  constructor
  · intro hvt d₁ d₂
    obtain ⟨φiso, hφ⟩ := hvt d₁ d₂
    let φ : AutGroup (CliqueReplacement G) := ⟨φiso.toEquiv, fun _ _ => φiso.map_adj_iff⟩
    let σ := cliqueReplacementAutEquiv hdeg φ
    let σiso : G ≃g G := { toEquiv := σ.1, map_rel_iff' := fun {a b} => σ.2 a b }
    have hback : φ = cliqueReplacementLiftAut σ := by
      rw [← cliqueReplacementAutEquiv_symm_eq hdeg σ]
      exact ((cliqueReplacementAutEquiv hdeg).symm_apply_apply φ).symm
    have hfst : (φ.1 d₁).fst = σ.1 d₁.fst := by rw [hback]; rfl
    have hsnd : (φ.1 d₁).snd = σ.1 d₁.snd := by rw [hback]; rfl
    refine ⟨σiso, ?_, ?_⟩
    · calc σiso d₁.fst = σ.1 d₁.fst := rfl
        _ = (φ.1 d₁).fst := hfst.symm
        _ = d₂.fst := congrArg (fun d : G.Dart => d.fst) hφ
    · calc σiso d₁.snd = σ.1 d₁.snd := rfl
        _ = (φ.1 d₁).snd := hsnd.symm
        _ = d₂.snd := congrArg (fun d : G.Dart => d.snd) hφ
  · intro harc d₁ d₂
    obtain ⟨σiso, hfst, hsnd⟩ := harc d₁ d₂
    let σ : AutGroup G := ⟨σiso.toEquiv, fun _ _ => σiso.map_adj_iff⟩
    let φ := cliqueReplacementLiftAut σ
    refine ⟨{ toEquiv := φ.1, map_rel_iff' := fun {a b} => φ.2 a b }, ?_⟩
    apply Dart.ext; apply Prod.ext
    · exact hfst
    · exact hsnd

/-- For a finite nonempty simple graph `G` of minimum degree at least `3`, if `AutGroup G` has
no subgroup of order `Fintype.card G.Dart`, then `CliqueReplacement G` is not Cayley. -/
theorem cliqueReplacement_not_cayley_of_no_subgroup {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V]
    (hdeg : ∀ v : V, 3 ≤ G.degree v)
    (hno : ∀ R : Subgroup (AutGroup G), Nat.card R ≠ Fintype.card G.Dart) :
    ¬ IsCayleyGraph (CliqueReplacement G) := by
  intro hcay
  have : Nonempty G.Dart := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hpos : 0 < (dartFiber (G := G) v₀).card := by
      rw [card_dartFiber]; have := hdeg v₀; omega
    obtain ⟨d, _⟩ := Finset.card_pos.mp hpos
    exact ⟨d⟩
  obtain ⟨R, hRcard, _, _⟩ := hcay.exists_subgroup_card_eq
  let e := cliqueReplacementAutEquiv hdeg
  let R' : Subgroup (AutGroup G) := R.map e.toMonoidHom
  have hR'card : Nat.card R' = Fintype.card G.Dart := by
    rw [← hRcard]
    exact Nat.card_congr (Subgroup.equivMapOfInjective R e.toMonoidHom e.injective).symm
  exact hno R' hR'card

/-! ## Section 2: Constructive Healing Contrast Witnesses (`G17` & `G26`) -/

section HealingWitnessesHardening

/-- Lobe index map for `G17 \ {0, 1}`: separates `{2..6}`, `{7..11}`, `{12..16}`. -/
def g17Lobe (v : Fin 17) : Fin 3 :=
  if v.1 < 2 then 0 else ⟨(v.1 - 2) / 5, by omega⟩

/-- Explicit `12`-cycle witness in `G17`. -/
def g17Cycle12 : List (Fin 17) :=
  [0, 2, 4, 5, 6, 3, 1, 8, 9, 10, 11, 7]

/-- `G17` is not Hamiltonian (Chvátal `1`-toughness violation: `G17 - {0, 1}` has `3 > 2` lobes). -/
theorem g17_not_hamiltonian : ¬ IsHamiltonian G17 := by
  rintro ⟨C, hC, hClen⟩
  have hC17 : C.length = 17 := by simpa using hClen
  have hC_all : ∀ v : Fin 17, v ∈ C := by
    have huniv : C.toFinset = Finset.univ :=
      Finset.eq_univ_of_card C.toFinset (by rw [List.toFinset_card_of_nodup hC.2.1, hC17]; simp)
    intro v; exact List.mem_toFinset.mp (huniv.symm ▸ Finset.mem_univ v)
  let S : Finset (Fin 17) := {0, 1}
  have hsep : ∀ u v : Fin 17, u ∉ S → v ∉ S → G17.Adj u v → g17Lobe u = g17Lobe v := by
    decide
  have hvis : ∀ b : Fin 3, ∃ v ∈ C, v ∉ S ∧ g17Lobe v = b := by
    intro b
    fin_cases b
    · exact ⟨2, hC_all 2, by decide, by decide⟩
    · exact ⟨7, hC_all 7, by decide, by decide⟩
    · exact ⟨12, hC_all 12, by decide, by decide⟩
  have hle := cycle_blocks_le_cut_card (by omega : 2 ≤ 3) g17Lobe hsep hC hvis
  have hScard : S.card = 2 := by decide
  omega

/-- Exact circumference of `G17`: `c(G17) = 12`. -/
theorem g17_circumference_eq_12 : circumference G17 = 12 := by
  apply le_antisymm
  · rw [circumference_le_iff]
    intro C hC
    let S : Finset (Fin 17) := {0, 1}
    have hsep : ∀ u v : Fin 17, u ∉ S → v ∉ S → G17.Adj u v → g17Lobe u = g17Lobe v := by
      decide
    have hmiss : ∃ b : Fin 3, ∀ v ∈ C, v ∉ S → g17Lobe v ≠ b := by
      by_contra hall
      push Not at hall
      have hle := cycle_blocks_le_cut_card (by omega : 2 ≤ 3) g17Lobe hsep hC hall
      have hScard : S.card = 2 := by decide
      omega
    obtain ⟨b, hb⟩ := hmiss
    let avoided : Finset (Fin 17) := Finset.univ.filter (fun v => v ∉ S ∧ g17Lobe v = b)
    have hdisj : Disjoint C.toFinset avoided := by
      rw [Finset.disjoint_left]
      intro v hvC hvA
      obtain ⟨_, hvS, hvb⟩ := Finset.mem_filter.mp hvA
      exact hb v (List.mem_toFinset.mp hvC) hvS hvb
    have hcard_av : avoided.card = 5 := by
      fin_cases b <;> decide
    have hle17 : (C.toFinset ∪ avoided).card ≤ 17 := by
      simpa using Finset.card_le_univ (C.toFinset ∪ avoided)
    rw [Finset.card_union_of_disjoint hdisj, List.toFinset_card_of_nodup hC.2.1, hcard_av] at hle17
    omega
  · have h12 : HasCycleOfLength G17 12 := ⟨g17Cycle12, by decide, rfl⟩
    exact h12.le_circumference

/-- **Theorem 3(4) Even Healing Witness (`G17`):**
`G17` is `4`-regular, connected, non-Hamiltonian with exact circumference `12`, and heals under
`4`-clique replacement to a Hamiltonian graph on `68` vertices. -/
theorem g17_nonhamiltonian_heals_under_cliqueReplacement :
    IsKRegular G17 4 ∧ G17.Connected ∧ ¬ IsHamiltonian G17 ∧ circumference G17 = 12 ∧
    Fintype.card G17.Dart = 68 ∧ IsHamiltonian (CliqueReplacement G17) := by
  have h1 := g17_heals_under_cliqueReplacement
  have hconn : G17.Connected := by
    have hreach0 : ∀ v : Fin 17, G17.Reachable 0 v := by
      intro v; fin_cases v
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
  exact ⟨h1.1, hconn, g17_not_hamiltonian, g17_circumference_eq_12, h1.2.1, h1.2.2⟩

theorem g26AdjBool_symm (u v : Fin 26) : g26AdjBool u v = g26AdjBool v u := by
  decide +revert

theorem g26AdjBool_irrefl (u : Fin 26) : g26AdjBool u u = false := by
  simp [g26AdjBool]

theorem g26_adj_iff (u v : Fin 26) : G26.Adj u v ↔ g26AdjBool u v = true := by
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rwa [g26AdjBool_symm] at h
  · intro h
    refine ⟨?_, Or.inl h⟩
    rintro rfl
    simp [g26AdjBool_irrefl] at h

/-- Perfect matching removed from `G26` to yield a connected `4`-regular spanning subgraph `H26`. -/
def g26MatchBool (u v : Fin 26) : Bool :=
  if (u.1 == 0 && v.1 == 1) || (u.1 == 1 && v.1 == 0) then true
  else if u.1 < 2 || v.1 < 2 then false
  else
    let lu := (u.1 - 2) / 6
    let lv := (v.1 - 2) / 6
    let ou := (u.1 - 2) % 6
    let ov := (v.1 - 2) % 6
    (lu == lv) &&
      ((ou == 0 && ov == 2) || (ou == 2 && ov == 0) ||
       (ou == 1 && ov == 3) || (ou == 3 && ov == 1) ||
       (ou == 4 && ov == 5) || (ou == 5 && ov == 4))

/-- Connected `4`-regular spanning subgraph `H26 ≤ G26`. -/
def H26 : SimpleGraph (Fin 26) where
  Adj u v := u ≠ v ∧ ((g26AdjBool u v && !g26MatchBool u v) = true ∨
    (g26AdjBool v u && !g26MatchBool v u) = true)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelH26 : DecidableRel H26.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((g26AdjBool u v && !g26MatchBool u v) = true ∨
    (g26AdjBool v u && !g26MatchBool v u) = true)))

/-- Lobe index map for `G26 \ {0, 1}`: separates the `4` lobes `{2..7}`, `{8..13}`, `{14..19}`,
`{20..25}`. -/
def g26Lobe (v : Fin 26) : Fin 4 :=
  if v.1 < 2 then 0 else ⟨(v.1 - 2) / 6, by omega⟩

theorem g26_not_traceable : ¬ IsTraceable G26 := by
  rintro ⟨P, hP, hPlen⟩
  have hP26 : P.length = 26 := by simpa using hPlen
  have hP_all : ∀ v : Fin 26, v ∈ P := by
    have huniv : P.toFinset = Finset.univ :=
      Finset.eq_univ_of_card P.toFinset (by rw [List.toFinset_card_of_nodup hP.2.1, hP26]; simp)
    intro v; exact List.mem_toFinset.mp (huniv.symm ▸ Finset.mem_univ v)
  let S : Finset (Fin 26) := {0, 1}
  have hsep : ∀ u v : Fin 26, u ∉ S → v ∉ S → G26.Adj u v → g26Lobe u = g26Lobe v := by
    decide
  have hvis : ∀ b : Fin 4, ∃ v ∈ P, v ∉ S ∧ g26Lobe v = b := by
    intro b
    fin_cases b
    · exact ⟨2, hP_all 2, by decide, by decide⟩
    · exact ⟨8, hP_all 8, by decide, by decide⟩
    · exact ⟨14, hP_all 14, by decide, by decide⟩
    · exact ⟨20, hP_all 20, by decide, by decide⟩
  have hle := path_blocks_le_cut_card_add_one g26Lobe hsep hP hvis
  have hScard : S.card = 2 := by decide
  omega

/-- Prove `H26` connected by exhibiting routes from `0` to each of its `26` vertices. -/
theorem h26_connected : H26.Connected := by
  have hreach0 : ∀ v : Fin 26, H26.Reachable 0 v := by
    intro v
    have h02 : H26.Reachable 0 2 := SimpleGraph.Adj.reachable (by decide : H26.Adj 0 2)
    have h08 : H26.Reachable 0 8 := SimpleGraph.Adj.reachable (by decide : H26.Adj 0 8)
    have h014 : H26.Reachable 0 14 := SimpleGraph.Adj.reachable (by decide : H26.Adj 0 14)
    have h020 : H26.Reachable 0 20 := SimpleGraph.Adj.reachable (by decide : H26.Adj 0 20)
    have h05 : H26.Reachable 0 5 := h02.trans (SimpleGraph.Adj.reachable (by decide : H26.Adj 2 5))
    have h06 : H26.Reachable 0 6 := h02.trans (SimpleGraph.Adj.reachable (by decide : H26.Adj 2 6))
    have h03 : H26.Reachable 0 3 := h06.trans (SimpleGraph.Adj.reachable (by decide : H26.Adj 6 3))
    have h01 : H26.Reachable 0 1 := h03.trans (SimpleGraph.Adj.reachable (by decide : H26.Adj 3 1))
    fin_cases v
    · exact Reachable.refl _
    · exact h01
    · exact h02
    · exact h03
    · exact h03.trans (SimpleGraph.Adj.reachable (by decide : H26.Adj 3 4))
    · exact h05
    · exact h06
    · exact h02.trans (SimpleGraph.Adj.reachable (by decide : H26.Adj 2 7))
    · exact h08
    · exact h01.trans (SimpleGraph.Adj.reachable (by decide : H26.Adj 1 9))
    · exact (h01.trans (SimpleGraph.Adj.reachable (by decide : H26.Adj 1 9))).trans
        (SimpleGraph.Adj.reachable (by decide : H26.Adj 9 10))
    · exact h08.trans (SimpleGraph.Adj.reachable (by decide : H26.Adj 8 11))
    · exact h08.trans (SimpleGraph.Adj.reachable (by decide : H26.Adj 8 12))
    · exact h08.trans (SimpleGraph.Adj.reachable (by decide : H26.Adj 8 13))
    · exact h014
    · exact h01.trans (SimpleGraph.Adj.reachable (by decide : H26.Adj 1 15))
    · exact (h01.trans (SimpleGraph.Adj.reachable (by decide : H26.Adj 1 15))).trans
        (SimpleGraph.Adj.reachable (by decide : H26.Adj 15 16))
    · exact h014.trans (SimpleGraph.Adj.reachable (by decide : H26.Adj 14 17))
    · exact h014.trans (SimpleGraph.Adj.reachable (by decide : H26.Adj 14 18))
    · exact h014.trans (SimpleGraph.Adj.reachable (by decide : H26.Adj 14 19))
    · exact h020
    · exact h01.trans (SimpleGraph.Adj.reachable (by decide : H26.Adj 1 21))
    · exact (h01.trans (SimpleGraph.Adj.reachable (by decide : H26.Adj 1 21))).trans
        (SimpleGraph.Adj.reachable (by decide : H26.Adj 21 22))
    · exact h020.trans (SimpleGraph.Adj.reachable (by decide : H26.Adj 20 23))
    · exact h020.trans (SimpleGraph.Adj.reachable (by decide : H26.Adj 20 24))
    · exact h020.trans (SimpleGraph.Adj.reachable (by decide : H26.Adj 20 25))
  exact ⟨fun u v => (hreach0 u).symm.trans (hreach0 v)⟩

/-- **Theorem 3(4) Odd-Degree Healing Witness (`G26`):**
`G26` is `5`-regular, connected, non-traceable (lacks even a Hamiltonian path), supereulerian via
the connected `4`-regular spanning subgraph `H26 ≤ G26`, and heals under `5`-clique replacement to
a Hamiltonian graph on `130` vertices. -/
theorem g26_nontraceable_heals_under_cliqueReplacement :
    IsKRegular G26 5 ∧ G26.Connected ∧ ¬ IsTraceable G26 ∧ IsSupereulerian G26 ∧
    Fintype.card G26.Dart = 130 ∧ IsHamiltonian (CliqueReplacement G26) := by
  have hreg : IsKRegular G26 5 := by decide
  have hle : H26 ≤ G26 := by
    intro u v huv
    exact (by decide : ∀ a b : Fin 26, H26.Adj a b → G26.Adj a b) u v huv
  have hHreg : IsKRegular H26 4 := by decide
  have hsup : IsSupereulerian G26 := by
    refine ⟨H26, hle, h26_connected, ?_⟩
    rw [allEvenDegree_iff]
    intro v
    exact ⟨2, by rw [hHreg v]⟩
  have hGconn : G26.Connected := h26_connected.mono hle
  have hcard : Fintype.card G26.Dart = 130 := by
    rw [card_dart_of_isKRegular hreg]; decide
  have hham : IsHamiltonian (CliqueReplacement G26) :=
    (cliqueReplacement_hamiltonian_iff_supereulerian (by omega) hreg (by decide)).mpr hsup
  exact ⟨hreg, hGconn, g26_not_traceable, hsup, hcard, hham⟩

end HealingWitnessesHardening

/-! ## Section 3: Pure-Kernel Proof of `¬ IsHamiltonian Coxeter` & Exact `c = 27 → 81` -/

section CoxeterNonHamiltonian

/-- Cyclic shift automorphism on `Coxeter` shifting each `7`-vertex block by `+b (mod 7)`. -/
def coxShiftFn (b : Fin 7) (v : Fin 28) : Fin 28 :=
  ⟨(v.1 / 7) * 7 + (v.1 % 7 + b.1) % 7, by
    have hv := v.2
    have hq : v.1 / 7 ≤ 3 := by omega
    have hm : (v.1 % 7 + b.1) % 7 < 7 := Nat.mod_lt _ (by omega)
    omega⟩

theorem coxShiftFn_inj (b : Fin 7) : Function.Injective (coxShiftFn b) := by
  decide +revert

theorem coxShiftFn_adj (b : Fin 7) :
    ∀ u v : Fin 28, coxeterAdjBool (coxShiftFn b u) (coxShiftFn b v) = coxeterAdjBool u v := by
  decide +revert

noncomputable def coxShiftIso (b : Fin 7) : Coxeter ≃g Coxeter :=
  ⟨Equiv.ofBijective (coxShiftFn b) (Finite.injective_iff_bijective.mp (coxShiftFn_inj b)),
    by
      intro u v
      rw [coxeter_adj_iff, coxeter_adj_iff]
      change coxeterAdjBool (coxShiftFn b u) (coxShiftFn b v) = true ↔ coxeterAdjBool u v = true
      rw [coxShiftFn_adj]⟩

/-- Multiplicative scaling automorphism on `Coxeter` multiplying residues mod `7` by `a.1 + 1 ∈ {1..6}`
and permuting the three `7`-cycle rings accordingly. -/
def coxScaleFn (a : Fin 6) (v : Fin 28) : Fin 28 :=
  let m := a.1 + 1
  if hv : 21 ≤ v.1 then
    ⟨21 + (m * (v.1 - 21)) % 7, by have := Nat.mod_lt (m * (v.1 - 21)) (by omega : 0 < 7); omega⟩
  else
    let r := v.1 / 7
    let s := (m * (r + 1)) % 7
    let r' := (if s ≤ 3 then s else 7 - s) - 1
    ⟨7 * r' + (m * (v.1 % 7)) % 7, by
      have hm_lt := Nat.mod_lt (m * (v.1 % 7)) (by omega : 0 < 7)
      have hr' : r' ≤ 2 := by
        have ha : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
        have hr : r = 0 ∨ r = 1 ∨ r = 2 := by have := hv; omega
        rcases ha with hm | hm | hm | hm | hm | hm <;> rcases hr with hr | hr | hr <;>
          simp [r', s, hm, hr]
      omega⟩

theorem coxScaleFn_inj (a : Fin 6) : Function.Injective (coxScaleFn a) := by
  decide +revert

theorem coxScaleFn_adj (a : Fin 6) :
    ∀ u v : Fin 28, coxeterAdjBool (coxScaleFn a u) (coxScaleFn a v) = coxeterAdjBool u v := by
  decide +revert

noncomputable def coxScaleIso (a : Fin 6) : Coxeter ≃g Coxeter :=
  ⟨Equiv.ofBijective (coxScaleFn a) (Finite.injective_iff_bijective.mp (coxScaleFn_inj a)),
    by
      intro u v
      rw [coxeter_adj_iff, coxeter_adj_iff]
      change coxeterAdjBool (coxScaleFn a u) (coxScaleFn a v) = true ↔ coxeterAdjBool u v = true
      rw [coxScaleFn_adj]⟩

/-- Normalized omitted-ring assignment encoded by `mask : Fin 64`: hub `0` omits ring `0`, and each
hub `i ∈ {1..6}` omits ring `1` (bit `0`) or ring `2` (bit `1`). -/
def coxMiss (mask : Fin 64) (i : Fin 7) : Fin 3 :=
  if i.1 == 0 then 0
  else if (mask.1 / 2 ^ (i.1 - 1)) % 2 == 0 then 1 else 2

/-- Vertex residue `(t * (r + 1)) % 7` at step `t` along ring `r` (step `r + 1`). -/
def coxRingVert (r : Fin 3) (t : ℕ) : Fin 7 :=
  ⟨(t * (r.1 + 1)) % 7, Nat.mod_lt _ (by omega)⟩

/-- Vertex in `Fin 28` at step `t` along ring `r`. -/
def coxRingNode (r : Fin 3) (t : ℕ) : Fin 28 :=
  ⟨7 * r.1 + (coxRingVert r t).1, by have := (coxRingVert r t).2; omega⟩

/-- First index `t < 7` along ring `r` with `coxMiss mask (coxRingVert r t) = r`,
or `7` if no such index exists. -/
def coxRingStart (mask : Fin 64) (r : Fin 3) : ℕ :=
  if coxMiss mask (coxRingVert r 0) == r then 0
  else if coxMiss mask (coxRingVert r 1) == r then 1
  else if coxMiss mask (coxRingVert r 2) == r then 2
  else if coxMiss mask (coxRingVert r 3) == r then 3
  else if coxMiss mask (coxRingVert r 4) == r then 4
  else if coxMiss mask (coxRingVert r 5) == r then 5
  else if coxMiss mask (coxRingVert r 6) == r then 6
  else 7

/-- Unique parity-determined edge-membership recurrence along ring `r` starting at `st`. -/
def coxRingEdge (mask : Fin 64) (r : Fin 3) (st : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 =>
    if coxMiss mask (coxRingVert r (st + k + 1)) == r then true
    else !(coxRingEdge mask r st k)

/-- Consistency check that ring `r` admits a `2`-factor completion for `mask`. -/
def coxRingValid (mask : Fin 64) (r : Fin 3) : Bool :=
  let st := coxRingStart mask r
  st < 7 &&
  coxRingEdge mask r st 6 &&
  ((List.range 6).all fun k =>
    if coxMiss mask (coxRingVert r (st + k + 1)) == r then coxRingEdge mask r st k else true)

def coxTwoFactorValid (mask : Fin 64) : Bool :=
  coxRingValid mask 0 && coxRingValid mask 1 && coxRingValid mask 2

/-- Candidate adjacency for the spokes and ring edges selected by `mask`.
It describes the forced `2`-factor when `coxTwoFactorValid mask = true`. -/
def coxTwoFactorAdj (mask : Fin 64) (u v : Fin 28) : Bool :=
  if h1 : u.1 < 21 ∧ 21 ≤ v.1 then
    let r : Fin 3 := ⟨u.1 / 7, by have := h1.1; omega⟩
    let i : Fin 7 := ⟨u.1 % 7, Nat.mod_lt _ (by omega)⟩
    (i.1 == v.1 - 21) && (coxMiss mask i != r)
  else if h2 : 21 ≤ u.1 ∧ v.1 < 21 then
    let r : Fin 3 := ⟨v.1 / 7, by have := h2.2; omega⟩
    let i : Fin 7 := ⟨v.1 % 7, Nat.mod_lt _ (by omega)⟩
    (i.1 == u.1 - 21) && (coxMiss mask i != r)
  else if h3 : u.1 < 21 ∧ v.1 < 21 then
    let r : Fin 3 := ⟨u.1 / 7, by have := h3.1; omega⟩
    if v.1 / 7 != r.1 then false
    else
      let st := coxRingStart mask r
      (List.range 7).any fun k =>
        let a := coxRingNode r (st + k)
        let b := coxRingNode r (st + k + 1)
        ((u == a && v == b) || (u == b && v == a)) && coxRingEdge mask r st k
  else false

/-- The side of the cut containing `0` for valid masks. Unlisted masks return `false` throughout. -/
def coxCut (mask : Fin 64) (v : Fin 28) : Bool :=
  match mask.1 with
  | 2  => v.1 ∈ [0, 1, 4, 5, 6, 15, 16, 18, 19, 20, 22, 25, 26, 27]
  | 16 => v.1 ∈ [0, 1, 2, 3, 6, 15, 16, 17, 19, 20, 22, 23, 24, 27]
  | 21 => v.1 ∈ [0, 1, 6, 7, 8, 9, 11, 13, 14, 17, 20, 21, 22, 27]
  | 42 => v.1 ∈ [0, 1, 6, 7, 8, 10, 12, 13, 14, 15, 18, 21, 22, 27]
  | 55 => v.1 ∈ [0, 1, 2, 3, 6, 8, 9, 10, 11, 13, 22, 23, 24, 27]
  | 59 => v.1 ∈ [0, 1, 4, 5, 6, 8, 10, 11, 12, 13, 22, 25, 26, 27]
  | _  => false

/-- The kernel checks all `64` normalized masks. For each valid mask, `coxCut` contains `0`,
omits some vertex and has no crossing selected edge. -/
theorem coxCut_valid :
    ∀ mask : Fin 64, coxTwoFactorValid mask = true →
      coxCut mask 0 = true ∧
      (∃ w : Fin 28, coxCut mask w = false) ∧
      (∀ u v : Fin 28, coxTwoFactorAdj mask u v = true → coxCut mask u = coxCut mask v) := by
  decide

/-- Helper: every ring vertex `coxRingNode r t` has exact `3` Coxeter neighbors: its hub and its
two adjacent ring vertices `coxRingNode r (t + 6)` and `coxRingNode r (t + 1)`. -/
theorem coxRingNode_nbrs (r : Fin 3) (t : Fin 7) :
    ∀ w : Fin 28, Coxeter.Adj (coxRingNode r t.1) w ↔
      w = ⟨21 + (coxRingVert r t.1).1, by have := (coxRingVert r t.1).2; omega⟩ ∨
      w = coxRingNode r (t.1 + 1) ∨
      w = coxRingNode r (t.1 + 6) := by
  decide +revert

theorem coxRingNode_mod7 (r : Fin 3) (t : ℕ) :
    coxRingNode r (t % 7) = coxRingNode r t := by
  apply Fin.ext
  change 7 * r.1 + ((t % 7) * (r.1 + 1)) % 7 = 7 * r.1 + (t * (r.1 + 1)) % 7
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem coxRingVert_mod7 (r : Fin 3) (t : ℕ) :
    coxRingVert r (t % 7) = coxRingVert r t := by
  apply Fin.ext
  change ((t % 7) * (r.1 + 1)) % 7 = (t * (r.1 + 1)) % 7
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem coxRingNode_three_distinct (r : Fin 3) (t : Fin 7) :
    (⟨21 + (coxRingVert r t.1).1, by have := (coxRingVert r t.1).2; omega⟩ : Fin 28) ≠
      coxRingNode r (t.1 + 1) ∧
    (⟨21 + (coxRingVert r t.1).1, by have := (coxRingVert r t.1).2; omega⟩ : Fin 28) ≠
      coxRingNode r (t.1 + 6) ∧
    coxRingNode r (t.1 + 1) ≠ coxRingNode r (t.1 + 6) := by
  decide +revert

theorem coxHub_nbrs (i : Fin 7) :
    ∀ w : Fin 28, Coxeter.Adj ⟨21 + i.1, by omega⟩ w ↔
      w = ⟨i.1, by omega⟩ ∨ w = ⟨7 + i.1, by omega⟩ ∨ w = ⟨14 + i.1, by omega⟩ := by
  decide +revert

theorem coxRingNode_bijective (r : Fin 3) :
    ∀ v : Fin 28, v.1 < 21 → v.1 / 7 = r.1 → ∃ t : Fin 7, coxRingNode r t.1 = v := by
  decide +revert

private theorem coxRing_only_ext_nbr :
    ∀ (r' : Fin 3) (i' : Fin 7) (w : Fin 28),
      Coxeter.Adj ⟨7 * r'.1 + i'.1, by omega⟩ w →
      ¬ (w.1 < 21 ∧ w.1 / 7 = r'.1) → w = ⟨21 + i'.1, by omega⟩ := by
  decide

private theorem coxNorm_hub :
    ∀ (r' : Fin 3) (j : Fin 7),
      let a' : Fin 6 := match r'.1 with | 0 => 0 | 1 => 2 | _ => 1
      let j' : Fin 7 := ⟨((a'.1 + 1) * j.1) % 7, Nat.mod_lt _ (by omega)⟩
      let b' : Fin 7 := ⟨(7 - j'.1) % 7, Nat.mod_lt _ (by omega)⟩
      coxShiftFn b' (coxScaleFn a' ⟨21 + j.1, by omega⟩) = ⟨21, by omega⟩ := by
  decide

private theorem coxNorm_ring :
    ∀ (r' : Fin 3) (j : Fin 7),
      let a' : Fin 6 := match r'.1 with | 0 => 0 | 1 => 2 | _ => 1
      let j' : Fin 7 := ⟨((a'.1 + 1) * j.1) % 7, Nat.mod_lt _ (by omega)⟩
      let b' : Fin 7 := ⟨(7 - j'.1) % 7, Nat.mod_lt _ (by omega)⟩
      coxShiftFn b' (coxScaleFn a' ⟨7 * r'.1 + j.1, by omega⟩) = ⟨0, by omega⟩ := by
  decide

private theorem coxNorm_preimage :
    ∀ (r' : Fin 3) (j₀ k : Fin 7),
      let a' : Fin 6 := match r'.1 with | 0 => 0 | 1 => 2 | _ => 1
      let j' : Fin 7 := ⟨((a'.1 + 1) * j₀.1) % 7, Nat.mod_lt _ (by omega)⟩
      let b' : Fin 7 := ⟨(7 - j'.1) % 7, Nat.mod_lt _ (by omega)⟩
      ∃ j : Fin 7,
        coxShiftFn b' (coxScaleFn a' ⟨21 + j.1, by omega⟩) = ⟨21 + k.1, by omega⟩ ∧
        coxShiftFn b' (coxScaleFn a' ⟨7 * r'.1 + j.1, by omega⟩) = ⟨k.1, by omega⟩ := by
  decide

private theorem coxMiss_encode (b0 b1 b2 b3 b4 b5 : Fin 2) :
    ∀ k : Fin 6,
      let mv : ℕ := b0.1 + 2 * b1.1 + 4 * b2.1 + 8 * b3.1 + 16 * b4.1 + 32 * b5.1
      let hlt : mv < 64 := by
        have := b0.2; have := b1.2; have := b2.2; have := b3.2; have := b4.2; have := b5.2; omega
      (coxMiss ⟨mv, hlt⟩ ⟨k.1 + 1, by omega⟩).1 =
        (match k.1 with | 0 => b0.1 | 1 => b1.1 | 2 => b2.1 | 3 => b3.1 | 4 => b4.1 | _ => b5.1) + 1 := by
  decide +revert

private theorem coxeter_adj_ring_same_block :
    ∀ u v : Fin 28, Coxeter.Adj u v → u.1 < 21 → v.1 < 21 → u.1 / 7 = v.1 / 7 := by
  decide

private theorem coxeter_adj_ring_hub :
    ∀ u v : Fin 28, Coxeter.Adj u v → u.1 < 21 → 21 ≤ v.1 → u.1 % 7 = v.1 - 21 := by
  decide

private theorem coxeter_adj_hub_ring :
    ∀ u v : Fin 28, Coxeter.Adj u v → 21 ≤ u.1 → v.1 < 21 → v.1 % 7 = u.1 - 21 := by
  decide

private theorem coxeter_adj_hub_hub_false :
    ∀ u v : Fin 28, Coxeter.Adj u v → 21 ≤ u.1 → 21 ≤ v.1 → False := by
  decide

private theorem coxRing_card_eq_7 :
    ∀ r : Fin 3, (Finset.univ.filter fun v : Fin 28 => v.1 < 21 ∧ v.1 / 7 = r.1).card = 7 := by
  decide

/-- **Non-Hamiltonicity of the Coxeter graph (Tutte 1960).**
The proof reduces a hypothetical Hamiltonian cycle to one of `64` normalized hub masks.
Ring parity forces the mask to be valid. Its cut separates two vertices with no cycle edge
crossing the cut, contradicting connectivity of the cycle. -/
theorem coxeter_not_hamiltonian : ¬ IsHamiltonian Coxeter := by
  classical
  -- Step 1: Given ANY Hamiltonian 28-cycle `C`, define cycle adjacency `cAdj C` and prove every
  -- vertex has exact `cAdj`-degree `2`.
  have hdeg2 : ∀ {C : List (Fin 28)}, IsSimpleCycle Coxeter C → C.length = 28 →
      (∀ v : Fin 28, v ∈ C) ∧
      ∀ v : Fin 28,
        (Finset.univ.filter fun w : Fin 28 =>
          ∃ i : Fin C.length,
            (C[i.1] = v ∧ C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)) = w) ∨
            (C[i.1] = w ∧ C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)) = v)).card = 2 := by
    intro C hC hC28
    have hC_all : ∀ v : Fin 28, v ∈ C := by
      have huniv : C.toFinset = Finset.univ :=
        Finset.eq_univ_of_card C.toFinset (by rw [List.toFinset_card_of_nodup hC.2.1, hC28]; simp)
      intro v; exact List.mem_toFinset.mp (huniv.symm ▸ Finset.mem_univ v)
    refine ⟨hC_all, fun v => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hC_all v)
    let iN := (i + 1) % C.length
    let iP := (i + C.length - 1) % C.length
    have hiN : iN < C.length := Nat.mod_lt _ (by omega)
    have hiP : iP < C.length := Nat.mod_lt _ (by omega)
    have hPN : iN ≠ iP := by simp only [iN, iP, hC28]; omega
    have hnext_prev : (iP + 1) % C.length = i := by simp only [iP, hC28]; omega
    have hset : Finset.univ.filter (fun w : Fin 28 =>
        ∃ j : Fin C.length,
          (C[j.1] = C[i]'hi ∧ C[(j.1 + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)) = w) ∨
          (C[j.1] = w ∧ C[(j.1 + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.2)) = C[i]'hi)) =
        {C[iN]'hiN, C[iP]'hiP} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨j, ⟨hj1, rfl⟩ | ⟨rfl, hj2⟩⟩
        · have hji : j.1 = i := (List.Nodup.getElem_inj_iff hC.2.1).mp hj1
          left; congr 1; simp [iN, hji]
        · have hji : (j.1 + 1) % C.length = i := (List.Nodup.getElem_inj_iff hC.2.1).mp hj2
          have hjP : j.1 = iP := by simp only [iP, hC28] at hji ⊢; omega
          right; congr 1
      · rintro (rfl | rfl)
        · exact ⟨⟨i, hi⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨iP, hiP⟩, Or.inr ⟨rfl, by simp only [hnext_prev]⟩⟩
    rw [hset, Finset.card_pair (fun h => hPN ((List.Nodup.getElem_inj_iff hC.2.1).mp h))]
  -- Step 2: From ANY Hamiltonian cycle `C₀`, normalize by `coxScaleIso` and `coxShiftIso` so that
  -- ring `0` has `6` spoke edges and misses hub `0`.
  rintro ⟨C₀, hC₀, hC₀len⟩
  have hC₀28 : C₀.length = 28 := by simpa using hC₀len
  let cAdj (C : List (Fin 28)) (u v : Fin 28) : Prop :=
    ∃ i : Fin C.length,
      (C[i.1] = u ∧ C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)) = v) ∨
      (C[i.1] = v ∧ C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)) = u)
  have hcAdj_symm : ∀ {C : List (Fin 28)} {u v : Fin 28}, cAdj C u v → cAdj C v u :=
    fun ⟨j, h⟩ => ⟨j, Or.symm h⟩
  -- For any Hamiltonian cycle `C`, every hub `i` omits a UNIQUE ring `r : Fin 3`.
  have hhub_unique : ∀ {C : List (Fin 28)}, IsSimpleCycle Coxeter C → C.length = 28 →
      ∀ i : Fin 7, ∃! r : Fin 3, ¬ cAdj C ⟨21 + i.1, by omega⟩ ⟨7 * r.1 + i.1, by omega⟩ := by
    intro C hC hC28 i
    have hdeg := (hdeg2 hC hC28).2 ⟨21 + i.1, by omega⟩
    let v0 : Fin 28 := ⟨i.1, by omega⟩
    let v1 : Fin 28 := ⟨7 + i.1, by omega⟩
    let v2 : Fin 28 := ⟨14 + i.1, by omega⟩
    have hsub : Finset.univ.filter (fun w => cAdj C ⟨21 + i.1, by omega⟩ w) ⊆ {v0, v1, v2} := by
      intro w hw
      have hc : cAdj C ⟨21 + i.1, by omega⟩ w := (Finset.mem_filter.mp hw).2
      have hadj : Coxeter.Adj ⟨21 + i.1, by omega⟩ w := by
        obtain ⟨j, ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩⟩ := hc
        · rw [← hj1, ← hj2]; exact hC.2.2 j
        · rw [← hj1, ← hj2]; exact (hC.2.2 j).symm
      have h3 := (coxHub_nbrs i w).mp hadj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact h3
    have hcard_in : (Finset.univ.filter (fun r : Fin 3 =>
        cAdj C ⟨21 + i.1, by omega⟩ ⟨7 * r.1 + i.1, by omega⟩)).card = 2 := by
      rw [← hdeg]
      refine Finset.card_bij (fun r _ => (⟨7 * r.1 + i.1, by omega⟩ : Fin 28)) ?_ ?_ ?_
      · intro r hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩
      · intro r₁ _ r₂ _ heq
        have hval : 7 * r₁.1 + i.1 = 7 * r₂.1 + i.1 := congrArg Fin.val heq
        exact Fin.ext (by omega)
      · intro w hw
        have hw3 := hsub hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw3
        rcases hw3 with rfl | rfl | rfl
        · have hv0 : (⟨7 * (0 : Fin 3).1 + i.1, by omega⟩ : Fin 28) = v0 :=
            Fin.ext (by change 7 * 0 + i.1 = i.1; omega)
          refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hv0⟩
          rw [hv0]; exact (Finset.mem_filter.mp hw).2
        · have hv1 : (⟨7 * (1 : Fin 3).1 + i.1, by omega⟩ : Fin 28) = v1 :=
            Fin.ext (by change 7 * 1 + i.1 = 7 + i.1; omega)
          refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hv1⟩
          rw [hv1]; exact (Finset.mem_filter.mp hw).2
        · have hv2 : (⟨7 * (2 : Fin 3).1 + i.1, by omega⟩ : Fin 28) = v2 :=
            Fin.ext (by change 7 * 2 + i.1 = 14 + i.1; omega)
          refine ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hv2⟩
          rw [hv2]; exact (Finset.mem_filter.mp hw).2
    have hcard_out : (Finset.univ.filter (fun r : Fin 3 =>
        ¬ cAdj C ⟨21 + i.1, by omega⟩ ⟨7 * r.1 + i.1, by omega⟩)).card = 1 := by
      have hsum := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 3)))
        (p := fun r : Fin 3 => cAdj C ⟨21 + i.1, by omega⟩ ⟨7 * r.1 + i.1, by omega⟩)
      simp only [Finset.card_univ, Fintype.card_fin] at hsum
      omega
    obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard_out
    refine ⟨r, ?_, ?_⟩
    · have : r ∈ Finset.univ.filter (fun r : Fin 3 =>
          ¬ cAdj C ⟨21 + i.1, by omega⟩ ⟨7 * r.1 + i.1, by omega⟩) := by rw [hr]; simp
      exact (Finset.mem_filter.mp this).2
    · intro r' hr'
      have : r' ∈ ({r} : Finset (Fin 3)) := by
        rw [← hr]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩
      exact Finset.mem_singleton.mp this
  -- For ANY Hamiltonian cycle `C`, each ring `r` receives an EVEN number of spoke edges (hence ≤ 6).
  have hring_even : ∀ {C : List (Fin 28)}, IsSimpleCycle Coxeter C → C.length = 28 →
      ∀ r : Fin 3, Even (Finset.univ.filter fun i : Fin 7 =>
        cAdj C ⟨21 + i.1, by omega⟩ ⟨7 * r.1 + i.1, by omega⟩).card := by
    intro C hC hC28 r
    let HC : SimpleGraph (Fin 28) :=
      { Adj := fun u v => cAdj C u v
        symm := ⟨fun _ _ ⟨j, h⟩ => ⟨j, h.symm⟩⟩
        loopless := ⟨fun u ⟨j, hj⟩ => by
          have hadj := hC.2.2 j
          rcases hj with ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩ <;> (rw [hj1, hj2] at hadj; exact hadj.ne rfl)⟩ }
    let Rset : Finset (Fin 28) := Finset.univ.filter (fun v : Fin 28 => v.1 < 21 ∧ v.1 / 7 = r.1)
    have hsum2 : ∑ v ∈ Rset, HC.degree v = 14 := by
      have hcardR : Rset.card = 7 := coxRing_card_eq_7 r
      have hdegR : ∀ v ∈ Rset, HC.degree v = 2 := by
        intro v _
        have h2 := (hdeg2 hC hC28).2 v
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← h2]
        congr 1; ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_neighborFinset]
        rfl
      rw [Finset.sum_congr rfl hdegR, Finset.sum_const, smul_eq_mul, hcardR]
    have hsplit : ∑ v ∈ Rset, HC.degree v =
        ∑ v ∈ Rset, (HC.neighborFinset v ∩ Rset).card +
        ∑ v ∈ Rset, (HC.neighborFinset v \ Rset).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => (Finset.card_inter_add_card_sdiff _ _).symm
    have hin_even : Even (∑ v ∈ Rset, (HC.neighborFinset v ∩ Rset).card) := by
      let HR := HC.induce (Rset : Set (Fin 28))
      have hdeg_eq : ∑ v ∈ Rset, (HC.neighborFinset v ∩ Rset).card = ∑ x : (Rset : Set (Fin 28)), HR.degree x := by
        rw [← Finset.sum_coe_sort Rset (fun v => (HC.neighborFinset v ∩ Rset).card)]
        refine Finset.sum_congr rfl fun x _ => ?_
        refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_inter.mp hw).2⟩) ?_ ?_ ?_
        · intro w hw
          exact (SimpleGraph.mem_neighborFinset HR x ⟨w, (Finset.mem_inter.mp hw).2⟩).mpr
            ((SimpleGraph.mem_neighborFinset HC x.1 w).mp (Finset.mem_inter.mp hw).1)
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · intro y hy
          exact ⟨y.1, Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset HC x.1 y.1).mpr ((SimpleGraph.mem_neighborFinset HR x y).mp hy),
             y.2⟩, rfl⟩
      rw [hdeg_eq, SimpleGraph.sum_degrees_eq_twice_card_edges]
      exact ⟨HR.edgeFinset.card, by ring⟩
    have hout_eq : ∑ v ∈ Rset, (HC.neighborFinset v \ Rset).card =
        (Finset.univ.filter fun i : Fin 7 =>
          cAdj C ⟨21 + i.1, by omega⟩ ⟨7 * r.1 + i.1, by omega⟩).card := by
      have hbij_sum : ∑ v ∈ Rset, (HC.neighborFinset v \ Rset).card =
          ∑ i : Fin 7, (HC.neighborFinset ⟨7 * r.1 + i.1, by omega⟩ \ Rset).card := by
        refine Finset.sum_bij (fun v hv => ⟨v.1 % 7, Nat.mod_lt _ (by omega)⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro v₁ hv₁ v₂ hv₂ heq
          have h1 := (Finset.mem_filter.mp hv₁).2
          have h2 := (Finset.mem_filter.mp hv₂).2
          have hmod : v₁.1 % 7 = v₂.1 % 7 := congrArg Fin.val heq
          exact Fin.ext (by omega)
        · intro i _
          refine ⟨⟨7 * r.1 + i.1, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, ?_⟩
          exact Fin.ext (by dsimp only; omega)
        · intro v hv
          have h1 := (Finset.mem_filter.mp hv).2
          have hv_eq : (⟨7 * r.1 + v.1 % 7, by omega⟩ : Fin 28) = v := Fin.ext (by dsimp; omega)
          rw [hv_eq]
      rw [hbij_sum]
      have hterm : ∀ i : Fin 7,
          (HC.neighborFinset ⟨7 * r.1 + i.1, by omega⟩ \ Rset).card =
            if cAdj C ⟨21 + i.1, by omega⟩ ⟨7 * r.1 + i.1, by omega⟩ then 1 else 0 := by
        intro i
        let u : Fin 28 := ⟨7 * r.1 + i.1, by omega⟩
        let hub : Fin 28 := ⟨21 + i.1, by omega⟩
        have honly : ∀ w : Fin 28, Coxeter.Adj u w → w ∉ Rset → w = hub := fun w hw hnotR =>
          coxRing_only_ext_nbr r i w hw (fun h => hnotR (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        have hhub_notR : hub ∉ Rset := by
          intro h; have := (Finset.mem_filter.mp h).2.1; dsimp [hub] at this; omega
        by_cases hc : cAdj C hub u
        · rw [ite_eq_left hc]
          have heq_sing : HC.neighborFinset u \ Rset = {hub} := by
            ext w
            simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_singleton]
            constructor
            · rintro ⟨hw_hc, hw_notR⟩
              have hw_cox : Coxeter.Adj u w := by
                obtain ⟨j, ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩⟩ := hw_hc
                · rw [← hj1, ← hj2]; exact hC.2.2 j
                · rw [← hj1, ← hj2]; exact (hC.2.2 j).symm
              exact honly w hw_cox hw_notR
            · rintro rfl
              exact ⟨hcAdj_symm hc, hhub_notR⟩
          rw [heq_sing, Finset.card_singleton]
        · rw [ite_eq_right hc]
          have heq_emp : HC.neighborFinset u \ Rset = ∅ := by
            ext w
            simp only [Finset.mem_sdiff, mem_neighborFinset, Finset.notMem_empty, iff_false, not_and]
            intro hw_hc hw_notR
            have hw_cox : Coxeter.Adj u w := by
              obtain ⟨j, ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩⟩ := hw_hc
              · rw [← hj1, ← hj2]; exact hC.2.2 j
              · rw [← hj1, ← hj2]; exact (hC.2.2 j).symm
            have hwhub := honly w hw_cox hw_notR
            subst hwhub
            exact hc (hcAdj_symm hw_hc)
          rw [heq_emp, Finset.card_empty]
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun i _ => hterm i
    rw [hsum2, hout_eq] at hsplit
    obtain ⟨m, hm⟩ := hin_even
    exact ⟨7 - m, by omega⟩
  -- Pick the unique omitted ring for each hub of `C₀`.
  let miss₀ : Fin 7 → Fin 3 := fun i => (hhub_unique hC₀ hC₀28 i).choose
  have hmiss₀ : ∀ i : Fin 7, ∀ r : Fin 3,
      (¬ cAdj C₀ ⟨21 + i.1, by omega⟩ ⟨7 * r.1 + i.1, by omega⟩) ↔ r = miss₀ i := by
    intro i r
    have hs := (hhub_unique hC₀ hC₀28 i).choose_spec
    exact ⟨fun h => hs.2 r h, fun h => h ▸ hs.1⟩
  let spCard₀ (r : Fin 3) : ℕ := (Finset.univ.filter fun i : Fin 7 => miss₀ i ≠ r).card
  have hsp_eq₀ : ∀ r : Fin 3, spCard₀ r = (Finset.univ.filter fun i : Fin 7 =>
      cAdj C₀ ⟨21 + i.1, by omega⟩ ⟨7 * r.1 + i.1, by omega⟩).card := by
    intro r; dsimp only [spCard₀]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← not_iff_not, ne_eq, not_not, hmiss₀ i r]
    exact eq_comm
  have hsp_even₀ : ∀ r : Fin 3, Even (spCard₀ r) := fun r => by
    rw [hsp_eq₀ r]; exact hring_even hC₀ hC₀28 r
  have hsp_le6 : ∀ r : Fin 3, spCard₀ r ≤ 6 := by
    intro r
    have hle7 : spCard₀ r ≤ 7 := by
      simpa using Finset.card_le_univ (Finset.univ.filter fun i : Fin 7 => miss₀ i ≠ r)
    obtain ⟨m, hm⟩ := hsp_even₀ r
    omega
  have hsp_sum : spCard₀ 0 + spCard₀ 1 + spCard₀ 2 = 14 := by
    have hcount : ∀ r : Fin 3, spCard₀ r + (Finset.univ.filter fun i : Fin 7 => miss₀ i = r).card = 7 := by
      intro r
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 7))) (p := fun i : Fin 7 => miss₀ i = r)
      simp only [Finset.card_univ, Fintype.card_fin] at h
      have : (Finset.univ.filter fun i : Fin 7 => ¬ miss₀ i = r).card = spCard₀ r := rfl
      omega
    have hpart : (Finset.univ.filter fun i : Fin 7 => miss₀ i = 0).card +
        (Finset.univ.filter fun i : Fin 7 => miss₀ i = 1).card +
        (Finset.univ.filter fun i : Fin 7 => miss₀ i = 2).card = 7 := by
      have hsum := Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin 7)))
        (t := (Finset.univ : Finset (Fin 3))) (g := miss₀)
      simp only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin,
        Fin.sum_univ_three] at hsum
      exact hsum
    have h0 := hcount 0; have h1 := hcount 1; have h2 := hcount 2
    omega
  -- Therefore some ring `r₀` has `spCard₀ r₀ = 6`, i.e., a UNIQUE hub `i₀` omits `r₀`!
  have hex_r₀ : ∃ r₀ : Fin 3, spCard₀ r₀ = 6 := by
    have h0 := hsp_le6 0; have h1 := hsp_le6 1; have h2 := hsp_le6 2
    have e0 := hsp_even₀ 0; have e1 := hsp_even₀ 1; have e2 := hsp_even₀ 2
    by_cases c0 : spCard₀ 0 = 6
    · exact ⟨0, c0⟩
    · by_cases c1 : spCard₀ 1 = 6
      · exact ⟨1, c1⟩
      · by_cases c2 : spCard₀ 2 = 6
        · exact ⟨2, c2⟩
        · obtain ⟨a, ha⟩ := e0; obtain ⟨b, hb⟩ := e1; obtain ⟨c, hc⟩ := e2; omega
  obtain ⟨r₀, hr₀6⟩ := hex_r₀
  have hcard_miss_r₀ : (Finset.univ.filter fun i : Fin 7 => miss₀ i = r₀).card = 1 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 7))) (p := fun i : Fin 7 => miss₀ i = r₀)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    have : (Finset.univ.filter fun i : Fin 7 => ¬ miss₀ i = r₀).card = spCard₀ r₀ := rfl
    omega
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hcard_miss_r₀
  -- Map `C₀` by `σ = coxScaleIso a₀` (sending ring `r₀ ↦ 0`), then `coxShiftIso b₀` (sending hub `i₀' ↦ 0`)!
  let a₀ : Fin 6 := match r₀.1 with | 0 => 0 | 1 => 2 | _ => 1
  let i₀' : Fin 7 := ⟨((a₀.1 + 1) * i₀.1) % 7, Nat.mod_lt _ (by omega)⟩
  let b₀ : Fin 7 := ⟨(7 - i₀'.1) % 7, Nat.mod_lt _ (by omega)⟩
  let σ : Coxeter ≃g Coxeter := (coxScaleIso a₀).trans (coxShiftIso b₀)
  let C : List (Fin 28) := C₀.map σ
  have hC : IsSimpleCycle Coxeter C := hC₀.map_iso σ
  have hC28 : C.length = 28 := by simpa [C] using hC₀28
  -- Helper: `cAdj C (σ u) (σ v) ↔ cAdj C₀ u v`
  have hcAdj_map : ∀ u v : Fin 28, cAdj C (σ u) (σ v) ↔ cAdj C₀ u v := by
    intro u v
    constructor
    · rintro ⟨j, ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩⟩
      · have hjlt : j.1 < C₀.length := by simpa [C] using j.2
        have h1 : σ (C₀[j.1]'hjlt) = σ u := by simpa [C, List.getElem_map] using hj1
        have h2 : σ (C₀[(j.1 + 1) % C₀.length]'(Nat.mod_lt _ (by omega))) = σ v := by
          have : (C₀.map σ)[(j.1 + 1) % (C₀.map σ).length]'(Nat.mod_lt _ (by rw [List.length_map, hC₀28]; omega)) =
              σ (C₀[(j.1 + 1) % C₀.length]'(Nat.mod_lt _ (by omega))) := by
            simp only [List.length_map, List.getElem_map]
          exact this.symm.trans hj2
        exact ⟨⟨j.1, hjlt⟩, Or.inl ⟨σ.injective h1, σ.injective h2⟩⟩
      · have hjlt : j.1 < C₀.length := by simpa [C] using j.2
        have h1 : σ (C₀[j.1]'hjlt) = σ v := by simpa [C, List.getElem_map] using hj1
        have h2 : σ (C₀[(j.1 + 1) % C₀.length]'(Nat.mod_lt _ (by omega))) = σ u := by
          have : (C₀.map σ)[(j.1 + 1) % (C₀.map σ).length]'(Nat.mod_lt _ (by rw [List.length_map, hC₀28]; omega)) =
              σ (C₀[(j.1 + 1) % C₀.length]'(Nat.mod_lt _ (by omega))) := by
            simp only [List.length_map, List.getElem_map]
          exact this.symm.trans hj2
        exact ⟨⟨j.1, hjlt⟩, Or.inr ⟨σ.injective h1, σ.injective h2⟩⟩
    · rintro ⟨j, ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩⟩
      · refine ⟨⟨j.1, by simp [C, j.2]⟩, Or.inl ⟨?_, ?_⟩⟩
        · simp [C, hj1]
        · simp [C, hj2]
      · refine ⟨⟨j.1, by simp [C, j.2]⟩, Or.inr ⟨?_, ?_⟩⟩
        · simp [C, hj1]
        · simp [C, hj2]
  -- Verify `miss` of `C` satisfies `miss 0 = 0` and `∀ i ≠ 0, miss i ≠ 0`!
  let miss : Fin 7 → Fin 3 := fun i => (hhub_unique hC hC28 i).choose
  have hmiss : ∀ i : Fin 7, ∀ r : Fin 3,
      (¬ cAdj C ⟨21 + i.1, by omega⟩ ⟨7 * r.1 + i.1, by omega⟩) ↔ r = miss i := by
    intro i r
    have hs := (hhub_unique hC hC28 i).choose_spec
    exact ⟨fun h => hs.2 r h, fun h => h ▸ hs.1⟩
  have hσ_hub : σ ⟨21 + i₀.1, by omega⟩ = ⟨21, by omega⟩ := coxNorm_hub r₀ i₀
  have hσ_ring : σ ⟨7 * r₀.1 + i₀.1, by omega⟩ = ⟨0, by omega⟩ := coxNorm_ring r₀ i₀
  have hmiss0_eq : miss 0 = 0 := by
    have hnotC₀ : ¬ cAdj C₀ ⟨21 + i₀.1, by omega⟩ ⟨7 * r₀.1 + i₀.1, by omega⟩ := by
      have hi₀_mem : i₀ ∈ Finset.univ.filter (fun i : Fin 7 => miss₀ i = r₀) := by rw [hi₀_eq]; simp
      exact (hmiss₀ i₀ r₀).mpr (Finset.mem_filter.mp hi₀_mem).2.symm
    have hnotC : ¬ cAdj C ⟨21, by omega⟩ ⟨0, by omega⟩ := by
      rw [← hσ_hub, ← hσ_ring, hcAdj_map]; exact hnotC₀
    exact ((hmiss 0 0).mp hnotC).symm
  have hmiss_ne0 : ∀ i : Fin 7, i ≠ 0 → miss i ≠ 0 := by
    intro i hi hzero
    obtain ⟨j, hj_hub, hj_ring⟩ := coxNorm_preimage r₀ i₀ i
    have hnotC : ¬ cAdj C ⟨21 + i.1, by omega⟩ ⟨i.1, by omega⟩ := by
      have h := (hmiss i 0).mpr hzero.symm
      have hi_eq : (⟨7 * (0 : Fin 3).1 + i.1, by omega⟩ : Fin 28) = ⟨i.1, by omega⟩ :=
        Fin.ext (by change 7 * 0 + i.1 = i.1; omega)
      rwa [hi_eq] at h
    have hnotC₀ : ¬ cAdj C₀ ⟨21 + j.1, by omega⟩ ⟨7 * r₀.1 + j.1, by omega⟩ := by
      rwa [← hcAdj_map, show σ ⟨21 + j.1, by omega⟩ = ⟨21 + i.1, by omega⟩ from hj_hub,
        show σ ⟨7 * r₀.1 + j.1, by omega⟩ = ⟨i.1, by omega⟩ from hj_ring]
    have hj_miss : miss₀ j = r₀ := ((hmiss₀ j r₀).mp hnotC₀).symm
    have hj_in : j ∈ ({i₀} : Finset (Fin 7)) := by
      rw [← hi₀_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_miss⟩
    have hj_eq : j = i₀ := Finset.mem_singleton.mp hj_in
    subst hj_eq
    have : (⟨21 + i.1, by omega⟩ : Fin 28) = ⟨21, by omega⟩ := hj_hub.symm.trans hσ_hub
    have hval : 21 + i.1 = 21 := congrArg Fin.val this
    exact hi (Fin.ext (by change i.1 = 0; omega))
  -- Encode `miss` as `mask : Fin 64` using `coxMiss_encode`!
  let bitF (k : Fin 6) : Fin 2 := if (miss ⟨k.1 + 1, by omega⟩).1 = 1 then 0 else 1
  let maskVal : ℕ := (bitF 0).1 + 2 * (bitF 1).1 + 4 * (bitF 2).1 +
    8 * (bitF 3).1 + 16 * (bitF 4).1 + 32 * (bitF 5).1
  have hmask_lt : maskVal < 64 := by
    have := (bitF 0).2; have := (bitF 1).2; have := (bitF 2).2
    have := (bitF 3).2; have := (bitF 4).2; have := (bitF 5).2
    omega
  let mask : Fin 64 := ⟨maskVal, hmask_lt⟩
  have hmask_eq : ∀ i : Fin 7, coxMiss mask i = miss i := by
    intro i
    by_cases hi0 : i = 0
    · subst hi0; simp [coxMiss, hmiss0_eq]
    · have hipos : 0 < i.1 := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
      let k : Fin 6 := ⟨i.1 - 1, by omega⟩
      have hi_eq : i = ⟨k.1 + 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      have hne0 : (miss ⟨k.1 + 1, by omega⟩).1 ≠ 0 :=
        fun h => hmiss_ne0 ⟨k.1 + 1, by omega⟩ (fun h0 => by have := congrArg Fin.val h0; omega) (Fin.ext h)
      have hlt3 := (miss ⟨k.1 + 1, by omega⟩).2
      have hbit_val : (bitF k).1 + 1 = (miss ⟨k.1 + 1, by omega⟩).1 := by
        dsimp only [bitF]
        split_ifs with h1 <;> simp <;> omega
      have henc := coxMiss_encode (bitF 0) (bitF 1) (bitF 2) (bitF 3) (bitF 4) (bitF 5) k
      have hmatch : ∀ m : Fin 6, (match m.1 with
          | 0 => (bitF 0).1 | 1 => (bitF 1).1 | 2 => (bitF 2).1
          | 3 => (bitF 3).1 | 4 => (bitF 4).1 | _ => (bitF 5).1) = (bitF m).1 := by
        intro m; fin_cases m <;> rfl
      rw [hi_eq]
      apply Fin.ext
      calc (coxMiss mask ⟨k.1 + 1, by omega⟩).1
          = (match k.1 with
              | 0 => (bitF 0).1 | 1 => (bitF 1).1 | 2 => (bitF 2).1
              | 3 => (bitF 3).1 | 4 => (bitF 4).1 | _ => (bitF 5).1) + 1 := henc
        _ = (bitF k).1 + 1 := by rw [hmatch k]
        _ = (miss ⟨k.1 + 1, by omega⟩).1 := hbit_val
  -- Step 3: Prove `cAdj C` matches `coxRingEdge mask r` along each ring `r : Fin 3`, forcing
  -- `coxRingValid mask r = true` for all `r : Fin 3`!
  have hring_char : ∀ r : Fin 3,
      coxRingValid mask r = true ∧
      ∀ k : Fin 7,
        cAdj C (coxRingNode r (coxRingStart mask r + k.1))
               (coxRingNode r (coxRingStart mask r + k.1 + 1)) ↔
          coxRingEdge mask r (coxRingStart mask r) k.1 = true := by
    intro r
    -- Every ring `r` has even spoke count `≤ 6 < 7`, so at least one vertex has `coxMiss = r`!
    have hex_noSpoke : ∃ t : Fin 7, coxMiss mask (coxRingVert r t.1) = r := by
      have hev := hring_even hC hC28 r
      have hlt7 : (Finset.univ.filter fun i : Fin 7 =>
          cAdj C ⟨21 + i.1, by omega⟩ ⟨7 * r.1 + i.1, by omega⟩).card < 7 := by
        have hle := Finset.card_le_univ (Finset.univ.filter fun i : Fin 7 =>
          cAdj C ⟨21 + i.1, by omega⟩ ⟨7 * r.1 + i.1, by omega⟩)
        simp only [Fintype.card_fin] at hle
        obtain ⟨m, hm⟩ := hev; omega
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (by simpa using hlt7 : (Finset.univ.filter fun i : Fin 7 =>
          cAdj C ⟨21 + i.1, by omega⟩ ⟨7 * r.1 + i.1, by omega⟩).card < (Finset.univ : Finset (Fin 7)).card)
      have hnot_adj : ¬ cAdj C ⟨21 + i.1, by omega⟩ ⟨7 * r.1 + i.1, by omega⟩ := fun h =>
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hmiss_r : coxMiss mask i = r := by rw [hmask_eq]; exact ((hmiss i r).mp hnot_adj).symm
      obtain ⟨t, ht⟩ := coxRingNode_bijective r ⟨7 * r.1 + i.1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
      have hvt : coxRingVert r t.1 = i := by
        have hv := congrArg Fin.val ht
        change 7 * r.1 + (coxRingVert r t.1).1 = 7 * r.1 + i.1 at hv
        exact Fin.ext (by omega)
      exact ⟨t, hvt.symm ▸ hmiss_r⟩
    set st := coxRingStart mask r
    have hst_lt : st < 7 ∧ coxMiss mask (coxRingVert r st) = r := by
      obtain ⟨t, ht⟩ := hex_noSpoke
      dsimp only [st, coxRingStart]
      split_ifs with h0 h1 h2 h3 h4 h5 h6
      · exact ⟨by omega, beq_iff_eq.mp h0⟩
      · exact ⟨by omega, beq_iff_eq.mp h1⟩
      · exact ⟨by omega, beq_iff_eq.mp h2⟩
      · exact ⟨by omega, beq_iff_eq.mp h3⟩
      · exact ⟨by omega, beq_iff_eq.mp h4⟩
      · exact ⟨by omega, beq_iff_eq.mp h5⟩
      · exact ⟨by omega, beq_iff_eq.mp h6⟩
      · exfalso; fin_cases t
        · exact h0 (beq_iff_eq.mpr ht)
        · exact h1 (beq_iff_eq.mpr ht)
        · exact h2 (beq_iff_eq.mpr ht)
        · exact h3 (beq_iff_eq.mpr ht)
        · exact h4 (beq_iff_eq.mpr ht)
        · exact h5 (beq_iff_eq.mpr ht)
        · exact h6 (beq_iff_eq.mpr ht)
    -- At any ring vertex `coxRingNode r m`, degree-2 in `C` relates its spoke and two ring edges!
    have hlocal : ∀ m : ℕ,
        let u := coxRingNode r m
        let i := coxRingVert r m
        let ePrev := cAdj C (coxRingNode r (m + 6)) u
        let eNext := cAdj C u (coxRingNode r (m + 1))
        (coxMiss mask i = r → ePrev ∧ eNext) ∧
        (coxMiss mask i ≠ r → (eNext ↔ ¬ ePrev)) := by
      intro m
      let t : Fin 7 := ⟨m % 7, Nat.mod_lt _ (by omega)⟩
      have hu_eq : coxRingNode r m = coxRingNode r t.1 := (coxRingNode_mod7 r m).symm
      have hi_eq : coxRingVert r m = coxRingVert r t.1 := (coxRingVert_mod7 r m).symm
      have hp_eq : coxRingNode r (m + 6) = coxRingNode r (t.1 + 6) := by
        rw [← coxRingNode_mod7 r (m + 6), ← coxRingNode_mod7 r (t.1 + 6)]
        congr 1; dsimp only [t]; omega
      have hn_eq : coxRingNode r (m + 1) = coxRingNode r (t.1 + 1) := by
        rw [← coxRingNode_mod7 r (m + 1), ← coxRingNode_mod7 r (t.1 + 1)]
        congr 1; dsimp only [t]; omega
      dsimp only
      rw [hu_eq, hi_eq, hp_eq, hn_eq]
      let u := coxRingNode r t.1
      let hub : Fin 28 := ⟨21 + (coxRingVert r t.1).1, by have := (coxRingVert r t.1).2; omega⟩
      let wN := coxRingNode r (t.1 + 1)
      let wP := coxRingNode r (t.1 + 6)
      have h3d := coxRingNode_three_distinct r t
      have hdeg_u := (hdeg2 hC hC28).2 u
      have hsub : Finset.univ.filter (fun w => cAdj C u w) ⊆ {hub, wN, wP} := by
        intro w hw
        have hc := (Finset.mem_filter.mp hw).2
        have hadj : Coxeter.Adj u w := by
          obtain ⟨j, ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩⟩ := hc
          · rw [← hj1, ← hj2]; exact hC.2.2 j
          · rw [← hj1, ← hj2]; exact (hC.2.2 j).symm
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact (coxRingNode_nbrs r t w).mp hadj
      have hcount3 : (if cAdj C u hub then 1 else 0) + (if cAdj C u wN then 1 else 0) +
          (if cAdj C u wP then 1 else 0) = 2 := by
        have hfilt : (Finset.univ.filter (fun w => cAdj C u w)) =
            ({hub, wN, wP} : Finset (Fin 28)).filter (fun w => cAdj C u w) := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), h⟩, fun h => h.2⟩
        rw [hfilt] at hdeg_u
        have hsum_f : (({hub, wN, wP} : Finset (Fin 28)).filter (fun w => cAdj C u w)).card =
            ∑ w ∈ ({hub, wN, wP} : Finset (Fin 28)), if cAdj C u w then 1 else 0 := by
          rw [Finset.card_filter]
        rw [hsum_f,
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h3d.1, h3d.2.1⟩),
          Finset.sum_pair (h3d.2.2 : wN ≠ wP)] at hdeg_u
        rw [add_assoc]
        exact hdeg_u
      have hsym_prev : cAdj C wP u ↔ cAdj C u wP :=
        ⟨fun ⟨j, h⟩ => ⟨j, h.symm⟩, fun ⟨j, h⟩ => ⟨j, h.symm⟩⟩
      have hsym_hub : cAdj C u hub ↔ cAdj C hub u :=
        ⟨fun ⟨j, h⟩ => ⟨j, h.symm⟩, fun ⟨j, h⟩ => ⟨j, h.symm⟩⟩
      have hhub_iff : ¬ cAdj C u hub ↔ coxMiss mask (coxRingVert r t.1) = r := by
        rw [hsym_hub, hmask_eq]
        have hu_form : u = ⟨7 * r.1 + (coxRingVert r t.1).1, by have := (coxRingVert r t.1).2; omega⟩ := rfl
        rw [hu_form, hmiss (coxRingVert r t.1) r]
        exact eq_comm
      constructor
      · intro hm_eq
        have hnh : ¬ cAdj C u hub := hhub_iff.mpr hm_eq
        rw [ite_eq_right hnh] at hcount3
        by_cases h1 : cAdj C u wN <;> by_cases h2 : cAdj C u wP
        · exact ⟨hsym_prev.mpr h2, h1⟩
        · simp [h1, h2] at hcount3
        · simp [h1, h2] at hcount3
        · simp [h1, h2] at hcount3
      · intro hm_ne
        have hh : cAdj C u hub := by
          by_contra hnh; exact hm_ne (hhub_iff.mp hnh)
        rw [ite_eq_left hh] at hcount3
        change cAdj C u wN ↔ ¬ cAdj C wP u
        rw [hsym_prev]
        by_cases h1 : cAdj C u wN <;> by_cases h2 : cAdj C u wP
        · simp [h1, h2] at hcount3
        · exact ⟨fun _ => h2, fun _ => h1⟩
        · exact ⟨fun h => absurd h h1, fun h => absurd h2 h⟩
        · simp [h1, h2] at hcount3
    -- Induct on `k ≤ 6` to match `coxRingEdge mask r st k` and verify every no-spoke consistency check!
    have hind : ∀ k : ℕ, k ≤ 6 →
        (cAdj C (coxRingNode r (st + k)) (coxRingNode r (st + k + 1)) ↔
          coxRingEdge mask r st k = true) ∧
        (∀ j : ℕ, j < k → coxMiss mask (coxRingVert r (st + j + 1)) = r →
          coxRingEdge mask r st j = true) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨?_, fun j hj => by omega⟩
        simp only [Nat.add_zero, coxRingEdge, iff_true]
        exact ((hlocal st).1 hst_lt.2).2
      | succ k ih =>
        intro hk6
        obtain ⟨ih_edge, ih_ok⟩ := ih (by omega)
        have hprev_node : coxRingNode r (st + k + 1 + 6) = coxRingNode r (st + k) := by
          rw [← coxRingNode_mod7 r (st + k + 1 + 6), ← coxRingNode_mod7 r (st + k)]
          congr 1; omega
        have hloc := hlocal (st + k + 1)
        dsimp only at hloc
        rw [hprev_node] at hloc
        by_cases hmr : coxMiss mask (coxRingVert r (st + k + 1)) = r
        · have hboth := hloc.1 hmr
          have hprev_true : coxRingEdge mask r st k = true := ih_edge.mp hboth.1
          refine ⟨?_, ?_⟩
          · simp only [coxRingEdge, hmr, beq_self_eq_true, ↓reduceIte, iff_true]
            exact hboth.2
          · intro j hj hjm
            by_cases hjk : j = k
            · subst hjk; exact hprev_true
            · exact ih_ok j (by omega) hjm
        · have hflip := hloc.2 hmr
          have hbeq : (coxMiss mask (coxRingVert r (st + k + 1)) == r) = false := beq_false_of_ne hmr
          refine ⟨?_, ?_⟩
          · simp only [coxRingEdge, hbeq, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true']
            rw [← Nat.add_assoc st k 1, hflip, ih_edge]
            cases coxRingEdge mask r st k <;> simp
          · intro j hj hjm
            by_cases hjk : j = k
            · subst hjk; exact absurd hjm hmr
            · exact ih_ok j (by omega) hjm
    obtain ⟨h6_edge, h6_ok⟩ := hind 6 le_rfl
    have h6_true : coxRingEdge mask r st 6 = true := by
      have hst_prev := ((hlocal st).1 hst_lt.2).1
      have hst6 : coxRingNode r (st + 6 + 1) = coxRingNode r st := by
        rw [← coxRingNode_mod7 r (st + 6 + 1), ← coxRingNode_mod7 r st]
        congr 1; omega
      rw [← hst6] at hst_prev
      exact h6_edge.mp hst_prev
    refine ⟨?_, fun k => (hind k.1 (by omega)).1⟩
    unfold coxRingValid
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨hst_lt.1, h6_true⟩, fun j hj => ?_⟩
    change (if coxMiss mask (coxRingVert r (st + j + 1)) == r then coxRingEdge mask r st j else true) = true
    by_cases hjm : coxMiss mask (coxRingVert r (st + j + 1)) = r
    · simp only [hjm, beq_self_eq_true, ↓reduceIte]; exact h6_ok j hj hjm
    · simp only [beq_false_of_ne hjm, Bool.false_eq_true, ↓reduceIte]
  -- Step 4: Therefore `coxTwoFactorValid mask = true`, and every edge of `C` satisfies `coxTwoFactorAdj mask`!
  have hvalid : coxTwoFactorValid mask = true := by
    unfold coxTwoFactorValid
    simp [(hring_char 0).1, (hring_char 1).1, (hring_char 2).1]
  have hedge_imp : ∀ u v : Fin 28, cAdj C u v → coxTwoFactorAdj mask u v = true := by
    intro u v hc
    have hadj : Coxeter.Adj u v := by
      obtain ⟨j, ⟨hj1, hj2⟩ | ⟨hj1, hj2⟩⟩ := hc
      · rw [← hj1, ← hj2]; exact hC.2.2 j
      · rw [← hj1, ← hj2]; exact (hC.2.2 j).symm
    unfold coxTwoFactorAdj
    by_cases hu : u.1 < 21 <;> by_cases hv : v.1 < 21
    · have hnu : ¬ (21 ≤ u.1) := by omega
      have hnv : ¬ (21 ≤ v.1) := by omega
      rw [dite_eq_right (fun h => hnv h.2), dite_eq_right (fun h => hnu h.1), dite_eq_left ⟨hu, hv⟩]
      have hsame_r : u.1 / 7 = v.1 / 7 := coxeter_adj_ring_same_block u v hadj hu hv
      let r : Fin 3 := ⟨u.1 / 7, by omega⟩
      rw [ite_eq_right (by simp [hsame_r])]
      simp only [List.any_eq_true, List.mem_range]
      obtain ⟨t, ht⟩ := coxRingNode_bijective r u hu rfl
      have hnbr := (coxRingNode_nbrs r t v).mp (ht.symm ▸ hadj)
      rcases hnbr with hhub | hnext | hprev
      · exfalso; have := congrArg Fin.val hhub; dsimp at this; omega
      · let st := coxRingStart mask r
        let k : Fin 7 := ⟨(t.1 + 7 - st % 7) % 7, Nat.mod_lt _ (by omega)⟩
        have hstk : coxRingNode r (st + k.1) = u := by
          rw [← ht, ← coxRingNode_mod7 r (st + k.1), ← coxRingNode_mod7 r t.1]
          congr 1; dsimp only [k]; omega
        have hstk1 : coxRingNode r (st + k.1 + 1) = v := by
          rw [hnext, ← coxRingNode_mod7 r (st + k.1 + 1), ← coxRingNode_mod7 r (t.1 + 1)]
          congr 1; dsimp only [k]; omega
        refine ⟨k.1, k.2, ?_⟩
        change (((u == coxRingNode r (st + k.1) && v == coxRingNode r (st + k.1 + 1)) ||
          (u == coxRingNode r (st + k.1 + 1) && v == coxRingNode r (st + k.1))) &&
          coxRingEdge mask r st k.1) = true
        simp only [hstk, hstk1, beq_self_eq_true, Bool.and_self, Bool.true_or, Bool.true_and]
        refine ((hring_char r).2 k).mp ?_
        change cAdj C (coxRingNode r (st + k.1)) (coxRingNode r (st + k.1 + 1))
        rw [hstk, hstk1]; exact hc
      · let st := coxRingStart mask r
        let k : Fin 7 := ⟨(t.1 + 6 + 7 - st % 7) % 7, Nat.mod_lt _ (by omega)⟩
        have hstk : coxRingNode r (st + k.1) = v := by
          rw [hprev, ← coxRingNode_mod7 r (st + k.1), ← coxRingNode_mod7 r (t.1 + 6)]
          congr 1; dsimp only [k]; omega
        have hstk1 : coxRingNode r (st + k.1 + 1) = u := by
          rw [← ht, ← coxRingNode_mod7 r (st + k.1 + 1), ← coxRingNode_mod7 r t.1]
          congr 1; dsimp only [k]; omega
        refine ⟨k.1, k.2, ?_⟩
        change (((u == coxRingNode r (st + k.1) && v == coxRingNode r (st + k.1 + 1)) ||
          (u == coxRingNode r (st + k.1 + 1) && v == coxRingNode r (st + k.1))) &&
          coxRingEdge mask r st k.1) = true
        simp only [hstk, hstk1, beq_self_eq_true, Bool.and_self, Bool.or_true, Bool.true_and]
        refine ((hring_char r).2 k).mp ?_
        change cAdj C (coxRingNode r (st + k.1)) (coxRingNode r (st + k.1 + 1))
        rw [hstk, hstk1]; exact hcAdj_symm hc
    · have hv21 : 21 ≤ v.1 := by omega
      rw [dite_eq_left ⟨hu, hv21⟩]
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
      let r : Fin 3 := ⟨u.1 / 7, by omega⟩
      let i : Fin 7 := ⟨u.1 % 7, Nat.mod_lt _ (by omega)⟩
      refine ⟨coxeter_adj_ring_hub u v hadj hu hv21, ?_⟩
      intro hmr
      have hnot := (hmiss i r).mpr (by rw [← hmask_eq]; exact hmr.symm)
      have hv_eq : v = ⟨21 + i.1, by omega⟩ := Fin.ext (by have := coxeter_adj_ring_hub u v hadj hu hv21; dsimp [i]; omega)
      have hu_eq : u = ⟨7 * r.1 + i.1, by omega⟩ := Fin.ext (by dsimp [r, i]; omega)
      rw [← hv_eq, ← hu_eq] at hnot
      exact hnot (hcAdj_symm hc)
    · have hu21 : 21 ≤ u.1 := by omega
      rw [dite_eq_right (fun h => hu h.1), dite_eq_left ⟨hu21, hv⟩]
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
      let r : Fin 3 := ⟨v.1 / 7, by omega⟩
      let i : Fin 7 := ⟨v.1 % 7, Nat.mod_lt _ (by omega)⟩
      refine ⟨coxeter_adj_hub_ring u v hadj hu21 hv, ?_⟩
      intro hmr
      have hnot := (hmiss i r).mpr (by rw [← hmask_eq]; exact hmr.symm)
      have hu_eq : u = ⟨21 + i.1, by omega⟩ := Fin.ext (by have := coxeter_adj_hub_ring u v hadj hu21 hv; dsimp [i]; omega)
      have hv_eq : v = ⟨7 * r.1 + i.1, by omega⟩ := Fin.ext (by dsimp [r, i]; omega)
      rw [← hu_eq, ← hv_eq] at hnot
      exact hnot hc
    · exact absurd hadj (fun h => coxeter_adj_hub_hub_false u v h (by omega) (by omega))
  -- Step 5: `coxCut_valid` separates `0` from some `w : Fin 28`, contradicting connectivity of `C`!
  obtain ⟨hcut0, ⟨w, hcutw⟩, hcut_eq⟩ := coxCut_valid mask hvalid
  have hconst_C : ∀ (k : ℕ) (hk : k < C.length),
      coxCut mask (C[k]'hk) = coxCut mask (C[0]'(by omega)) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hstep : cAdj C (C[k]'(by omega)) (C[k + 1]'hk) := by
        refine ⟨⟨k, by omega⟩, Or.inl ⟨rfl, ?_⟩⟩
        congr 1; exact Nat.mod_eq_of_lt hk
      exact (hcut_eq _ _ (hedge_imp _ _ hstep)).symm.trans (ih (by omega))
  have hC_all := (hdeg2 hC hC28).1
  obtain ⟨i0, hi0, hC0⟩ := List.getElem_of_mem (hC_all 0)
  obtain ⟨iw, hiw, hCw⟩ := List.getElem_of_mem (hC_all w)
  have h0eq := hconst_C i0 hi0
  have hweq := hconst_C iw hiw
  rw [hC0] at h0eq
  rw [hCw] at hweq
  rw [hcut0] at h0eq
  rw [hcutw] at hweq
  have : false = true := hweq.trans h0eq.symm
  cases this

/-- Exact circumference of the Coxeter graph: `c(Coxeter) = 27`. -/
theorem coxeter_circumference_eq_27 : circumference Coxeter = 27 := by
  have hge := coxeter_and_truncCoxeter_invariants.2.1
  have hle : circumference Coxeter ≤ 28 := by simpa using circumference_le_card Coxeter
  have hne : circumference Coxeter ≠ 28 := by
    intro h
    exact coxeter_not_hamiltonian ((isHamiltonian_iff_circumference_eq_card (by decide)).mpr h)
  omega

/-- **Theorem 2 Corollary (Exact Unconditional Coxeter & Truncated Coxeter Profile):**
`Coxeter` (`n = 28`) is cubic, non-Hamiltonian, traceable, with exact `c(Coxeter) = 27` and
`lp_V(Coxeter) = 28`; its triangle truncation `TriangleTruncation Coxeter` (`n = 84`) is
non-Hamiltonian, traceable, with exact `c(T(Coxeter)) = 81` and `lp_V(T(Coxeter)) = 84`. -/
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
  have hinv := coxeter_and_truncCoxeter_invariants
  have hlp28 : longestPathOrder Coxeter = 28 :=
    (isTraceable_iff_longestPathOrder_eq_card).mp hinv.2.2.2.2.1
  refine ⟨coxeter_isCubic, hinv.1, coxeter_not_hamiltonian, coxeter_circumference_eq_27,
    hlp28, hinv.2.2.2.2.1, ?_, ?_, ?_, hinv.2.2.2.2.2⟩
  · rw [cubic_truncation_isHamiltonian_iff coxeter_isCubic]; exact coxeter_not_hamiltonian
  · rw [cubic_truncation_circumference_eq_three_mul coxeter_isCubic, coxeter_circumference_eq_27]
  · rw [cubic_truncation_longestPathOrder_eq_three_mul coxeter_isCubic, hlp28]

end CoxeterNonHamiltonian

/-! ## Section 4: Graph-Level Non-Cayleyness of `P_10`, `T(P_10)`, `Cox_28`, `T(Cox_28)` -/

section SporadicsNotCayley

/-- The `5` maximal independent sets of size `4` in `Petersen` (the `5` stars of `Kneser(5, 2)`). -/
def petersenStar (a : Fin 5) : Finset (Fin 10) :=
  match a.1 with
  | 0 => {0, 2, 8, 9}
  | 1 => {0, 3, 6, 7}
  | 2 => {1, 3, 5, 9}
  | 3 => {1, 4, 7, 8}
  | _ => {2, 4, 5, 6}

/-- The `2`-element subset of `Fin 5` indexing each vertex of `Petersen ≅ Kneser(5, 2)`. -/
def petersenPair (v : Fin 10) : Finset (Fin 5) :=
  Finset.univ.filter (fun a : Fin 5 => v ∈ petersenStar a)

theorem petersenStar_card (a : Fin 5) : (petersenStar a).card = 4 := by
  decide +revert

theorem petersenStar_indep (a : Fin 5) :
    ∀ u ∈ petersenStar a, ∀ v ∈ petersenStar a, ¬ Petersen.Adj u v := by
  decide +revert

theorem petersenStar_inj : Function.Injective petersenStar := by
  decide

theorem petersenPair_card (v : Fin 10) : (petersenPair v).card = 2 := by
  decide +revert

theorem petersenPair_inj : Function.Injective petersenPair := by
  decide

theorem petersen_quad_is_star :
    ∀ u₁ u₂ u₃ u₄ : Fin 10, u₁.1 < u₂.1 → u₂.1 < u₃.1 → u₃.1 < u₄.1 →
      ¬ Petersen.Adj u₁ u₂ → ¬ Petersen.Adj u₁ u₃ → ¬ Petersen.Adj u₁ u₄ →
      ¬ Petersen.Adj u₂ u₃ → ¬ Petersen.Adj u₂ u₄ → ¬ Petersen.Adj u₃ u₄ →
      ∃ a : Fin 5, ∀ x : Fin 10, (x = u₁ ∨ x = u₂ ∨ x = u₃ ∨ x = u₄) ↔ x ∈ petersenStar a := by
  decide

/-- Every `4`-element independent set of `Petersen` is one of the `5` stars `petersenStar a`. -/
theorem petersen_indep4_eq_star (S : Finset (Fin 10)) (hcard : S.card = 4)
    (hind : ∀ u ∈ S, ∀ v ∈ S, ¬ Petersen.Adj u v) :
    ∃ a : Fin 5, S = petersenStar a := by
  have h1 : S.Nonempty := Finset.card_pos.mp (by omega)
  let u₁ := S.min' h1
  have hu₁ : u₁ ∈ S := Finset.min'_mem S h1
  let S₁ := S.erase u₁
  have hS₁c : S₁.card = 3 := by rw [Finset.card_erase_of_mem hu₁, hcard]
  have h2 : S₁.Nonempty := Finset.card_pos.mp (by omega)
  let u₂ := S₁.min' h2
  have hu₂ : u₂ ∈ S₁ := Finset.min'_mem S₁ h2
  let S₂ := S₁.erase u₂
  have hS₂c : S₂.card = 2 := by rw [Finset.card_erase_of_mem hu₂, hS₁c]
  have h3 : S₂.Nonempty := Finset.card_pos.mp (by omega)
  let u₃ := S₂.min' h3
  have hu₃ : u₃ ∈ S₂ := Finset.min'_mem S₂ h3
  let S₃ := S₂.erase u₃
  have hS₃c : S₃.card = 1 := by rw [Finset.card_erase_of_mem hu₃, hS₂c]
  obtain ⟨u₄, hS₃eq⟩ := Finset.card_eq_one.mp hS₃c
  have hu₄ : u₄ ∈ S₃ := by rw [hS₃eq]; simp
  have hS_eq : S = {u₁, u₂, u₃, u₄} := by
    have ha : insert u₃ S₃ = S₂ := Finset.insert_erase hu₃
    have hb : insert u₂ S₂ = S₁ := Finset.insert_erase hu₂
    have hc : insert u₁ S₁ = S := Finset.insert_erase hu₁
    rw [← hc, ← hb, ← ha, hS₃eq]
  have hu₂S : u₂ ∈ S := Finset.mem_of_mem_erase hu₂
  have hu₃S₁ : u₃ ∈ S₁ := Finset.mem_of_mem_erase hu₃
  have hu₃S : u₃ ∈ S := Finset.mem_of_mem_erase hu₃S₁
  have hu₄S₂ : u₄ ∈ S₂ := Finset.mem_of_mem_erase hu₄
  have hu₄S₁ : u₄ ∈ S₁ := Finset.mem_of_mem_erase hu₄S₂
  have hu₄S : u₄ ∈ S := Finset.mem_of_mem_erase hu₄S₁
  have hlt12 : u₁.1 < u₂.1 := lt_of_le_of_ne (Finset.min'_le S u₂ hu₂S)
    (fun h => (Finset.mem_erase.mp hu₂).1 (Fin.ext h.symm))
  have hlt23 : u₂.1 < u₃.1 := lt_of_le_of_ne (Finset.min'_le S₁ u₃ hu₃S₁)
    (fun h => (Finset.mem_erase.mp hu₃).1 (Fin.ext h.symm))
  have hlt34 : u₃.1 < u₄.1 := lt_of_le_of_ne (Finset.min'_le S₂ u₄ hu₄S₂)
    (fun h => (Finset.mem_erase.mp hu₄).1 (Fin.ext h.symm))
  obtain ⟨a, ha⟩ := petersen_quad_is_star u₁ u₂ u₃ u₄ hlt12 hlt23 hlt34
    (hind u₁ hu₁ u₂ hu₂S) (hind u₁ hu₁ u₃ hu₃S) (hind u₁ hu₁ u₄ hu₄S)
    (hind u₂ hu₂S u₃ hu₃S) (hind u₂ hu₂S u₄ hu₄S) (hind u₃ hu₃S u₄ hu₄S)
  refine ⟨a, ?_⟩
  rw [hS_eq]
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ha x

theorem petersen_aut_image_star (σ : AutGroup Petersen) (a : Fin 5) :
    ∃ b : Fin 5, (petersenStar a).image σ.1 = petersenStar b := by
  refine petersen_indep4_eq_star ((petersenStar a).image σ.1) ?_ ?_
  · rw [Finset.card_image_of_injective _ σ.1.injective, petersenStar_card]
  · intro u hu v hv
    obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
    rw [σ.2 u₀ v₀]
    exact petersenStar_indep a u₀ hu₀ v₀ hv₀

noncomputable def petersenStarMap (σ : AutGroup Petersen) (a : Fin 5) : Fin 5 :=
  Classical.choose (petersen_aut_image_star σ a)

theorem petersenStarMap_spec (σ : AutGroup Petersen) (a : Fin 5) :
    (petersenStar a).image σ.1 = petersenStar (petersenStarMap σ a) :=
  Classical.choose_spec (petersen_aut_image_star σ a)

theorem petersenStarMap_mul (σ τ : AutGroup Petersen) (a : Fin 5) :
    petersenStarMap (σ * τ) a = petersenStarMap σ (petersenStarMap τ a) := by
  apply petersenStar_inj
  rw [← petersenStarMap_spec, ← petersenStarMap_spec, ← petersenStarMap_spec]
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨τ.1 y, ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩

theorem petersenStarMap_one (a : Fin 5) : petersenStarMap 1 a = a := by
  apply petersenStar_inj
  rw [← petersenStarMap_spec]
  ext x
  simp only [Finset.mem_image]
  exact ⟨fun ⟨y, hy, h⟩ => h ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

/-- Injective group homomorphism `AutGroup Petersen →* Equiv.Perm (Fin 5)` induced by the action on
the `5` maximal independent sets of size `4`. -/
noncomputable def petersenAutToS5 : AutGroup Petersen →* Equiv.Perm (Fin 5) where
  toFun σ :=
    { toFun := petersenStarMap σ
      invFun := petersenStarMap σ⁻¹
      left_inv := fun a => by rw [← petersenStarMap_mul, inv_mul_cancel, petersenStarMap_one]
      right_inv := fun a => by rw [← petersenStarMap_mul, mul_inv_cancel, petersenStarMap_one] }
  map_one' := Equiv.ext petersenStarMap_one
  map_mul' σ τ := Equiv.ext (petersenStarMap_mul σ τ)

theorem petersenAutToS5_star (σ : AutGroup Petersen) (a : Fin 5) :
    (petersenStar a).image σ.1 = petersenStar (petersenAutToS5 σ a) :=
  petersenStarMap_spec σ a

theorem petersenAutToS5_pair (σ : AutGroup Petersen) (v : Fin 10) :
    (petersenPair v).image (petersenAutToS5 σ) = petersenPair (σ.1 v) := by
  ext b
  simp only [petersenPair, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [← petersenAutToS5_star]
    exact Finset.mem_image.mpr ⟨v, ha, rfl⟩
  · intro hb
    let a := (petersenAutToS5 σ).symm b
    have hab : petersenAutToS5 σ a = b := (petersenAutToS5 σ).apply_symm_apply b
    refine ⟨a, ?_, hab⟩
    rw [← hab, ← petersenAutToS5_star] at hb
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.mp hb
    exact σ.1.injective hwv ▸ hw

theorem petersenAutToS5_injective : Function.Injective petersenAutToS5 := by
  intro σ₁ σ₂ heq
  apply Subtype.ext; apply Equiv.ext; intro v
  apply petersenPair_inj
  rw [← petersenAutToS5_pair σ₁ v, ← petersenAutToS5_pair σ₂ v, heq]

/-- **Theorem 4(1a) Graph-Level Non-Cayleyness of the Petersen Graph:**
`Petersen` admits no regular subgroup in `Aut(Petersen)`. -/
theorem petersen_not_cayley : ¬ IsCayleyGraph Petersen := by
  intro hcay
  obtain ⟨R, hRcard, _, hfree⟩ := hcay.exists_subgroup_card_eq
  let R' : Subgroup (Equiv.Perm (Fin 5)) := R.map petersenAutToS5
  have hR'card : Nat.card R' = 10 := by
    have h10 : Fintype.card (Fin 10) = 10 := by decide
    rw [← h10, ← hRcard]
    exact Nat.card_congr (Subgroup.equivMapOfInjective R petersenAutToS5 petersenAutToS5_injective).symm
  refine s5_no_regular_subgroup_order_10 R' hR'card ?_
  intro π hπR' hπ1 s hs2 hsfix
  obtain ⟨σ, hσR, rfl⟩ := Subgroup.mem_map.mp hπR'
  have hσ1 : σ ≠ 1 := fun h => hπ1 (by rw [h, map_one])
  have hex_v : ∀ s : Finset (Fin 5), s.card = 2 → ∃ v : Fin 10, petersenPair v = s := by
    have : ∀ a b : Fin 5, a ≠ b → ∃ v : Fin 10, petersenPair v = {a, b} := by decide
    intro s hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
    exact this a b hab
  obtain ⟨v, hv⟩ := hex_v s hs2
  have hfix_v : σ.1 v = v := by
    apply petersenPair_inj
    rw [← petersenAutToS5_pair, hv, hsfix]
  exact hfree σ hσR hσ1 v hfix_v

/-- **Theorem 4(1b) Graph-Level Non-Cayleyness of Truncated Petersen (`n = 30`):**
`TriangleTruncation Petersen` admits no regular subgroup in its automorphism group. -/
theorem truncPetersen_not_cayley : ¬ IsCayleyGraph (TriangleTruncation Petersen) := by
  refine cliqueReplacement_not_cayley_of_no_subgroup (fun v => le_of_eq (petersen_isCubic v).symm) ?_
  intro R hR
  have h30 : Fintype.card Petersen.Dart = 30 := truncPetersen_invariants.1
  rw [h30] at hR
  let R' : Subgroup (Equiv.Perm (Fin 5)) := R.map petersenAutToS5
  have hR'30 : Nat.card R' = 30 := by
    rw [← hR]
    exact Nat.card_congr (Subgroup.equivMapOfInjective R petersenAutToS5 petersenAutToS5_injective).symm
  exact s5_no_subgroup_order_30 R' hR'30

/-- A family of `28` automorphisms of `Coxeter`, one sending `21` to each vertex.
Composing the inverse of the map for `u` with the map for `v` sends `u` to `v`. -/
def coxTrans28Fn (v : Fin 28) (x : Fin 28) : Fin 28 :=
  match v.1 with
  | 0  => ![1, 2, 23, 16, 19, 15, 22, 21, 24, 7, 17, 12, 14, 10, 6, 4, 11, 27, 5, 25, 13, 0, 3, 9, 20, 26, 18, 8] x
  | 1  => ![0, 21, 7, 12, 26, 5, 6, 2, 17, 23, 24, 16, 3, 20, 22, 18, 11, 8, 15, 25, 13, 1, 14, 9, 10, 19, 4, 27] x
  | 2  => ![1, 0, 6, 27, 13, 8, 22, 3, 14, 4, 17, 25, 24, 18, 23, 7, 26, 16, 9, 12, 19, 2, 21, 5, 20, 11, 10, 15] x
  | 3  => ![24, 17, 20, 27, 13, 8, 10, 2, 21, 23, 0, 9, 1, 7, 4, 18, 19, 5, 25, 15, 26, 3, 14, 16, 6, 11, 22, 12] x
  | 4  => ![25, 18, 14, 21, 7, 9, 11, 3, 22, 24, 1, 10, 2, 8, 5, 19, 20, 6, 26, 16, 27, 4, 15, 17, 0, 12, 23, 13] x
  | 5  => ![26, 19, 15, 22, 8, 10, 12, 4, 23, 25, 2, 11, 3, 9, 6, 20, 14, 0, 27, 17, 21, 5, 16, 18, 1, 13, 24, 7] x
  | 6  => ![0, 1, 22, 15, 18, 14, 21, 27, 23, 13, 16, 11, 20, 9, 5, 3, 10, 26, 4, 24, 12, 6, 2, 8, 19, 25, 17, 7] x
  | 7  => ![9, 11, 13, 27, 20, 16, 23, 12, 4, 10, 5, 24, 26, 3, 21, 18, 22, 0, 14, 15, 1, 7, 25, 8, 6, 17, 19, 2] x
  | 8  => ![10, 24, 17, 14, 21, 7, 12, 13, 4, 27, 25, 6, 11, 5, 22, 2, 16, 15, 1, 23, 19, 8, 3, 20, 18, 0, 9, 26] x
  | 9  => ![11, 13, 27, 6, 5, 4, 25, 23, 22, 16, 1, 19, 2, 15, 7, 10, 17, 21, 12, 24, 14, 9, 8, 20, 0, 26, 3, 18] x
  | 10 => ![8, 13, 27, 6, 0, 1, 22, 24, 25, 17, 4, 14, 3, 18, 12, 9, 16, 26, 7, 23, 19, 10, 11, 20, 5, 21, 2, 15] x
  | 11 => ![9, 23, 16, 19, 26, 12, 7, 13, 1, 27, 22, 6, 8, 0, 25, 3, 17, 18, 4, 24, 14, 11, 2, 20, 15, 5, 10, 21] x
  | 12 => ![10, 8, 22, 1, 2, 3, 24, 26, 27, 19, 6, 16, 5, 20, 7, 11, 18, 21, 9, 25, 14, 12, 13, 15, 0, 23, 4, 17] x
  | 13 => ![8, 10, 24, 3, 2, 1, 22, 27, 26, 20, 5, 16, 6, 19, 11, 7, 14, 25, 9, 21, 18, 13, 12, 17, 4, 23, 0, 15] x
  | 14 => ![17, 24, 3, 2, 23, 16, 20, 18, 8, 25, 22, 11, 15, 13, 21, 12, 5, 0, 7, 26, 6, 14, 10, 4, 1, 9, 19, 27] x
  | 15 => ![18, 25, 4, 3, 24, 17, 14, 19, 9, 26, 23, 12, 16, 7, 22, 13, 6, 1, 8, 27, 0, 15, 11, 5, 2, 10, 20, 21] x
  | 16 => ![19, 26, 5, 4, 25, 18, 15, 20, 10, 27, 24, 13, 17, 8, 23, 7, 0, 2, 9, 21, 1, 16, 12, 6, 3, 11, 14, 22] x
  | 17 => ![24, 10, 8, 22, 1, 2, 3, 20, 26, 27, 19, 6, 16, 5, 14, 7, 11, 18, 21, 9, 25, 17, 12, 13, 15, 0, 23, 4] x
  | 18 => ![25, 11, 9, 23, 2, 3, 4, 14, 27, 21, 20, 0, 17, 6, 15, 8, 12, 19, 22, 10, 26, 18, 13, 7, 16, 1, 24, 5] x
  | 19 => ![16, 20, 27, 13, 11, 9, 23, 26, 24, 5, 10, 4, 12, 3, 15, 14, 0, 22, 18, 21, 1, 19, 17, 6, 8, 25, 7, 2] x
  | 20 => ![16, 19, 15, 22, 1, 2, 23, 17, 12, 14, 10, 21, 24, 7, 27, 5, 25, 13, 6, 4, 11, 20, 26, 18, 8, 0, 3, 9] x
  | 21 => ![0, 1, 22, 8, 13, 27, 6, 14, 3, 18, 24, 25, 17, 4, 7, 23, 19, 12, 9, 16, 26, 21, 2, 15, 10, 11, 20, 5] x
  | 22 => ![8, 10, 24, 17, 20, 27, 13, 1, 7, 2, 21, 23, 0, 9, 15, 26, 4, 18, 19, 5, 25, 22, 12, 3, 14, 16, 6, 11] x
  | 23 => ![16, 19, 26, 5, 6, 27, 20, 9, 18, 7, 25, 21, 11, 14, 2, 22, 10, 3, 1, 8, 24, 23, 15, 12, 4, 0, 13, 17] x
  | 24 => ![17, 20, 27, 6, 0, 21, 14, 10, 19, 8, 26, 22, 12, 15, 3, 23, 11, 4, 2, 9, 25, 24, 16, 13, 5, 1, 7, 18] x
  | 25 => ![18, 14, 21, 0, 1, 22, 15, 11, 20, 9, 27, 23, 13, 16, 4, 24, 12, 5, 3, 10, 26, 25, 17, 7, 6, 2, 8, 19] x
  | 26 => ![19, 16, 23, 2, 1, 22, 15, 12, 17, 7, 24, 21, 10, 14, 5, 27, 11, 4, 6, 13, 25, 26, 20, 9, 3, 0, 8, 18] x
  | _  => ![20, 16, 23, 2, 3, 24, 17, 13, 15, 11, 22, 25, 8, 18, 6, 26, 7, 0, 5, 12, 21, 27, 19, 9, 1, 4, 10, 14] x

/-- Explicit `12`-element vertex stabilizer `Stab_{Aut(Coxeter)}(21)`. -/
def coxStab12Fn (j : Fin 12) (x : Fin 28) : Fin 28 :=
  match j.1 with
  | 0  => ![0, 1, 22, 8, 13, 27, 6, 14, 3, 18, 24, 25, 17, 4, 7, 23, 19, 12, 9, 16, 26, 21, 2, 15, 10, 11, 20, 5] x
  | 1  => ![0, 6, 27, 13, 8, 22, 1, 14, 4, 17, 25, 24, 18, 3, 7, 26, 16, 9, 12, 19, 23, 21, 5, 20, 11, 10, 15, 2] x
  | 2  => ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] x
  | 3  => ![0, 6, 5, 4, 3, 2, 1, 7, 13, 12, 11, 10, 9, 8, 14, 20, 19, 18, 17, 16, 15, 21, 27, 26, 25, 24, 23, 22] x
  | 4  => ![14, 17, 20, 16, 19, 15, 18, 0, 3, 6, 2, 5, 1, 4, 7, 10, 13, 9, 12, 8, 11, 21, 24, 27, 23, 26, 22, 25] x
  | 5  => ![14, 18, 15, 19, 16, 20, 17, 0, 4, 1, 5, 2, 6, 3, 7, 11, 8, 12, 9, 13, 10, 21, 25, 22, 26, 23, 27, 24] x
  | 6  => ![14, 17, 24, 3, 4, 25, 18, 7, 16, 12, 23, 26, 9, 19, 0, 27, 8, 1, 6, 13, 22, 21, 20, 10, 2, 5, 11, 15] x
  | 7  => ![14, 18, 25, 4, 3, 24, 17, 7, 19, 9, 26, 23, 12, 16, 0, 22, 13, 6, 1, 8, 27, 21, 15, 11, 5, 2, 10, 20] x
  | 8  => ![7, 9, 23, 16, 19, 26, 12, 0, 13, 1, 27, 22, 6, 8, 14, 25, 3, 17, 18, 4, 24, 21, 11, 2, 20, 15, 5, 10] x
  | 9  => ![7, 12, 26, 19, 16, 23, 9, 0, 8, 6, 22, 27, 1, 13, 14, 24, 4, 18, 17, 3, 25, 21, 10, 5, 15, 20, 2, 11] x
  | 10 => ![7, 9, 11, 13, 8, 10, 12, 14, 16, 18, 20, 15, 17, 19, 0, 2, 4, 6, 1, 3, 5, 21, 23, 25, 27, 22, 24, 26] x
  | _  => ![7, 12, 10, 8, 13, 11, 9, 14, 19, 17, 15, 20, 18, 16, 0, 5, 3, 1, 6, 4, 2, 21, 26, 24, 22, 27, 25, 23] x

theorem coxTrans28Fn_inj (v : Fin 28) : Function.Injective (coxTrans28Fn v) := by
  decide +revert

theorem coxTrans28Fn_adj (v : Fin 28) :
    ∀ x y : Fin 28, coxeterAdjBool (coxTrans28Fn v x) (coxTrans28Fn v y) = coxeterAdjBool x y := by
  decide +revert

theorem coxTrans28Fn_21 (v : Fin 28) : coxTrans28Fn v 21 = v := by
  decide +revert

theorem coxStab12Fn_inj (j : Fin 12) : Function.Injective (coxStab12Fn j) := by
  decide +revert

theorem coxStab12Fn_adj (j : Fin 12) :
    ∀ x y : Fin 28, coxeterAdjBool (coxStab12Fn j x) (coxStab12Fn j y) = coxeterAdjBool x y := by
  decide +revert

theorem coxStab12Fn_21 (j : Fin 12) : coxStab12Fn j 21 = 21 := by
  decide +revert

theorem coxStab12Fn_triple_inj :
    ∀ j₁ j₂ : Fin 12,
      coxStab12Fn j₁ 0 = coxStab12Fn j₂ 0 →
      coxStab12Fn j₁ 7 = coxStab12Fn j₂ 7 →
      coxStab12Fn j₁ 1 = coxStab12Fn j₂ 1 → j₁ = j₂ := by
  decide

noncomputable def coxTrans28Aut (v : Fin 28) : AutGroup Coxeter :=
  ⟨Equiv.ofBijective (coxTrans28Fn v) (Finite.injective_iff_bijective.mp (coxTrans28Fn_inj v)),
    by
      intro x y
      rw [coxeter_adj_iff, coxeter_adj_iff]
      change coxeterAdjBool (coxTrans28Fn v x) (coxTrans28Fn v y) = true ↔ coxeterAdjBool x y = true
      rw [coxTrans28Fn_adj]⟩

noncomputable def coxStab12Aut (j : Fin 12) : AutGroup Coxeter :=
  ⟨Equiv.ofBijective (coxStab12Fn j) (Finite.injective_iff_bijective.mp (coxStab12Fn_inj j)),
    by
      intro x y
      rw [coxeter_adj_iff, coxeter_adj_iff]
      change coxeterAdjBool (coxStab12Fn j x) (coxStab12Fn j y) = true ↔ coxeterAdjBool x y = true
      rw [coxStab12Fn_adj]⟩

/-- The Coxeter graph is vertex-transitive. -/
theorem coxeter_isVertexTransitive : IsVertexTransitive Coxeter := by
  intro u v
  let τ : AutGroup Coxeter := coxTrans28Aut v * (coxTrans28Aut u)⁻¹
  refine ⟨{ toEquiv := τ.1, map_rel_iff' := fun {a b} => τ.2 a b }, ?_⟩
  change coxTrans28Fn v ((coxTrans28Aut u).1.symm u) = v
  have hu : (coxTrans28Aut u).1.symm u = 21 := by
    apply (coxTrans28Aut u).1.injective
    rw [(coxTrans28Aut u).1.apply_symm_apply]
    exact (coxTrans28Fn_21 u).symm
  rw [hu]
  exact coxTrans28Fn_21 v

/-- The Coxeter graph is connected. -/
theorem coxeter_connected : Coxeter.Connected := by
  have hP : IsSimplePath Coxeter coxeterPath28 := by decide
  obtain ⟨w, _, hw⟩ := hP.exists_walk_isPath
  have hall : ∀ v : Fin 28, v ∈ coxeterPath28 := by decide
  refine ⟨fun u v => ?_⟩
  exact ⟨(w.takeUntil u (hw.symm ▸ hall u)).reverse.append (w.takeUntil v (hw.symm ▸ hall v))⟩

/-- **Rigidity of `AutGroup Coxeter`:**
Any automorphism of `Coxeter` fixing `(21, 0, 7, 1)` is the identity (24-step forcing chain). -/
theorem coxeter_aut_rigidity (σ : AutGroup Coxeter)
    (h21 : σ.1 21 = 21) (h0 : σ.1 0 = 0) (h7 : σ.1 7 = 7) (h1 : σ.1 1 = 1) :
    σ = 1 := by
  have fix_last : ∀ (u a b v : Fin 28),
      σ.1 u = u → σ.1 a = a → σ.1 b = b →
      (∀ x : Fin 28, Coxeter.Adj u x ↔ x = a ∨ x = b ∨ x = v) →
      v ≠ a → v ≠ b → σ.1 v = v := by
    intro u a b v hu ha hb hnbr hva hvb
    have hadj : Coxeter.Adj u (σ.1 v) := by
      rw [← hu, σ.2]; exact (hnbr v).mpr (Or.inr (Or.inr rfl))
    rcases (hnbr (σ.1 v)).mp hadj with h | h | h
    · exact absurd (σ.1.injective (h.trans ha.symm)) hva
    · exact absurd (σ.1.injective (h.trans hb.symm)) hvb
    · exact h
  have fix_adj : ∀ (u₁ u₂ a v w : Fin 28),
      σ.1 u₁ = u₁ → σ.1 u₂ = u₂ → σ.1 a = a →
      (∀ x : Fin 28, Coxeter.Adj u₁ x ↔ x = a ∨ x = v ∨ x = w) →
      v ≠ a → Coxeter.Adj u₂ v → ¬ Coxeter.Adj u₂ w → σ.1 v = v := by
    intro u₁ u₂ a v w hu1 hu2 ha hnbr hva hv2 hnw2
    have hadj : Coxeter.Adj u₁ (σ.1 v) := by
      rw [← hu1, σ.2]; exact (hnbr v).mpr (Or.inr (Or.inl rfl))
    rcases (hnbr (σ.1 v)).mp hadj with h | h | h
    · exact absurd (σ.1.injective (h.trans ha.symm)) hva
    · exact h
    · exfalso; apply hnw2; rw [← hu2, ← h, σ.2]; exact hv2
  have fix_d2 : ∀ (u₁ u₂ a v w : Fin 28),
      σ.1 u₁ = u₁ → σ.1 u₂ = u₂ → σ.1 a = a →
      (∀ x : Fin 28, Coxeter.Adj u₁ x ↔ x = a ∨ x = v ∨ x = w) →
      v ≠ a →
      (∃ z : Fin 28, Coxeter.Adj v z ∧ Coxeter.Adj z u₂) →
      (¬ ∃ z : Fin 28, Coxeter.Adj w z ∧ Coxeter.Adj z u₂) →
      σ.1 v = v := by
    intro u₁ u₂ a v w hu1 hu2 ha hnbr hva ⟨z, hz1, hz2⟩ hnw2
    have hadj : Coxeter.Adj u₁ (σ.1 v) := by
      rw [← hu1, σ.2]; exact (hnbr v).mpr (Or.inr (Or.inl rfl))
    rcases (hnbr (σ.1 v)).mp hadj with h | h | h
    · exact absurd (σ.1.injective (h.trans ha.symm)) hva
    · exact h
    · exfalso; apply hnw2
      refine ⟨σ.1 z, ?_, ?_⟩
      · rw [← h, σ.2]; exact hz1
      · rw [← hu2, σ.2]; exact hz2
  have fix_d3 : ∀ (u₁ u₂ a v w : Fin 28),
      σ.1 u₁ = u₁ → σ.1 u₂ = u₂ → σ.1 a = a →
      (∀ x : Fin 28, Coxeter.Adj u₁ x ↔ x = a ∨ x = v ∨ x = w) →
      v ≠ a →
      (∃ z₁ z₂ : Fin 28, Coxeter.Adj v z₁ ∧ Coxeter.Adj z₁ z₂ ∧ Coxeter.Adj z₂ u₂) →
      (¬ ∃ z₁ z₂ : Fin 28, Coxeter.Adj w z₁ ∧ Coxeter.Adj z₁ z₂ ∧ Coxeter.Adj z₂ u₂) →
      σ.1 v = v := by
    intro u₁ u₂ a v w hu1 hu2 ha hnbr hva ⟨z₁, z₂, hz1, hz2, hz3⟩ hnw3
    have hadj : Coxeter.Adj u₁ (σ.1 v) := by
      rw [← hu1, σ.2]; exact (hnbr v).mpr (Or.inr (Or.inl rfl))
    rcases (hnbr (σ.1 v)).mp hadj with h | h | h
    · exact absurd (σ.1.injective (h.trans ha.symm)) hva
    · exact h
    · exfalso; apply hnw3
      refine ⟨σ.1 z₁, σ.1 z₂, ?_, ?_, ?_⟩
      · rw [← h, σ.2]; exact hz1
      · rw [σ.2]; exact hz2
      · rw [← hu2, σ.2]; exact hz3
  have h14 : σ.1 14 = 14 := fix_last 21 0 7 14 h21 h0 h7 (by decide) (by decide) (by decide)
  have h6  : σ.1 6  = 6  := fix_last 0 1 21 6 h0 h1 h21 (by decide) (by decide) (by decide)
  have h9  : σ.1 9  = 9  := fix_d3 7 1 21 9 12 h7 h1 h21 (by decide) (by decide) (by decide) (by decide)
  have h12 : σ.1 12 = 12 := fix_last 7 9 21 12 h7 h9 h21 (by decide) (by decide) (by decide)
  have h2  : σ.1 2  = 2  := fix_d2 1 9 0 2 22 h1 h9 h0 (by decide) (by decide) (by decide) (by decide)
  have h22 : σ.1 22 = 22 := fix_last 1 0 2 22 h1 h0 h2 (by decide) (by decide) (by decide)
  have h18 : σ.1 18 = 18 := fix_d2 14 22 21 18 17 h14 h22 h21 (by decide) (by decide) (by decide) (by decide)
  have h17 : σ.1 17 = 17 := fix_last 14 18 21 17 h14 h18 h21 (by decide) (by decide) (by decide)
  have h5  : σ.1 5  = 5  := fix_d2 6 12 0 5 27 h6 h12 h0 (by decide) (by decide) (by decide) (by decide)
  have h27 : σ.1 27 = 27 := fix_last 6 0 5 27 h6 h0 h5 (by decide) (by decide) (by decide)
  have h23 : σ.1 23 = 23 := fix_adj 9 2 7 23 11 h9 h2 h7 (by decide) (by decide) (by decide) (by decide)
  have h11 : σ.1 11 = 11 := fix_last 9 7 23 11 h9 h7 h23 (by decide) (by decide) (by decide)
  have h3  : σ.1 3  = 3  := fix_last 2 1 23 3 h2 h1 h23 (by decide) (by decide) (by decide)
  have h16 : σ.1 16 = 16 := fix_last 23 2 9 16 h23 h2 h9 (by decide) (by decide) (by decide)
  have h26 : σ.1 26 = 26 := fix_adj 12 5 7 26 10 h12 h5 h7 (by decide) (by decide) (by decide) (by decide)
  have h10 : σ.1 10 = 10 := fix_last 12 7 26 10 h12 h7 h26 (by decide) (by decide) (by decide)
  have h4  : σ.1 4  = 4  := fix_last 5 6 26 4 h5 h6 h26 (by decide) (by decide) (by decide)
  have h24 : σ.1 24 = 24 := fix_last 3 2 4 24 h3 h2 h4 (by decide) (by decide) (by decide)
  have h20 : σ.1 20 = 20 := fix_last 17 14 24 20 h17 h14 h24 (by decide) (by decide) (by decide)
  have h13 : σ.1 13 = 13 := fix_last 27 6 20 13 h27 h6 h20 (by decide) (by decide) (by decide)
  have h25 : σ.1 25 = 25 := fix_last 11 9 13 25 h11 h9 h13 (by decide) (by decide) (by decide)
  have h15 : σ.1 15 = 15 := fix_last 18 14 25 15 h18 h14 h25 (by decide) (by decide) (by decide)
  have h8  : σ.1 8  = 8  := fix_last 22 1 15 8 h22 h1 h15 (by decide) (by decide) (by decide)
  have h19 : σ.1 19 = 19 := fix_last 16 20 23 19 h16 h20 h23 (by decide) (by decide) (by decide)
  apply Subtype.ext; apply Equiv.ext; intro v
  change σ.1 v = v
  fin_cases v <;> assumption

/-- Exact automorphism group order of the Coxeter graph: `|Aut(Coxeter)| = 336`. -/
theorem coxeter_aut_card_eq_336 : Nat.card (AutGroup Coxeter) = 336 := by
  let : Fintype (AutGroup Coxeter) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  apply le_antisymm
  · -- Upper bound `≤ 336`: inject `AutGroup Coxeter` into the `28 * 3 * 2 * 2 = 336` valid 4-tuples!
    let Frame := (a : Fin 28) × (b : Coxeter.neighborFinset a) ×
      (↥((Coxeter.neighborFinset a).erase b.1) × ↥((Coxeter.neighborFinset b.1).erase a))
    let toFrame : AutGroup Coxeter → Frame := fun σ =>
      ⟨σ.1 21,
       ⟨σ.1 0, (mem_neighborFinset _ _ _).mpr ((σ.2 21 0).mpr (by decide))⟩,
       (⟨σ.1 7, Finset.mem_erase.mpr ⟨fun h => absurd (σ.1.injective h) (by decide),
         (mem_neighborFinset _ _ _).mpr ((σ.2 21 7).mpr (by decide))⟩⟩,
        ⟨σ.1 1, Finset.mem_erase.mpr ⟨fun h => absurd (σ.1.injective h) (by decide),
         (mem_neighborFinset _ _ _).mpr ((σ.2 0 1).mpr (by decide))⟩⟩)⟩
    have hinj : Function.Injective toFrame := by
      intro σ₁ σ₂ heq
      have h21 : σ₁.1 21 = σ₂.1 21 := congrArg Sigma.fst heq
      have h21' : (σ₂⁻¹ * σ₁).1 21 = 21 := by
        change σ₂.1.symm (σ₁.1 21) = 21; rw [h21, σ₂.1.symm_apply_apply]
      have h0 : σ₁.1 0 = σ₂.1 0 := congrArg (fun x : Frame => x.2.1.1) heq
      have h7 : σ₁.1 7 = σ₂.1 7 := congrArg (fun x : Frame => x.2.2.1.1) heq
      have h1 : σ₁.1 1 = σ₂.1 1 := congrArg (fun x : Frame => x.2.2.2.1) heq
      have h0' : (σ₂⁻¹ * σ₁).1 0 = 0 := by
        change σ₂.1.symm (σ₁.1 0) = 0; rw [h0, σ₂.1.symm_apply_apply]
      have h7' : (σ₂⁻¹ * σ₁).1 7 = 7 := by
        change σ₂.1.symm (σ₁.1 7) = 7; rw [h7, σ₂.1.symm_apply_apply]
      have h1' : (σ₂⁻¹ * σ₁).1 1 = 1 := by
        change σ₂.1.symm (σ₁.1 1) = 1; rw [h1, σ₂.1.symm_apply_apply]
      exact (eq_of_inv_mul_eq_one (coxeter_aut_rigidity (σ₂⁻¹ * σ₁) h21' h0' h7' h1')).symm
    have hcard_F : Fintype.card Frame = 336 := by
      simp only [Frame, Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe]
      have hinner : ∀ (a : Fin 28) (b : Coxeter.neighborFinset a),
          ((Coxeter.neighborFinset b.1).erase a).card = 2 := by
        intro a b
        have hab : a ∈ Coxeter.neighborFinset b.1 :=
          (mem_neighborFinset _ _ _).mpr ((mem_neighborFinset _ _ _).mp b.2).symm
        rw [Finset.card_erase_of_mem hab, ← SimpleGraph.degree, coxeter_isCubic b.1]
      have hmid : ∀ (a : Fin 28) (b : Coxeter.neighborFinset a),
          ((Coxeter.neighborFinset a).erase b.1).card = 2 := by
        intro a b
        rw [Finset.card_erase_of_mem b.2, ← SimpleGraph.degree, coxeter_isCubic a]
      have hdeg3 : ∀ a : Fin 28, Coxeter.degree a = 3 := coxeter_isCubic
      simp_rw [hinner, hmid, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        SimpleGraph.card_neighborFinset_eq_degree, hdeg3, smul_eq_mul]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    calc Fintype.card (AutGroup Coxeter) ≤ Fintype.card Frame := Fintype.card_le_of_injective toFrame hinj
      _ = 336 := hcard_F
  · -- Lower bound `336 ≤`: inject `Fin 28 × Fin 12` via `(v, j) ↦ coxTrans28Aut v * coxStab12Aut j`!
    let prodFn : Fin 28 × Fin 12 → AutGroup Coxeter := fun p => coxTrans28Aut p.1 * coxStab12Aut p.2
    have hinj : Function.Injective prodFn := by
      intro ⟨v₁, j₁⟩ ⟨v₂, j₂⟩ heq
      have hv : v₁ = v₂ := by
        have h21 := congrArg (fun g : AutGroup Coxeter => g.1 21) heq
        change coxTrans28Fn v₁ (coxStab12Fn j₁ 21) = coxTrans28Fn v₂ (coxStab12Fn j₂ 21) at h21
        rw [coxStab12Fn_21, coxStab12Fn_21, coxTrans28Fn_21, coxTrans28Fn_21] at h21
        exact h21
      subst hv
      have hj_aut : coxStab12Aut j₁ = coxStab12Aut j₂ := mul_left_cancel heq
      have hj : j₁ = j₂ := coxStab12Fn_triple_inj j₁ j₂
        (congrArg (fun g : AutGroup Coxeter => g.1 0) hj_aut)
        (congrArg (fun g : AutGroup Coxeter => g.1 7) hj_aut)
        (congrArg (fun g : AutGroup Coxeter => g.1 1) hj_aut)
      exact Prod.ext rfl hj
    calc 336 = Fintype.card (Fin 28 × Fin 12) := by
          rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      _ ≤ Fintype.card (AutGroup Coxeter) := Fintype.card_le_of_injective prodFn hinj

/-- Shift automorphism `coxShiftFn b` packaged in `AutGroup Coxeter`. -/
noncomputable def coxShiftAut (b : Fin 7) : AutGroup Coxeter :=
  ⟨Equiv.ofBijective (coxShiftFn b) (Finite.injective_iff_bijective.mp (coxShiftFn_inj b)),
    by
      intro x y
      rw [coxeter_adj_iff, coxeter_adj_iff]
      change coxeterAdjBool (coxShiftFn b x) (coxShiftFn b y) = true ↔ coxeterAdjBool x y = true
      rw [coxShiftFn_adj]⟩

/-- Scale automorphism `coxScaleFn a` packaged in `AutGroup Coxeter`. -/
noncomputable def coxScaleAut (a : Fin 6) : AutGroup Coxeter :=
  ⟨Equiv.ofBijective (coxScaleFn a) (Finite.injective_iff_bijective.mp (coxScaleFn_inj a)),
    by
      intro x y
      rw [coxeter_adj_iff, coxeter_adj_iff]
      change coxeterAdjBool (coxScaleFn a x) (coxScaleFn a y) = true ↔ coxeterAdjBool x y = true
      rw [coxScaleFn_adj]⟩

private theorem coxScale_shift_comm (a : Fin 6) (b : Fin 7) (v : Fin 28) :
    coxScaleFn a (coxShiftFn b v) =
      coxShiftFn ⟨((a.1 + 1) * b.1) % 7, Nat.mod_lt _ (by omega)⟩ (coxScaleFn a v) := by
  decide +revert

private def coxRepFn (j : Fin 8) (v : Fin 28) : Fin 28 :=
  if hj : j.1 = 0 then v else coxShiftFn ⟨j.1 - 1, by have := hj; omega⟩ (coxTrans28Fn 0 v)

private def coxTrans0Inv : Fin 28 → Fin 28 :=
  ![21, 0, 1, 22, 15, 18, 14, 9, 27, 23, 13, 16, 11, 20, 12, 5, 3, 10, 26, 4, 24, 7, 6, 2, 8, 19, 25, 17]

private def coxRepInvFn (j : Fin 8) (v : Fin 28) : Fin 28 :=
  if j.1 = 0 then v else coxTrans0Inv (coxShiftFn ⟨(7 - (j.1 - 1)) % 7, Nat.mod_lt _ (by omega)⟩ v)

private theorem coxRep_inv (j : Fin 8) (v : Fin 28) :
    coxRepFn j (coxRepInvFn j v) = v := by
  decide +revert

private theorem coxRep_distinct (j₁ j₂ : Fin 8) (hne : j₁ ≠ j₂) (b : Fin 7) :
    coxRepFn j₂ (coxShiftFn b (coxRepInvFn j₂ (coxRepFn j₁ 0))) ≠ coxRepFn j₁ (coxShiftFn 1 0) ∨
    coxRepFn j₂ (coxShiftFn b (coxRepInvFn j₂ (coxRepFn j₁ 21))) ≠ coxRepFn j₁ (coxShiftFn 1 21) := by
  decide +revert

/-- **Sylow-`7` Normalizer Order in `Aut(Coxeter)` (`|N(P_7)| = 42`):**
Every Sylow `7`-subgroup `P` of `AutGroup Coxeter` has normalizer of exact cardinality `42`. -/
theorem coxeter_sylow7_normalizer_card_eq_42 :
    ∀ P : Sylow 7 (AutGroup Coxeter),
      Nat.card (Subgroup.normalizer ((P : Subgroup (AutGroup Coxeter)) : Set (AutGroup Coxeter))) = 42 := by
  let : Fintype (AutGroup Coxeter) := Fintype.ofFinite _
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hG336 : Fintype.card (AutGroup Coxeter) = 336 := by
    rw [← Nat.card_eq_fintype_card]; exact coxeter_aut_card_eq_336
  -- 1. Concrete order-7 shift subgroup `P₀ = {coxShiftAut b | b : Fin 7}`.
  have hshift_mul : ∀ b₁ b₂ : Fin 7,
      coxShiftAut b₁ * coxShiftAut b₂ = coxShiftAut ⟨(b₁.1 + b₂.1) % 7, Nat.mod_lt _ (by omega)⟩ := by
    intro b₁ b₂
    apply Subtype.ext; apply Equiv.ext; intro x
    exact (by decide : ∀ (a b : Fin 7) (v : Fin 28),
      coxShiftFn a (coxShiftFn b v) = coxShiftFn ⟨(a.1 + b.1) % 7, Nat.mod_lt _ (by omega)⟩ v) b₁ b₂ x
  have hshift_zero : coxShiftAut 0 = 1 := by
    apply Subtype.ext; apply Equiv.ext; intro x
    exact (by decide : ∀ v : Fin 28, coxShiftFn 0 v = v) x
  have hshift_inv : ∀ b : Fin 7,
      (coxShiftAut b)⁻¹ = coxShiftAut ⟨(7 - b.1) % 7, Nat.mod_lt _ (by omega)⟩ := by
    intro b
    have hprod : coxShiftAut b * coxShiftAut ⟨(7 - b.1) % 7, Nat.mod_lt _ (by omega)⟩ = 1 := by
      rw [hshift_mul]
      have h0 : (⟨(b.1 + (7 - b.1) % 7) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = 0 := by
        apply Fin.ext; dsimp; omega
      rw [h0, hshift_zero]
    calc (coxShiftAut b)⁻¹
        = (coxShiftAut b)⁻¹ * (coxShiftAut b * coxShiftAut ⟨(7 - b.1) % 7, Nat.mod_lt _ (by omega)⟩) := by
          rw [hprod, mul_one]
      _ = coxShiftAut ⟨(7 - b.1) % 7, Nat.mod_lt _ (by omega)⟩ := by group
  let P₀ : Subgroup (AutGroup Coxeter) :=
    { carrier := {g | ∃ b : Fin 7, g = coxShiftAut b}
      mul_mem' := by rintro _ _ ⟨b₁, rfl⟩ ⟨b₂, rfl⟩; exact ⟨_, hshift_mul b₁ b₂⟩
      one_mem' := ⟨0, hshift_zero.symm⟩
      inv_mem' := by rintro _ ⟨b, rfl⟩; exact ⟨_, hshift_inv b⟩ }
  have hP₀_card : Nat.card P₀ = 7 := by
    let f : Fin 7 → P₀ := fun b => ⟨coxShiftAut b, b, rfl⟩
    have hinj : Function.Injective f := by
      intro b₁ b₂ heq
      have h21 := congrArg (fun x : P₀ => x.1.1 21) heq
      change coxShiftFn b₁ 21 = coxShiftFn b₂ 21 at h21
      exact (by decide : ∀ a b : Fin 7, coxShiftFn a 21 = coxShiftFn b 21 → a = b) b₁ b₂ h21
    have hsurj : Function.Surjective f := fun ⟨_, b, hb⟩ => ⟨b, Subtype.ext hb.symm⟩
    rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_eq_fintype_card, Fintype.card_fin]
  -- 2. Prove `Nat.card (Subgroup.normalizer (P₀ : Set _)) = 42` directly!
  have hnorm_P₀ : Nat.card (Subgroup.normalizer (P₀ : Set (AutGroup Coxeter))) = 42 := by
    apply le_antisymm
    · have hg_hub : ∀ g ∈ Subgroup.normalizer (P₀ : Set (AutGroup Coxeter)), 21 ≤ (g.1 21).1 := by
        intro g hg
        by_contra hlt
        have hlt21 : (g.1 21).1 < 21 := by omega
        have hex_b : ∃ b : Fin 7, Coxeter.Adj (g.1 21) (coxShiftFn b (g.1 21)) := by
          have : ∀ x : Fin 28, x.1 < 21 → ∃ b : Fin 7, Coxeter.Adj x (coxShiftFn b x) := by decide
          exact this (g.1 21) hlt21
        obtain ⟨b, hadj_orb⟩ := hex_b
        have hmem_conj : g⁻¹ * coxShiftAut b * g ∈ P₀ := by
          have := (Subgroup.mem_normalizer_iff.mp hg) (g⁻¹ * coxShiftAut b * g)
          have h1 : g * (g⁻¹ * coxShiftAut b * g) * g⁻¹ = coxShiftAut b := by group
          exact this.mpr (by rw [h1]; exact ⟨b, rfl⟩)
        obtain ⟨c, hc⟩ := hmem_conj
        have h21_adj : Coxeter.Adj 21 (coxShiftFn c 21) := by
          have hstep : g.1 (coxShiftFn c 21) = coxShiftFn b (g.1 21) := by
            have := congrArg (fun h : AutGroup Coxeter => (g * h).1 21) hc
            have hmul : g * (g⁻¹ * coxShiftAut b * g) = coxShiftAut b * g := by group
            rw [hmul] at this
            exact this.symm
          exact (g.2 21 (coxShiftFn c 21)).mp (hstep.symm ▸ hadj_orb)
        exact (by decide : ∀ c : Fin 7, ¬ Coxeter.Adj 21 (coxShiftFn c 21)) c h21_adj
      have hg_conj : ∀ g ∈ Subgroup.normalizer (P₀ : Set (AutGroup Coxeter)),
          ∃ k : Fin 6, g * coxShiftAut 1 * g⁻¹ = coxShiftAut ⟨k.1 + 1, by omega⟩ := by
        intro g hg
        have hmem : g * coxShiftAut 1 * g⁻¹ ∈ P₀ :=
          (Subgroup.mem_normalizer_iff.mp hg (coxShiftAut 1)).mp ⟨1, rfl⟩
        obtain ⟨b, hb⟩ := hmem
        have hb0 : b ≠ 0 := by
          intro h0; subst h0; rw [hshift_zero] at hb
          have h1 : coxShiftAut 1 = 1 := by
            have := congrArg (fun x => g⁻¹ * x * g) hb
            simpa [mul_assoc] using this
          have h21 := congrArg (fun x : AutGroup Coxeter => x.1 21) h1
          exact (by decide : coxShiftFn 1 21 ≠ 21) h21
        have hbpos : 0 < b.1 := Nat.pos_of_ne_zero (fun h => hb0 (Fin.ext h))
        refine ⟨⟨b.1 - 1, by omega⟩, ?_⟩
        convert hb using 2; apply Fin.ext; dsimp; omega
      let enc : Subgroup.normalizer (P₀ : Set (AutGroup Coxeter)) → Fin 7 × Fin 6 := fun g =>
        (⟨(g.1.1 21).1 - 21, by have := (g.1.1 21).2; have := hg_hub g.1 g.2; omega⟩,
         Classical.choose (hg_conj g.1 g.2))
      have hinj : Function.Injective enc := by
        intro g₁ g₂ heq
        apply Subtype.ext
        have h21_eq : g₁.1.1 21 = g₂.1.1 21 := by
          have h1 := congrArg (fun p : Fin 7 × Fin 6 => p.1.1) heq
          dsimp only [enc] at h1
          have hb1 := hg_hub g₁.1 g₁.2
          have hb2 := hg_hub g₂.1 g₂.2
          exact Fin.ext (by omega)
        have hk_eq : Classical.choose (hg_conj g₁.1 g₁.2) = Classical.choose (hg_conj g₂.1 g₂.2) :=
          congrArg Prod.snd heq
        have hconj_eq : g₁.1 * coxShiftAut 1 * g₁.1⁻¹ = g₂.1 * coxShiftAut 1 * g₂.1⁻¹ := by
          rw [Classical.choose_spec (hg_conj g₁.1 g₁.2), Classical.choose_spec (hg_conj g₂.1 g₂.2), hk_eq]
        let h : AutGroup Coxeter := g₂.1⁻¹ * g₁.1
        have hh21 : h.1 21 = 21 := by
          change g₂.1.1.symm (g₁.1.1 21) = 21; rw [h21_eq, g₂.1.1.symm_apply_apply]
        have hh_comm : h * coxShiftAut 1 = coxShiftAut 1 * h := by
          dsimp only [h]
          calc g₂.1⁻¹ * g₁.1 * coxShiftAut 1
              = g₂.1⁻¹ * (g₁.1 * coxShiftAut 1 * g₁.1⁻¹) * g₁.1 := by group
            _ = g₂.1⁻¹ * (g₂.1 * coxShiftAut 1 * g₂.1⁻¹) * g₁.1 := by rw [hconj_eq]
            _ = coxShiftAut 1 * (g₂.1⁻¹ * g₁.1) := by group
        have hh_comm_b : ∀ b : Fin 7, h * coxShiftAut b = coxShiftAut b * h := by
          intro b
          have hpow : ∀ n : ℕ, h * (coxShiftAut 1) ^ n = (coxShiftAut 1) ^ n * h := by
            intro n; induction n with
            | zero => simp
            | succ n ih =>
              rw [pow_succ, ← mul_assoc, ih, mul_assoc, hh_comm, ← mul_assoc]
          have hbeq : coxShiftAut b = (coxShiftAut 1) ^ b.1 := by
            fin_cases b
            · rw [pow_zero]; exact hshift_zero
            · simp
            · rw [pow_succ, pow_one, hshift_mul]; rfl
            · rw [pow_succ, pow_succ, pow_one, hshift_mul, hshift_mul]; rfl
            · rw [pow_succ, pow_succ, pow_succ, pow_one, hshift_mul, hshift_mul, hshift_mul]; rfl
            · rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_one,
                hshift_mul, hshift_mul, hshift_mul, hshift_mul]; rfl
            · rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_succ, pow_one,
                hshift_mul, hshift_mul, hshift_mul, hshift_mul, hshift_mul]; rfl
          rw [hbeq]; exact hpow b.1
        have hstep_comm : ∀ (b : Fin 7) (v : Fin 28), h.1 (coxShiftFn b v) = coxShiftFn b (h.1 v) :=
          fun b v => congrArg (fun x : AutGroup Coxeter => x.1 v) (hh_comm_b b)
        have hfix0 : h.1 0 = 0 := by
          have hadj21 : Coxeter.Adj 21 (h.1 0) := by rw [← hh21, h.2]; decide
          have h3 := (coxHub_nbrs 0 (h.1 0)).mp hadj21
          have hadj01 : Coxeter.Adj (h.1 0) (coxShiftFn 1 (h.1 0)) := by
            rw [← hstep_comm 1 0, h.2]; decide
          rcases h3 with hc | hc | hc
          · exact hc
          · rw [hc] at hadj01; exact absurd hadj01 (by decide)
          · rw [hc] at hadj01; exact absurd hadj01 (by decide)
        have hfix7 : h.1 7 = 7 := by
          have hadj21 : Coxeter.Adj 21 (h.1 7) := by rw [← hh21, h.2]; decide
          have h3 := (coxHub_nbrs 0 (h.1 7)).mp hadj21
          have hadj79 : Coxeter.Adj (h.1 7) (coxShiftFn 2 (h.1 7)) := by
            rw [← hstep_comm 2 7, h.2]; decide
          rcases h3 with hc | hc | hc
          · rw [hc] at hadj79; exact absurd hadj79 (by decide)
          · exact hc
          · rw [hc] at hadj79; exact absurd hadj79 (by decide)
        have hfix1 : h.1 1 = 1 := by
          have : (1 : Fin 28) = coxShiftFn 1 0 := by decide
          rw [this, hstep_comm 1 0, hfix0]
        exact (eq_of_inv_mul_eq_one (coxeter_aut_rigidity h hh21 hfix0 hfix7 hfix1)).symm
      calc Nat.card (Subgroup.normalizer (P₀ : Set (AutGroup Coxeter)))
          ≤ Nat.card (Fin 7 × Fin 6) := Nat.card_le_card_of_injective enc hinj
        _ = 42 := by rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    · have hscale_conj : ∀ a : Fin 6, ∀ b : Fin 7,
          coxScaleAut a * coxShiftAut b * (coxScaleAut a)⁻¹ ∈ P₀ := by
        intro a b
        let k : Fin 7 := ⟨((a.1 + 1) * b.1) % 7, Nat.mod_lt _ (by omega)⟩
        have hmul_eq : coxScaleAut a * coxShiftAut b = coxShiftAut k * coxScaleAut a := by
          apply Subtype.ext; apply Equiv.ext; intro x
          exact coxScale_shift_comm a b x
        refine ⟨k, ?_⟩
        calc coxScaleAut a * coxShiftAut b * (coxScaleAut a)⁻¹
            = coxShiftAut k * coxScaleAut a * (coxScaleAut a)⁻¹ := by rw [hmul_eq]
          _ = coxShiftAut k := by group
      let aff : Fin 7 × Fin 6 → Subgroup.normalizer (P₀ : Set (AutGroup Coxeter)) := fun p =>
        ⟨coxShiftAut p.1 * coxScaleAut p.2, by
          rw [Subgroup.mem_normalizer_iff]
          intro x
          constructor
          · rintro ⟨b, rfl⟩
            have h1 : coxShiftAut p.1 * coxScaleAut p.2 * coxShiftAut b *
                (coxShiftAut p.1 * coxScaleAut p.2)⁻¹ =
                coxShiftAut p.1 * (coxScaleAut p.2 * coxShiftAut b * (coxScaleAut p.2)⁻¹) *
                (coxShiftAut p.1)⁻¹ := by group
            rw [h1]
            exact P₀.mul_mem (P₀.mul_mem ⟨p.1, rfl⟩ (hscale_conj p.2 b)) (P₀.inv_mem ⟨p.1, rfl⟩)
          · intro hx
            obtain ⟨b, hb⟩ := hx
            have hex_inv : ∀ a : Fin 6, ∃ a' : Fin 6, coxScaleAut a * coxScaleAut a' = 1 := by
              intro a
              have : ∀ a : Fin 6, ∃ a' : Fin 6, ∀ v : Fin 28, coxScaleFn a (coxScaleFn a' v) = v := by
                decide
              obtain ⟨a', ha'⟩ := this a
              exact ⟨a', Subtype.ext (Equiv.ext ha')⟩
            obtain ⟨a', ha'⟩ := hex_inv p.2
            have hinv_eq : (coxScaleAut p.2)⁻¹ = coxScaleAut a' := by
              calc (coxScaleAut p.2)⁻¹ = (coxScaleAut p.2)⁻¹ * (coxScaleAut p.2 * coxScaleAut a') := by
                    rw [ha', mul_one]
                _ = coxScaleAut a' := by group
            have hx_eq : x = (coxScaleAut p.2)⁻¹ * ((coxShiftAut p.1)⁻¹ * coxShiftAut b * coxShiftAut p.1) * coxScaleAut p.2 := by
              rw [← hb]; group
            rw [hx_eq, hinv_eq]
            have hmid : (coxShiftAut p.1)⁻¹ * coxShiftAut b * coxShiftAut p.1 ∈ P₀ :=
              P₀.mul_mem (P₀.mul_mem (P₀.inv_mem ⟨p.1, rfl⟩) ⟨b, rfl⟩) ⟨p.1, rfl⟩
            obtain ⟨c, hc⟩ := hmid
            rw [hc]
            have hca' := hscale_conj a' c
            have hinv_a' : (coxScaleAut a')⁻¹ = coxScaleAut p.2 := by rw [← hinv_eq, inv_inv]
            rwa [hinv_a'] at hca'⟩
      have hinj : Function.Injective aff := by
        intro ⟨b₁, a₁⟩ ⟨b₂, a₂⟩ heq
        have hval := congrArg Subtype.val heq
        have h21 := congrArg (fun g : AutGroup Coxeter => g.1 21) hval
        have h22 := congrArg (fun g : AutGroup Coxeter => g.1 22) hval
        have hpair : ∀ (b₁ b₂ : Fin 7) (a₁ a₂ : Fin 6),
            coxShiftFn b₁ (coxScaleFn a₁ 21) = coxShiftFn b₂ (coxScaleFn a₂ 21) →
            coxShiftFn b₁ (coxScaleFn a₁ 22) = coxShiftFn b₂ (coxScaleFn a₂ 22) →
            b₁ = b₂ ∧ a₁ = a₂ := by decide
        obtain ⟨hb, ha⟩ := hpair b₁ b₂ a₁ a₂ h21 h22
        exact Prod.ext hb ha
      calc 42 = Nat.card (Fin 7 × Fin 6) := by
            rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
        _ ≤ Nat.card (Subgroup.normalizer (P₀ : Set (AutGroup Coxeter))) :=
            Nat.card_le_card_of_injective aff hinj
  -- 3. Exhibit all `8` distinct conjugates of `P₀` (`1` and `coxShiftAut k * coxTrans28Aut 0`, `k : Fin 7`),
  --    matching `n_7(AutGroup Coxeter) = 8` via Sylow's Third Theorem!
  let conjRep (j : Fin 8) : AutGroup Coxeter :=
    if _ : j.1 = 0 then 1 else coxShiftAut ⟨j.1 - 1, by omega⟩ * coxTrans28Aut 0
  let conjSub (j : Fin 8) : Subgroup (AutGroup Coxeter) :=
    { carrier := {x | ∃ p ∈ P₀, x = conjRep j * p * (conjRep j)⁻¹}
      mul_mem' := by
        rintro _ _ ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, rfl⟩
        exact ⟨p₁ * p₂, P₀.mul_mem hp₁ hp₂, by group⟩
      one_mem' := ⟨1, P₀.one_mem, by group⟩
      inv_mem' := by
        rintro _ ⟨p, hp, rfl⟩
        exact ⟨p⁻¹, P₀.inv_mem hp, by group⟩ }
  have hconj_card : ∀ j : Fin 8, Nat.card (conjSub j) = 7 := by
    intro j
    rw [← hP₀_card]
    let e : P₀ → conjSub j := fun p => ⟨conjRep j * p.1 * (conjRep j)⁻¹, p.1, p.2, rfl⟩
    have hinj : Function.Injective e := by
      intro p₁ p₂ heq
      apply Subtype.ext
      have h1 : conjRep j * p₁.1 * (conjRep j)⁻¹ = conjRep j * p₂.1 * (conjRep j)⁻¹ :=
        congrArg Subtype.val heq
      calc p₁.1 = (conjRep j)⁻¹ * (conjRep j * p₁.1 * (conjRep j)⁻¹) * conjRep j := by group
        _ = (conjRep j)⁻¹ * (conjRep j * p₂.1 * (conjRep j)⁻¹) * conjRep j := by rw [h1]
        _ = p₂.1 := by group
    have hsurj : Function.Surjective e := by
      rintro ⟨x, p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective e ⟨hinj, hsurj⟩)).symm
  have hconj_norm : ∀ j : Fin 8,
      Nat.card (Subgroup.normalizer ((conjSub j : Subgroup (AutGroup Coxeter)) : Set (AutGroup Coxeter))) = 42 := by
    intro j
    let g := conjRep j
    rw [← hnorm_P₀]
    let f : Subgroup.normalizer (P₀ : Set (AutGroup Coxeter)) →
        Subgroup.normalizer ((conjSub j : Subgroup (AutGroup Coxeter)) : Set (AutGroup Coxeter)) :=
      fun x => ⟨g * x.1 * g⁻¹, by
        rw [Subgroup.mem_normalizer_iff]
        intro y
        constructor
        · rintro ⟨p, hp, rfl⟩
          have h1 : g * x.1 * g⁻¹ * (g * p * g⁻¹) * (g * x.1 * g⁻¹)⁻¹ = g * (x.1 * p * x.1⁻¹) * g⁻¹ := by group
          exact ⟨x.1 * p * x.1⁻¹, (Subgroup.mem_normalizer_iff.mp x.2 p).mp hp, h1⟩
        · rintro ⟨p, hp, hpeq⟩
          have hpeq' : (g * x.1 * g⁻¹) * y * (g * x.1 * g⁻¹)⁻¹ = g * p * g⁻¹ := hpeq
          have hy : y = g * (x.1⁻¹ * p * x.1) * g⁻¹ := by
            calc y = (g * x.1 * g⁻¹)⁻¹ * ((g * x.1 * g⁻¹) * y * (g * x.1 * g⁻¹)⁻¹) * (g * x.1 * g⁻¹) := by group
              _ = (g * x.1 * g⁻¹)⁻¹ * (g * p * g⁻¹) * (g * x.1 * g⁻¹) := by rw [hpeq']
              _ = g * (x.1⁻¹ * p * x.1) * g⁻¹ := by group
          refine ⟨x.1⁻¹ * p * x.1, ?_, hy⟩
          have h2 : x.1 * (x.1⁻¹ * p * x.1) * x.1⁻¹ = p := by group
          exact (Subgroup.mem_normalizer_iff.mp x.2 (x.1⁻¹ * p * x.1)).mpr (by rw [h2]; exact hp)⟩
    have hinj : Function.Injective f := by
      intro x₁ x₂ heq
      apply Subtype.ext
      have h1 : g * x₁.1 * g⁻¹ = g * x₂.1 * g⁻¹ := congrArg Subtype.val heq
      calc x₁.1 = g⁻¹ * (g * x₁.1 * g⁻¹) * g := by group
        _ = g⁻¹ * (g * x₂.1 * g⁻¹) * g := by rw [h1]
        _ = x₂.1 := by group
    have hsurj : Function.Surjective f := by
      intro y
      have hmem : g⁻¹ * y.1 * g ∈ Subgroup.normalizer (P₀ : Set (AutGroup Coxeter)) := by
        rw [Subgroup.mem_normalizer_iff]
        intro p
        have hy := Subgroup.mem_normalizer_iff.mp y.2 (g * p * g⁻¹)
        have hleft : g * p * g⁻¹ ∈ (conjSub j : Set (AutGroup Coxeter)) ↔ p ∈ P₀ := by
          constructor
          · rintro ⟨q, hq, hqe⟩
            have hqp : p = q := by
              calc p = g⁻¹ * (g * p * g⁻¹) * g := by group
                _ = g⁻¹ * (g * q * g⁻¹) * g := by rw [hqe]
                _ = q := by group
            rw [hqp]; exact hq
          · intro hp; exact ⟨p, hp, rfl⟩
        have hright : y.1 * (g * p * g⁻¹) * y.1⁻¹ ∈ (conjSub j : Set (AutGroup Coxeter)) ↔
            (g⁻¹ * y.1 * g) * p * (g⁻¹ * y.1 * g)⁻¹ ∈ P₀ := by
          have heq1 : y.1 * (g * p * g⁻¹) * y.1⁻¹ =
              g * ((g⁻¹ * y.1 * g) * p * (g⁻¹ * y.1 * g)⁻¹) * g⁻¹ := by group
          rw [heq1]
          constructor
          · rintro ⟨q, hq, hqe⟩
            have hqp : (g⁻¹ * y.1 * g) * p * (g⁻¹ * y.1 * g)⁻¹ = q := by
              calc (g⁻¹ * y.1 * g) * p * (g⁻¹ * y.1 * g)⁻¹
                  = g⁻¹ * (g * ((g⁻¹ * y.1 * g) * p * (g⁻¹ * y.1 * g)⁻¹) * g⁻¹) * g := by group
                _ = g⁻¹ * (g * q * g⁻¹) * g := by rw [hqe]
                _ = q := by group
            rw [hqp]; exact hq
          · intro hp; exact ⟨_, hp, rfl⟩
        exact hleft.symm.trans (hy.trans hright)
      refine ⟨⟨g⁻¹ * y.1 * g, hmem⟩, Subtype.ext ?_⟩
      change g * (g⁻¹ * y.1 * g) * g⁻¹ = y.1
      group
    exact (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)).symm
  -- Lift each `conjSub j` to a `Sylow 7 (AutGroup Coxeter)`.
  have hsylow_card7 : ∀ P : Sylow 7 (AutGroup Coxeter), Nat.card P = 7 := by
    intro P
    have h1 := P.card_eq_multiplicity
    rw [h1, Nat.card_eq_fintype_card, hG336]
    have hfac : Nat.factorization 336 7 = 1 := by
      have h336 : (336 : ℕ) = 7 * 48 := by norm_num
      rw [h336, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
        (by decide : Nat.Prime 7).factorization_self,
        Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
    rw [hfac, pow_one]
  have hconj_sylow : ∀ j : Fin 8, ∃ P : Sylow 7 (AutGroup Coxeter), (P : Subgroup (AutGroup Coxeter)) = conjSub j := by
    intro j
    have hisP : IsPGroup 7 (conjSub j) := IsPGroup.of_card (by rw [hconj_card j]; exact (pow_one 7).symm)
    obtain ⟨P, hle⟩ := hisP.exists_le_sylow
    have hcard_ge : Nat.card (P : Subgroup (AutGroup Coxeter)) ≤ Nat.card (conjSub j) := by
      rw [hconj_card j]
      exact le_of_eq (hsylow_card7 P)
    exact ⟨P, (Subgroup.eq_of_le_of_card_ge hle hcard_ge).symm⟩
  let syl8 : Fin 8 → Sylow 7 (AutGroup Coxeter) := fun j => Classical.choose (hconj_sylow j)
  have hsyl8_eq : ∀ j : Fin 8, (syl8 j : Subgroup (AutGroup Coxeter)) = conjSub j :=
    fun j => Classical.choose_spec (hconj_sylow j)
  -- Show all `8` Sylow subgroups `syl8 j` are pairwise distinct via their action on `Fin 28`!
  have hsyl8_inj : Function.Injective syl8 := by
    intro j₁ j₂ heq
    have hsub_eq : conjSub j₁ = conjSub j₂ := by rw [← hsyl8_eq j₁, ← hsyl8_eq j₂, heq]
    have hgen_in : conjRep j₁ * coxShiftAut 1 * (conjRep j₁)⁻¹ ∈ conjSub j₂ := by
      rw [← hsub_eq]
      exact ⟨coxShiftAut 1, ⟨1, rfl⟩, rfl⟩
    obtain ⟨_, ⟨b, rfl⟩, hcomm⟩ := hgen_in
    have hrep_eq : ∀ j : Fin 8, ∀ v : Fin 28, (conjRep j).1 v = coxRepFn j v := by
      intro j v
      dsimp only [conjRep, coxRepFn]
      split_ifs <;> rfl
    have himp : ∀ x y : Fin 28, coxRepFn j₂ y = coxRepFn j₁ x →
        coxRepFn j₂ (coxShiftFn b y) = coxRepFn j₁ (coxShiftFn 1 x) := by
      intro x y hxy
      rw [← hrep_eq j₂ y, ← hrep_eq j₁ x] at hxy
      have hy : y = ((conjRep j₂)⁻¹ * conjRep j₁).1 x := by
        apply (conjRep j₂).1.injective
        change (conjRep j₂).1 y = (conjRep j₂).1 ((conjRep j₂).1.symm ((conjRep j₁).1 x))
        rw [(conjRep j₂).1.apply_symm_apply, hxy]
      rw [← hrep_eq j₂, ← hrep_eq j₁, hy]
      have hact := congrArg (fun z : AutGroup Coxeter => (z * conjRep j₁).1 x) hcomm
      have hL : conjRep j₁ * coxShiftAut 1 * (conjRep j₁)⁻¹ * conjRep j₁ = conjRep j₁ * coxShiftAut 1 := by group
      have hR : conjRep j₂ * coxShiftAut b * (conjRep j₂)⁻¹ * conjRep j₁ =
          conjRep j₂ * (coxShiftAut b * ((conjRep j₂)⁻¹ * conjRep j₁)) := by group
      rw [hL, hR] at hact
      exact hact.symm
    by_contra hne
    rcases coxRep_distinct j₁ j₂ hne b with h0 | h21
    · exact h0 (himp 0 (coxRepInvFn j₂ (coxRepFn j₁ 0)) (coxRep_inv j₂ (coxRepFn j₁ 0)))
    · exact h21 (himp 21 (coxRepInvFn j₂ (coxRepFn j₁ 21)) (coxRep_inv j₂ (coxRepFn j₁ 21)))
  -- By Sylow's Third Theorem, `n_7(AutGroup Coxeter) ≡ 1 [MOD 7]` and `n_7 ∣ 48`, so `n_7 ∈ {1, 8}`!
  have hn7_ge8 : 8 ≤ Nat.card (Sylow 7 (AutGroup Coxeter)) := by
    calc 8 = Nat.card (Fin 8) := by rw [Nat.card_eq_fintype_card]; decide
      _ ≤ Nat.card (Sylow 7 (AutGroup Coxeter)) := Nat.card_le_card_of_injective syl8 hsyl8_inj
  have hn7_eq8 : Nat.card (Sylow 7 (AutGroup Coxeter)) = 8 := by
    have hmod : Nat.card (Sylow 7 (AutGroup Coxeter)) ≡ 1 [MOD 7] := by
      simpa [Nat.card_eq_fintype_card] using card_sylow_modEq_one 7 (AutGroup Coxeter)
    have hdvd48 : Nat.card (Sylow 7 (AutGroup Coxeter)) ∣ 48 := by
      have h1 := Sylow.card_dvd_index (syl8 0)
      have h2 := (syl8 0).toSubgroup.index_mul_card
      rw [hsylow_card7 (syl8 0), Nat.card_eq_fintype_card, hG336] at h2
      have hidx : (syl8 0).toSubgroup.index = 48 := by omega
      rwa [← hidx]
    have hle48 : Nat.card (Sylow 7 (AutGroup Coxeter)) ≤ 48 := Nat.le_of_dvd (by decide) hdvd48
    rw [Nat.ModEq] at hmod
    have hcases : Nat.card (Sylow 7 (AutGroup Coxeter)) = 8 ∨
        Nat.card (Sylow 7 (AutGroup Coxeter)) = 15 ∨
        Nat.card (Sylow 7 (AutGroup Coxeter)) = 22 ∨
        Nat.card (Sylow 7 (AutGroup Coxeter)) = 29 ∨
        Nat.card (Sylow 7 (AutGroup Coxeter)) = 36 ∨
        Nat.card (Sylow 7 (AutGroup Coxeter)) = 43 := by omega
    rcases hcases with h | h | h | h | h | h
    · exact h
    · rw [h] at hdvd48; norm_num at hdvd48
    · rw [h] at hdvd48; norm_num at hdvd48
    · rw [h] at hdvd48; norm_num at hdvd48
    · rw [h] at hdvd48; norm_num at hdvd48
    · rw [h] at hdvd48; norm_num at hdvd48
  -- Hence `syl8 : Fin 8 → Sylow 7 (AutGroup Coxeter)` is surjective!
  have hsyl8_surj : Function.Surjective syl8 := by
    let : Fintype (Sylow 7 (AutGroup Coxeter)) := Fintype.ofFinite _
    have hcard_eq : Fintype.card (Fin 8) = Fintype.card (Sylow 7 (AutGroup Coxeter)) := by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hn7_eq8]
    exact (Fintype.bijective_iff_injective_and_card syl8).mpr ⟨hsyl8_inj, hcard_eq⟩ |>.2
  intro P
  obtain ⟨j, rfl⟩ := hsyl8_surj P
  rw [hsyl8_eq j]
  exact hconj_norm j

/-- **Theorem 4(1c) Graph-Level Non-Cayleyness of the Coxeter Graph (`n = 28`):** -/
theorem coxeter_not_cayley : ¬ IsCayleyGraph Coxeter := by
  let : Fintype (AutGroup Coxeter) := Fintype.ofFinite _
  intro hcay
  obtain ⟨R, hRcard, _, _⟩ := hcay.exists_subgroup_card_eq
  have h28 : Fintype.card (Fin 28) = 28 := by decide
  rw [h28] at hRcard
  have hG336 : Fintype.card (AutGroup Coxeter) = 336 := by
    rw [← Nat.card_eq_fintype_card]; exact coxeter_aut_card_eq_336
  exact (group336_no_subgroup_order_28_or_84 hG336 coxeter_sylow7_normalizer_card_eq_42 R).1 hRcard

/-- **Theorem 4(1d) Graph-Level Non-Cayleyness of Truncated Coxeter (`n = 84`):** -/
theorem truncCoxeter_not_cayley : ¬ IsCayleyGraph (TriangleTruncation Coxeter) := by
  let : Fintype (AutGroup Coxeter) := Fintype.ofFinite _
  refine cliqueReplacement_not_cayley_of_no_subgroup (fun v => le_of_eq (coxeter_isCubic v).symm) ?_
  intro R hR
  have h84 : Fintype.card Coxeter.Dart = 84 := coxeter_and_truncCoxeter_invariants.1
  rw [h84] at hR
  have hG336 : Fintype.card (AutGroup Coxeter) = 336 := by
    rw [← Nat.card_eq_fintype_card]; exact coxeter_aut_card_eq_336
  exact (group336_no_subgroup_order_28_or_84 hG336 coxeter_sylow7_normalizer_card_eq_42 R).2 hR

/-- **Theorem 4(1) Combined Graph-Level Non-Cayleyness of All Four Nontrivial Sporadic Exceptions:**
None of `Petersen`, `TriangleTruncation Petersen`, `Coxeter`, or `TriangleTruncation Coxeter` is
a Cayley graph. -/
theorem sporadics_not_cayley :
    ¬ IsCayleyGraph Petersen ∧
    ¬ IsCayleyGraph (TriangleTruncation Petersen) ∧
    ¬ IsCayleyGraph Coxeter ∧
    ¬ IsCayleyGraph (TriangleTruncation Coxeter) :=
  ⟨petersen_not_cayley, truncPetersen_not_cayley, coxeter_not_cayley, truncCoxeter_not_cayley⟩

end SporadicsNotCayley

/-! ## Section 5: Clean Implementation-Independent Palomar Wrappers -/

section CleanPalomarWrappers

/-- Existence-form wrapper for `genPetersen_alspach_iso`:
`GP(6m + 5, 2) ≃g GP(6m + 5, 3m + 2)` for every `m : ℕ`. -/
theorem genPetersen_alspach_iso_exists (m : ℕ) :
    Nonempty (GenPetersen (6 * m + 5) 2 ≃g GenPetersen (6 * m + 5) (3 * m + 2)) :=
  ⟨genPetersen_alspach_iso m⟩

/-- **Theorem 4(3) Exact Undirected Hamiltonian Cycle Count of `LinePetersen` (`160`):**
Implementation-independent statement: the finite set of undirected edge-sets `cycleEdgeFinset C`
of all Hamiltonian `15`-cycles in `LinePetersen` has exact cardinality `160`. -/
theorem linePetersen_undirected_hamCycle_card_eq_160 :
    ∃ S : Finset (Finset (Sym2 (Fin 15))),
      S.card = 160 ∧
      ∀ E : Finset (Sym2 (Fin 15)), E ∈ S ↔
        ∃ C : List (Fin 15), IsSimpleCycle LinePetersen C ∧ C.length = 15 ∧
          cycleEdgeFinset C = E := by
  have h160 := linePetersen_hamCycle_count_eq_160
  refine ⟨(lpCanonicalHamCycles.map lpCycleEdgeFinset).toFinset, h160.2.2.2.2.1, ?_⟩
  intro E
  constructor
  · intro hE
    rw [List.mem_toFinset, List.mem_map] at hE
    obtain ⟨C, hCmem, rfl⟩ := hE
    have hcanon := (h160.2.2.2.1 C).mpr hCmem
    exact ⟨C, hcanon.1, hcanon.2.1, rfl⟩
  · rintro ⟨C, hC, hC15, rfl⟩
    obtain ⟨C₀, ⟨hC₀mem, hC₀eq⟩, _⟩ := h160.2.2.2.2.2 C hC hC15
    rw [List.mem_toFinset, List.mem_map]
    exact ⟨C₀, hC₀mem, hC₀eq.symm⟩

end CleanPalomarWrappers

end LovaszVT
