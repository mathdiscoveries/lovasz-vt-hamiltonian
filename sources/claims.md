# Canonical Claim Ledger — `lovasz-vt-hamiltonian` (`LovaszVT`)

Source claim ledger for statement-fidelity verification of `lean/Challenge.lean` and `lean/LovaszVT/`.
Every Lean claim (`C1`–`C49`) is enumerated 1-to-1 in exact `Challenge.lean` / `comparator.json` order and scoped to exact checked quantifiers, domains, hypotheses, and conjuncts matching `Challenge.lean` and the companion paper (*Universal Finite-n Circumference Bounds, Exact Cubic Truncation Laws, and Clique-Replacement Healing for Vertex-Transitive Graphs*, <https://mathdiscoveries.org/results/lovasz-vt-hamiltonian>). The single remaining outside-Lean claim (`U1`, Paper Claim 22: exhaustive `1 ≤ n ≤ 15` census of all `269` vertex-transitive graphs) is listed explicitly in Section 2 with its irreducible barrier class matching `lean/BARRIERS.md`.

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Coverage Summary

- **Audited paper claims formalized in pure-kernel Lean 4 (`LovaszVT` + `Challenge.lean`):** **21 of 22** paper claims (all **13 of 13** general mathematical theorems across Prongs 1, 2A, 2B, and 2C(2), plus all concrete extremal witnesses `Petersen`, `TriangleTruncation Petersen`, `Coxeter`, `TriangleTruncation Coxeter`, `B14`, `G17`, `G26`, and `LinePetersen` with exact `160` undirected Hamiltonian cycles).
- **Total compared Lean 4 theorems (`Challenge.lean` / `Solution.lean` / `comparator.json`):** **49 / 49** pure-kernel theorems (`C1`–`C49`: `23` headline main theorem statements and `26` foundational/supporting theorem statements; `378` `#print axioms`-verified declarations across `13` `.lean` files, `52` packet definitions/instances, `0 sorry` outside `Challenge.lean`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only; `32` binder-bearing compared theorems with dedicated kernel-bound `LovaszVT/Sanity.lean` non-vacuity witnesses and `17` binder-free compared theorems; `129` total `Sanity.lean` checks).
- **Outside Lean (`lean/BARRIERS.md`):** **1 of 22** paper claims (`U1`, exhaustive `1 ≤ n ≤ 15` vertex-transitive & Cayley cycle-multiplicity census of `269` graphs; `outside_lean_class: external_compute_scale`).

---

## Section 1: Compared Lean 4 Theorem Claims (`C1`–`C49`)

### 1.1 Prong 1 — Menger, Watkins, DeVos Two-Cycle Rerouting, & Universal Circumference Law (`C1`–`C9`, Paper Claims 1–8)

- **C1 (`LovaszVT.menger_vertex_transversal` — supporting; Paper Claim 1, Menger 1927):**
  For every finite simple graph G on a type V (with decidable equality), vertex subsets A, B : Finset V, and k : ℕ, if every (A, B)-vertex-separator S : Finset V satisfies k ≤ S.card, then there exists a family Ps : Fin k → List V of k pairwise vertex-disjoint simple (A, B)-paths in G.

- **C2 (`LovaszVT.transitive_hitting_card_mul_ge` — supporting; Paper Claim 2, Lemma 1.1):**
  For every finite nonempty vertex-transitive simple graph G on V, subsets A, B : Finset V, and r : ℕ, if r ≤ (A ∩ B.image σ).card for every graph automorphism σ : G ≃g G, then r * Fintype.card V ≤ A.card * B.card.

- **C3 (`LovaszVT.vt_three_connected` — supporting; Paper Claim 3, Lemma 1.2, Watkins 1970):**
  Every finite connected vertex-transitive simple graph G on V in which every vertex v : V satisfies 3 ≤ G.degree v is 3-vertex-connected (IsKVertexConnected G 3).

- **C4 (`LovaszVT.two_longest_cycles_inter_ge_three` — supporting; Paper Claim 4, Lemma 1.3, DeVos 2023):**
  In every 3-vertex-connected finite simple graph G on V, any two simple cycles C₁, C₂ : List V of length equal to circumference G with distinct vertex sets C₁.toFinset ≠ C₂.toFinset satisfy 3 ≤ (C₁.toFinset ∩ C₂.toFinset).card.

- **C5 (`LovaszVT.exists_refined_separator_hit_ge_two` — supporting; Paper Claim 5, Lemma 1.4):**
  In every 3-vertex-connected finite simple graph G on V, if C₁, C₂ : List V are two longest simple cycles (length equal to circumference G) with C₁.toFinset ≠ C₂.toFinset minimizing k := (C₁.toFinset ∩ C₂.toFinset).card among all pairs of longest simple cycles with distinct vertex sets, then 3 ≤ k and there exists B : Finset V with B.card ≤ sElem k such that 2 ≤ (B ∩ C₃.toFinset).card for every simple cycle C₃ of length equal to circumference G.

- **C6 (`LovaszVT.theorem1A_universal_3c5_ge_5n3` — main; Paper Claim 6, Theorem 1(1)):**
  For every finite connected vertex-transitive simple graph G on V with 3 ≤ Fintype.card V, we have 5 * Fintype.card V ^ 3 ≤ 3 * circumference G ^ 5 and bNew (Fintype.card V) ≤ circumference G.

- **C7 (`LovaszVT.theorem1A_unique_equality_1125` — main; Paper Claim 7, Theorem 1(2)):**
  For all natural numbers k ≥ 3, n ≥ 1, and t ≥ 1 satisfying k * n ≤ t ^ 2 and 2 * n ≤ sElem k * t, equality 3 * t ^ 5 = 5 * n ^ 3 holds if and only if k = 5, n = 1125, and t = 75.

- **C8 (`LovaszVT.theorem1A_babai_crossover_64` — main; Paper Claim 8a, Theorem 1(3)):**
  For all n : Fin 64 with 3 ≤ n.1, bNew n.1 = babaiBound n.1; moreover, bNew 64 = 15, babaiBound 64 = 14, bDevos 444 = 37, babaiBound 444 = 37, bDevos 445 = 38, babaiBound 445 = 37, bNew 1125 = 75, and 3 * 75 ^ 5 = 5 * 1125 ^ 3.

- **C9 (`LovaszVT.theorem1A_devos_crossover_445` — main; Paper Claim 8b, Theorem 1(3)):**
  For all n : Fin 445 with 3 ≤ n.1, bDevos n.1 = babaiBound n.1; moreover, bDevos 445 = 38 and babaiBound 445 = 37.

### 1.2 Prong 2A — Exact Cubic Triangle-Truncation Laws, Petersen, & Coxeter (`C10`–`C24`, Paper Claims 9–11)

- **C10 (`LovaszVT.cubic_truncation_circumference_eq_three_mul` — main; Paper Claim 9a, Theorem 2):**
  For every finite nonempty cubic simple graph G on V (IsCubic G), circumference (TriangleTruncation G) = 3 * circumference G.

- **C11 (`LovaszVT.cubic_truncation_isHamiltonian_iff` — main; Paper Claim 9b, Theorem 2):**
  For every finite nonempty cubic simple graph G on V (IsCubic G), IsHamiltonian (TriangleTruncation G) holds if and only if IsHamiltonian G holds.

- **C12 (`LovaszVT.cubic_truncation_longestPathOrder_eq_three_mul` — main; Paper Claim 9c, Theorem 2):**
  For every finite nonempty cubic simple graph G on V (IsCubic G), longestPathOrder (TriangleTruncation G) = 3 * longestPathOrder G.

- **C13 (`LovaszVT.cubic_truncation_isTraceable_iff` — main; Paper Claim 9d, Theorem 2):**
  For every finite nonempty cubic simple graph G on V (IsCubic G), IsTraceable (TriangleTruncation G) holds if and only if IsTraceable G holds.

- **C14 (`LovaszVT.petersen_isCubic` — supporting; Paper Claim 10a):**
  The Petersen graph Petersen = GenPetersen 5 2 on Fin 10 is cubic (IsCubic Petersen).

- **C15 (`LovaszVT.petersen_isVertexTransitive` — supporting; Paper Claim 10b):**
  The Petersen graph Petersen on Fin 10 is vertex-transitive (IsVertexTransitive Petersen).

- **C16 (`LovaszVT.petersen_connected` — supporting; Paper Claim 10c):**
  The Petersen graph Petersen on Fin 10 is connected (Petersen.Connected).

- **C17 (`LovaszVT.petersen_girth_five` — supporting; Paper Claim 10d):**
  The Petersen graph Petersen has no triangles (for all a, b, c : Fin 10, ¬ (Petersen.Adj a b ∧ Petersen.Adj b c ∧ Petersen.Adj c a)), no 4-cycles (for all a, b, c, d : Fin 10 with a ≠ c and b ≠ d, ¬ (Petersen.Adj a b ∧ Petersen.Adj b c ∧ Petersen.Adj c d ∧ Petersen.Adj d a)), and contains a simple cycle of length 5 (HasCycleOfLength Petersen 5).

- **C18 (`LovaszVT.petersen_not_hamiltonian` — supporting; Paper Claim 10e):**
  The Petersen graph Petersen is not Hamiltonian (¬ IsHamiltonian Petersen).

- **C19 (`LovaszVT.petersen_circumference_eq_nine` — supporting; Paper Claim 10f):**
  The Petersen graph Petersen has exact circumference 9 (circumference Petersen = 9).

- **C20 (`LovaszVT.petersen_longestPathOrder_eq_ten` — supporting; Paper Claim 10g):**
  The Petersen graph Petersen has exact longest-path order 10 (longestPathOrder Petersen = 10).

- **C21 (`LovaszVT.truncPetersen_invariants` — main; Paper Claim 10h, Theorem 2 Corollary):**
  TriangleTruncation Petersen satisfies Fintype.card Petersen.Dart = 30, circumference (TriangleTruncation Petersen) = 27, ¬ IsHamiltonian (TriangleTruncation Petersen), longestPathOrder (TriangleTruncation Petersen) = 30, and IsTraceable (TriangleTruncation Petersen).

- **C22 (`LovaszVT.coxeter_isVertexTransitive` — supporting; Paper Claim 11a):**
  The Coxeter graph Coxeter on Fin 28 is vertex-transitive (IsVertexTransitive Coxeter).

- **C23 (`LovaszVT.coxeter_connected` — supporting; Paper Claim 11b):**
  The Coxeter graph Coxeter on Fin 28 is connected (Coxeter.Connected).

- **C24 (`LovaszVT.coxeter_and_truncCoxeter_exact` — main; Paper Claim 11c, Theorem 2 Corollary / Tutte 1960):**
  Coxeter and TriangleTruncation Coxeter satisfy IsCubic Coxeter, Fintype.card Coxeter.Dart = 84, ¬ IsHamiltonian Coxeter, circumference Coxeter = 27, longestPathOrder Coxeter = 28, IsTraceable Coxeter, ¬ IsHamiltonian (TriangleTruncation Coxeter), circumference (TriangleTruncation Coxeter) = 81, longestPathOrder (TriangleTruncation Coxeter) = 84, and IsTraceable (TriangleTruncation Coxeter).

### 1.3 Prong 2B — `d`-Clique Replacement, Supereulerian Equivalence, `d ≥ 4` VT Healing, & Sharpness Witnesses (`C25`–`C35`, Paper Claims 12–18)

- **C25 (`LovaszVT.cliqueReplacement_hamiltonian_iff_supereulerian` — main; Paper Claim 12, Theorem 3(1), Harary–Nash-Williams 1965 / Alspach–Dobson 2015):**
  For every finite d-regular simple graph G on V with 3 ≤ d and 2 ≤ Fintype.card V, IsHamiltonian (CliqueReplacement G) holds if and only if IsSupereulerian G holds.

- **C26 (`LovaszVT.cliqueReplacement_even_regular_hamiltonian` — main; Paper Claim 13, Theorem 3(2)):**
  For every finite connected (2 * m)-regular simple graph G on V with 2 ≤ m, CliqueReplacement G is Hamiltonian (IsHamiltonian (CliqueReplacement G)).

- **C27 (`LovaszVT.mader_vt_edge_connectivity` — supporting; Paper Claim 14a, Mader 1971):**
  Every finite connected vertex-transitive d-regular simple graph G on V is d-edge-cut-connected (IsKEdgeCutConnected G d).

- **C28 (`LovaszVT.exists_two_edge_disjoint_spanning_trees` — supporting; Paper Claim 14b, Nash-Williams 1961 / Tutte 1961):**
  Every finite nonempty 4-edge-cut-connected simple graph G on V (IsKEdgeCutConnected G 4) admits two spanning subgraphs T₁, T₂ : SimpleGraph V with T₁ ≤ G, T₂ ≤ G, T₁.IsTree, T₂.IsTree, and Disjoint T₁.edgeSet T₂.edgeSet.

- **C29 (`LovaszVT.jaeger_supereulerian_of_two_spanning_trees` — supporting; Paper Claim 14c, Jaeger 1979):**
  For every finite simple graph G on V, if there exist spanning trees T₁, T₂ : SimpleGraph V with T₁ ≤ G, T₂ ≤ G, T₁.IsTree, T₂.IsTree, and Disjoint T₁.edgeSet T₂.edgeSet, then G is supereulerian (IsSupereulerian G).

- **C30 (`LovaszVT.vt_deg_ge_four_cliqueReplacement_hamiltonian` — main; Paper Claim 14d, Theorem 3(3)):**
  For every finite connected vertex-transitive d-regular simple graph G on V with 4 ≤ d, CliqueReplacement G is Hamiltonian (IsHamiltonian (CliqueReplacement G)).

- **C31 (`LovaszVT.cliqueReplacement_aut_equiv` — main; Paper Claim 15a, Theorem 3(3) symmetry, Alspach–Dobson 2015):**
  For every finite simple graph G on V in which every vertex v : V satisfies 3 ≤ G.degree v, there exists a group isomorphism between AutGroup (CliqueReplacement G) and AutGroup G (Nonempty (AutGroup (CliqueReplacement G) ≃* AutGroup G)).

- **C32 (`LovaszVT.cliqueReplacement_isVertexTransitive_iff_isArcTransitive` — main; Paper Claim 15b, Theorem 3(3) symmetry, Alspach–Dobson 2015):**
  For every finite simple graph G on V in which every vertex v : V satisfies 3 ≤ G.degree v, IsVertexTransitive (CliqueReplacement G) holds if and only if IsArcTransitive G holds.

- **C33 (`LovaszVT.b14_bridged_not_hamiltonian` — main; Paper Claim 16, Theorem 3(4)):**
  The graph B14 on Fin 14 satisfies IsKRegular B14 5, Fintype.card B14.Dart = 70, ¬ IsSupereulerian B14, and ¬ IsHamiltonian (CliqueReplacement B14).

- **C34 (`LovaszVT.g17_nonhamiltonian_heals_under_cliqueReplacement` — main; Paper Claim 17, Theorem 3(4), Chvátal 1973):**
  The graph G17 on Fin 17 satisfies IsKRegular G17 4, G17.Connected, ¬ IsHamiltonian G17, circumference G17 = 12, Fintype.card G17.Dart = 68, and IsHamiltonian (CliqueReplacement G17).

- **C35 (`LovaszVT.g26_nontraceable_heals_under_cliqueReplacement` — main; Paper Claim 18, Theorem 3(4), Chvátal 1973):**
  The graph G26 on Fin 26 satisfies IsKRegular G26 5, G26.Connected, ¬ IsTraceable G26, IsSupereulerian G26, Fintype.card G26.Dart = 130, and IsHamiltonian (CliqueReplacement G26).

### 1.4 Prong 2C & Prong 3 — Non-Cayley Obstructions, Generalized Petersen Collision, & `L(Petersen)` (`C36`–`C49`, Paper Claims 19–21)

- **C36 (`LovaszVT.s5_no_regular_subgroup_order_10` — supporting; Paper Claim 19a):**
  No subgroup R of Equiv.Perm (Fin 5) with Nat.card R = 10 acts freely on the 2-element subsets of Fin 5 (that is, ¬ (∀ σ ∈ R, σ ≠ 1 → ∀ s : Finset (Fin 5), s.card = 2 → s.image σ ≠ s)).

- **C37 (`LovaszVT.s5_no_subgroup_order_30` — supporting; Paper Claim 19b):**
  Every subgroup R of Equiv.Perm (Fin 5) satisfies Nat.card R ≠ 30.

- **C38 (`LovaszVT.group336_no_subgroup_order_28_or_84` — supporting; Paper Claim 19c):**
  For every finite group G with Fintype.card G = 336 such that every Sylow 7-subgroup P : Sylow 7 G has normalizer of cardinality Nat.card (Subgroup.normalizer ((P : Subgroup G) : Set G)) = 42, every subgroup R : Subgroup G satisfies Nat.card R ≠ 28 and Nat.card R ≠ 84.

- **C39 (`LovaszVT.coxeter_aut_card_eq_336` — supporting; Paper Claim 19d):**
  The automorphism group of the Coxeter graph has cardinality Nat.card (AutGroup Coxeter) = 336.

- **C40 (`LovaszVT.coxeter_sylow7_normalizer_card_eq_42` — supporting; Paper Claim 19e):**
  Every Sylow 7-subgroup P : Sylow 7 (AutGroup Coxeter) has normalizer of cardinality Nat.card (Subgroup.normalizer ((P : Subgroup (AutGroup Coxeter)) : Set (AutGroup Coxeter))) = 42.

- **C41 (`LovaszVT.sporadics_not_cayley` — main; Paper Claim 19f, Theorem 4(1)):**
  None of Petersen, TriangleTruncation Petersen, Coxeter, or TriangleTruncation Coxeter is a Cayley graph (¬ IsCayleyGraph Petersen ∧ ¬ IsCayleyGraph (TriangleTruncation Petersen) ∧ ¬ IsCayleyGraph Coxeter ∧ ¬ IsCayleyGraph (TriangleTruncation Coxeter)).

- **C42 (`LovaszVT.genPetersen_isCubic` — supporting; Paper Claim 20a):**
  For all natural numbers n, k with 3 ≤ n, 1 ≤ k, and 2 * k < n, the generalized Petersen graph GenPetersen n k on Fin (2 * n) is cubic (IsCubic (GenPetersen n k)).

- **C43 (`LovaszVT.genPetersen_alspach_iso_exists` — main; Paper Claim 20b, Theorem 4(2)):**
  For every natural number m : ℕ, there exists a graph isomorphism between GenPetersen (6 * m + 5) 2 and GenPetersen (6 * m + 5) (3 * m + 2) (Nonempty (GenPetersen (6 * m + 5) 2 ≃g GenPetersen (6 * m + 5) (3 * m + 2))).

- **C44 (`LovaszVT.gp_fgw_alspach_arithmetic_collision` — main; Paper Claim 20c, Theorem 4(2)):**
  For every natural number m : ℕ, letting n := 6 * m + 5, we have n ≠ 10, (2 ^ 2 % n = 1 ∨ 2 ^ 2 % n = n - 1) ↔ m = 0, and ((3 * m + 2) ^ 2 % n = 1 ∨ (3 * m + 2) ^ 2 % n = n - 1) ↔ m = 0.

  *(Paper Theorem 4(2) background note: combining C43 and C44 with the classical external classifications of vertex-transitive generalized Petersen graphs by Frucht–Graver–Watkins 1971 and non-Hamiltonian cubic generalized Petersen graphs by Alspach 1983 identifies GP(5, 2) = Petersen as the unique vertex-transitive member of Alspach's family; those two external classifications are cited as background literature and are not re-proved in Lean.)*

- **C45 (`LovaszVT.linePetersen_isKRegular_four` — supporting; Paper Claim 21a):**
  The graph LinePetersen on Fin 15 is 4-regular (IsKRegular LinePetersen 4).

- **C46 (`LovaszVT.linePetersen_isVertexTransitive` — supporting; Paper Claim 21b):**
  The graph LinePetersen on Fin 15 is vertex-transitive (IsVertexTransitive LinePetersen).

- **C47 (`LovaszVT.linePetersen_connected` — supporting; Paper Claim 21c):**
  The graph LinePetersen on Fin 15 is connected (LinePetersen.Connected).

- **C48 (`LovaszVT.linePetersen_hamilton_connected` — main; Paper Claim 21d, Theorem 4(3)):**
  For every pair of distinct vertices u, v : Fin 15 with u ≠ v, there exists a spanning simple path P : List (Fin 15) in LinePetersen of length 15 with P ≠ [], P.head = u, and P.getLast = v.

- **C49 (`LovaszVT.linePetersen_undirected_hamCycle_card_eq_160` — main; Paper Claim 21e, Theorem 4(3)):**
  There exists a finite set S : Finset (Finset (Sym2 (Fin 15))) of cardinality S.card = 160 such that for every E : Finset (Sym2 (Fin 15)), E ∈ S holds if and only if there exists a simple cycle C : List (Fin 15) in LinePetersen of length 15 with cycleEdgeFinset C = E.

---

## Section 2: Outside-Lean Barrier Claims (`U1`, Paper Claim 22)

- **U1 (Paper Claim 22, Theorem 4(3) Exhaustive `1 ≤ n ≤ 15` Census — `unformalized`; `outside_lean_class: external_compute_scale`):**
  Across all 269 finite vertex-transitive graphs of orders 1 ≤ n ≤ 15 (229 connected, 263 Cayley, 6 non-Cayley, matching OEIS A006799, A006800, and A185959), every connected vertex-transitive graph on 3 ≤ n ≤ 15 vertices other than Petersen (n = 10, 0 Hamiltonian cycles) is Hamiltonian (226 connected Hamiltonian graphs), and among those with valency d ≥ 3 every graph other than Petersen is H*-connected (Hamilton-connected if non-bipartite, Hamilton-laceable if bipartite; d = 2 odd cycles C_n with n ≥ 5, such as C_5, are not Hamilton-connected). Among all 43 connected d ≥ 3 vertex-transitive graphs of order 15, L(Petersen) uniquely attains the global minimum of 160 undirected Hamiltonian cycles (runner-up 325 on a 4-regular circulant; all 36 graphs with d ≥ 6 have at least 115,185 Hamiltonian cycles).
  - **Irreducible barrier (`lean/BARRIERS.md`):** Exhaustive classification of all transitive permutation groups and orbital graphs up to graph isomorphism across orders `1 ≤ n ≤ 15` (`269` non-isomorphic graphs, including `301` transitive groups at `n = 12` and `104` at `n = 15`, OEIS `A002106`) plus `269` independent Held–Karp / meet-in-the-middle cycle-multiplicity dynamic programs (`O(n^2 2^n)` states per graph, reaching `43,589,145,600` Hamiltonian cycles on `K_15` and `287,165,096` on the complement of `L(Petersen)`) far exceed pure-kernel Lean 4 (`allow_native_decide: false`) reduction and memory budgets. In pure-kernel Lean 4, we prove only the individual graph properties of `Petersen` (`C14`–`C20`, `C41`) and `LinePetersen` (`C45`–`C49`: `4`-regular, vertex-transitive, connected, Hamilton-connected, and exact `160` undirected Hamiltonian cycles); global-minimum uniqueness of `LinePetersen` among all `43` connected `d ≥ 3` vertex-transitive graphs of order `15` belongs strictly to this external `U1` census, not to `C49`. The full `269`-graph census remains transparently scoped as a deterministic Python certificate in the companion paper's verification script (`compute.py` / `recompute.py`) and verification archive.
