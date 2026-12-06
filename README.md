# Universal Finite-`n` Circumference Bounds, Exact Cubic Truncation Laws, and Clique-Replacement Healing for Vertex-Transitive Graphs (`LovaszVT`)

Pure-kernel Lean 4 (`v4.35.0`) + Mathlib formalization (`LovaszVT`) with frozen Palomar specification (`Challenge.lean`), solution re-export (`Solution.lean`), Comparator config (`comparator.json`), kernel sanity tests (`LovaszVT/Sanity.lean`), and full axiom verification (`LovaszVT/Verify.lean`).

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Companion paper and verification archive: <https://mathdiscoveries.org/results/lovasz-vt-hamiltonian>

## Coverage Summary

- **Audited paper claims formalized in Lean 4:** **21 of 22** (**49 compared theorems** `C1`–`C49` in `Challenge.lean` / `comparator.json`, **378 verified declarations** in `LovaszVT/Verify.lean`, `129` `LovaszVT/Sanity.lean` checks including `32` non-vacuity witnesses for all `32` binder-bearing theorems and `17` binder-free theorems, covering **13 of 13** general mathematical theorems across Prongs 1, 2A, 2B, and 2C(2)).
- **Outside Lean (`external_compute_scale` irreducible compute barrier):** **1 of 22** (`U1` / Paper Claim 22, exhaustive `1 ≤ n ≤ 15` census of all `269` vertex-transitive graphs), documented in [`BARRIERS.md`](BARRIERS.md).
- **Axioms:** `{propext, Quot.sound, Classical.choice}` only — zero `sorry` outside `Challenge.lean`, zero `admit`, zero `native_decide` (`allow_native_decide: false`), zero custom axioms.

## Context & Prior Work

While Ma and Zhao (`arXiv:2610.02053`, Oct 2026) established an asymptotic linear circumference bound `c(G) ≥ c · n` for sufficiently large connected vertex-transitive graphs, `LovaszVT` proves an explicit, universal, constant-free finite-`n` polynomial law `3 · c(G)^5 ≥ 5 · n^3` and envelope `c(G) ≥ B_new(n)` valid for every `n ≥ 3`, first strictly improving Babai (1979) at `n = 64` (vs. DeVos 2023 at `n = 445`). The classical inputs are proved from first principles over Mathlib `SimpleGraph` in the forms used here: Menger's vertex theorem (1927), Mader's edge-connectivity theorem for vertex-transitive graphs (1971), Jaeger's two-tree theorem (1979), the `3`-connectivity consequence of Watkins (1970) for minimum degree at least `3`, the `k = 2` case of the Nash-Williams–Tutte tree-packing theorem (1961), the `d`-regular clique-replacement case of the Harary–Nash-Williams (1965) / Alspach–Dobson (2015) characterization, the Alspach–Dobson automorphism and vertex-transitivity statements for minimum degree at least `3`, Tutte's (1960) non-Hamiltonicity of the Coxeter graph, and Chvátal's (1973) toughness obstruction as applied to `G17` and `G26`.

## Layout

- `Challenge.lean`: Frozen Mathlib-only definitions (`53` public defs/abbrevs/instances, `52` referenced across the compared specification) and all `49` compared theorem statements (`sorry` bodies only).
- `Solution.lean`: Re-exports `LovaszVT` (`public import LovaszVT`).
- `comparator.json`: Palomar Comparator configuration checking all `49` theorems against `Challenge.lean`.
- `LovaszVT/`: Root importer `LovaszVT.lean`, eight implementation modules (`Defs`, `Basic`, `Menger`, `LongestCycleLaw`, `CubicTruncation`, `CliqueReplacement`, `NonCayleyExtremals`, `Hardening`), `Sanity.lean`, and `Verify.lean` (`13` `.lean` files total including `Challenge.lean` and `Solution.lean`). See [`LovaszVT/README.md`](LovaszVT/README.md) for the module inventory.
- `https://mathdiscoveries.org/results/lovasz-vt-hamiltonian`: Companion paper and canonical `C1`–`C49` + `U1` claim ledger (`21 of 22` paper claims in Lean; `1` outside Lean; see `BARRIERS.md`).
- `BARRIERS.md`: Documentation of the irreducible `U1` (Paper Claim 22) compute barrier.
- `formalization.yaml`: Palomar `v0.4` metadata and claim alignment.

## Prior Work and Antecedents

- **Karl Menger**, *"Zur allgemeinen Kurventheorie"* (`https://doi.org/10.4064/fm-10-1-96-115`) — Classical vertex-transversal theorem (Menger 1927), independently proved from first principles in LovaszVT.Menger (compared theorem menger_vertex_transversal).
- **W. T. Tutte**, *"A non-Hamiltonian graph"* (`https://doi.org/10.4153/CMB-1960-001-3`) — Classical non-Hamiltonicity of the Coxeter graph (Tutte 1960), independently proved in coxeter_and_truncCoxeter_exact.
- **C. St. J. A. Nash-Williams**, *"Edge-disjoint spanning trees of finite graphs"* (`https://doi.org/10.1112/jlms/s1-36.1.445`) — Tree-packing theorem (Nash-Williams 1961), k = 2 case independently proved from first principles in LovaszVT.CliqueReplacement (exists_two_edge_disjoint_spanning_trees).
- **W. T. Tutte**, *"On the problem of decomposing a graph into n connected factors"* (`https://doi.org/10.1112/jlms/s1-36.1.221`) — Independent tree-packing theorem (Tutte 1961), k = 2 case independently proved from first principles in exists_two_edge_disjoint_spanning_trees.
- **Frank Harary and C. St. J. A. Nash-Williams**, *"On Eulerian and Hamiltonian graphs and line graphs"* (`https://doi.org/10.4153/CMB-1965-051-3`) — Dominating-Eulerian characterization of Hamiltonian line graphs (Harary-Nash-Williams 1965), whose clique-replacement equivalence is independently proved in cliqueReplacement_hamiltonian_iff_supereulerian.
- **Mark E. Watkins**, *"Connectivity of transitive graphs"* (`https://doi.org/10.1016/S0021-9800(70)80005-9`) — 3-connectivity of connected vertex-transitive graphs of degree at least 3 (Watkins 1970), independently proved in vt_three_connected.
- **R. Frucht, J. E. Graver, and M. E. Watkins**, *"The groups of the generalized Petersen graphs"* (`https://doi.org/10.1017/S0305004100049811`) — Contextual classification of vertex-transitive generalized Petersen graphs (Frucht-Graver-Watkins 1971) cited for the arithmetic-collision remark (classification not formalized in Lean).
- **W. Mader**, *"Eine Eigenschaft der Atome endlicher Graphen"* (`https://doi.org/10.1007/BF01222585`) — Edge-connectivity equals degree for finite connected vertex-transitive graphs (Mader 1971), independently proved in mader_vt_edge_connectivity.
- **Vasek Chvatal**, *"Tough graphs and Hamiltonian circuits"* (`https://doi.org/10.1016/0012-365X(73)90138-6`) — Contextual toughness obstructions and contrast witnesses G17 and G26 for Hamiltonicity and traceability (Chvatal 1973; general toughness theory not formalized in Lean).
- **Laszlo Babai**, *"Long cycles in vertex-transitive graphs"* (`https://doi.org/10.1002/jgt.3190030314`) — Contextual universal circumference benchmark ceil(sqrt(3n)) compared against B_new(n) (Babai 1979; Babai's theorem is not formalized here).
- **Francois Jaeger**, *"A note on subeulerian graphs"* (`https://doi.org/10.1002/jgt.3190030110`) — 4-edge-connected graphs are supereulerian via parity forests (Jaeger 1979), independently proved in jaeger_supereulerian_of_two_spanning_trees.
- **Brian Alspach**, *"The classification of Hamiltonian generalized Petersen graphs"* (`https://doi.org/10.1016/0095-8956(83)90042-4`) — Contextual classification of the non-Hamiltonian generalized Petersen family GP(6m+5, 2) (Alspach 1983) cited for the arithmetic-collision remark (classification not formalized in Lean).
- **Brian Alspach and Edward Dobson**, *"On automorphism groups of graph truncations"* (`https://doi.org/10.26493/1855-3974.665.4b6`) — Automorphism group, vertex-transitivity, and supereulerian properties of graph truncations and clique replacements (Alspach-Dobson 2015), independently proved in cliqueReplacement_hamiltonian_iff_supereulerian, cliqueReplacement_aut_equiv, and...
- **Matt DeVos**, *"Longer cycles in vertex transitive graphs"* (`https://arxiv.org/abs/2302.04255`) — Open-access arXiv:2302.04255v1 read in full. Lemma 1.3 (two_longest_cycles_inter_ge_three) is formalized and its elementary n^(3/5) two-cycle intersection framework is adapted and sharpened into B_new(n) (DeVos 2023).
- **Jie Ma and Ziyuan Zhao**, *"Linear circumference in vertex-transitive graphs"* (`https://arxiv.org/abs/2610.02053`) — Contextual asymptotic linear circumference bound for sufficiently large vertex-transitive graphs (Ma-Zhao 2026; not formalized here).

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
