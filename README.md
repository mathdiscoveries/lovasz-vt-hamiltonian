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

- `Challenge.lean`: Frozen Mathlib-only definitions (`53` public defs/abbrevs/instances, `52` referenced in `fidelity-packet.json`) and all `49` compared theorem statements (`sorry` bodies only).
- `Solution.lean`: Re-exports `LovaszVT` (`public import LovaszVT`).
- `comparator.json`: Palomar Comparator configuration checking all `49` theorems against `Challenge.lean`.
- `LovaszVT/`: Root importer `LovaszVT.lean`, eight implementation modules (`Defs`, `Basic`, `Menger`, `LongestCycleLaw`, `CubicTruncation`, `CliqueReplacement`, `NonCayleyExtremals`, `Hardening`), `Sanity.lean`, and `Verify.lean` (`13` `.lean` files total including `Challenge.lean` and `Solution.lean`). See [`LovaszVT/README.md`](LovaszVT/README.md) for the module inventory.
- `sources/claims.md`: Complete `C1`–`C49` + `U1` canonical claim ledger (`21 of 22` paper claims in Lean; `1` outside Lean).
- `BARRIERS.md`: Documentation of the irreducible `U1` (Paper Claim 22) compute barrier.
- `formalization.yaml`: Palomar `v0.4` metadata and claim alignment.

Note: Checksums printed in the paper or companion dossier identify the audited source files; `READER_CHECKSUMS.json` maps each modified file to the reader copy supplied here.
