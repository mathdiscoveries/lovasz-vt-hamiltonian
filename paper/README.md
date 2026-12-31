# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Self-contained hermetic verification script for lovasz-vt-hamiltonian. | Sections 1, 3, 5, 7 | 2 s |
| `paper/figures/make_figures.py` | Generate the four print-ready (300 DPI) figures for lovasz-vt-hamiltonian. | not named in the text | 3 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Proposition 35: Exhaustive 1 <= n <= 15 vertex-transitive census (269 graphs) and n = 15 cycle minimum | The full claim relies on a certificate. Standalone deterministic Python census using complete-graph formulas and Held-Karp in compute.py enumerating all 269 VT graphs across 1 <= n <= 15 (matching OEIS A006799, A006800, and A185959), cycle and path counts for connected d >= 3 VT graphs including all 43 such graphs at n = 15, and all 6 non-Cayley VT profiles (external_compute_scale barrier). | `paper/compute.py` (Standalone self-contained deterministic Python verifier discharging Proposition 35 (complete 1 <= n <= 15 census of 269 VT graphs, n = 15 global minimum, H\*-connectedness, and GP census).) |

The paper lists these external checks.

- `paper/compute.py` checks the hypothesis Complete standalone deterministic census of all 269 finite vertex-transitive graphs across 1 <= n <= 15 (all 28 finite groups of order <= 15 plus the 6 non-Cayley VT graphs, verified per order against OEIS A006799, A006800, and A185959), exact cycle and (0 -> u) path counts by complete-graph formulas (12 graphs) and Held-Karp (202 graphs) across all 214 connected d >= 3 VT graphs for 4 <= n <= 15 (including all 43 connected d >= 3 VT graphs at n = 15: 7 of degree 4, 12 of degree 6, and 24 of degree >= 8, confirming L(P_10) uniquely attains the global minimum 160 cycles versus runner-up Ci_15(1,2) at 325 and all 22 d >= 8 Cayley graphs at >= 9,318,240), H\*-connectedness across 4 <= n <= 15 (d >= 3) with P_10 as sole exception, small-order extremizers (M_8=5, GP(5,1)=5 vs M_10=8, GP(7,1)=7 vs M_14=10), exact Coxeter 84 spanning 2-factors of type (14,14), and all 49 cubic GP(n,k) pairs for 3 <= n <= 15.

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib, numpy.

Left out, because the drawing script runs but does not write it the same again: `figures/figures.out`. No statement of the paper rests on it.

These files belong to the edition 2026-12-31-v10 of the paper.
<!-- edition folder 2026-12-31-v11 -->

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `dd427b26e244e2046a084e375b56410cfd55064fe1c6a89db00eb66fd6fbf7c1`; of this copy: `5a349b8905f448ff2c34b6e9186d0a15e3f835c7b13cbe00c764b81b939712cc`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `bae2c341393768b59474de8e32ac127921b3a5d4421754eb60f7bbde0d880354`; of this copy: `8875621f1dd87a701af23dd56aaf122a2966a10b0d1c9255a41d8c6b1ee31d0f`.
