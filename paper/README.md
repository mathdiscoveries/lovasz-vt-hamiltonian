# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Self-contained hermetic verification script for lovasz-vt-hamiltonian. | Sections 1, 3, 5, 7 | 16 s |
| `paper/figures/make_figures.py` | Generate the four print-ready (300 DPI) figures for lovasz-vt-hamiltonian. | not named in the text | 29 s |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| Proposition 35: Exhaustive 1 <= n <= 15 vertex-transitive census (269 graphs) and n = 15 cycle minimum | by the program, not in Lean | `paper/compute.py` |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

Left out, because the drawing script runs but does not write it the same again: `figures/figures.out`. No statement of the paper rests on it.

These files belong to the edition 2026-12-14-v6 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `dd427b26e244e2046a084e375b56410cfd55064fe1c6a89db00eb66fd6fbf7c1`; of this copy: `5a349b8905f448ff2c34b6e9186d0a15e3f835c7b13cbe00c764b81b939712cc`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `bae2c341393768b59474de8e32ac127921b3a5d4421754eb60f7bbde0d880354`; of this copy: `8875621f1dd87a701af23dd56aaf122a2966a10b0d1c9255a41d8c6b1ee31d0f`.
