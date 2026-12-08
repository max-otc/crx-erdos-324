# Erdős Problem #324, conditional on L. Alpöge's four-term equation statement

**Credit.** D. Adkins proved in Lean that Alpöge's `FourTermEquation.Statement` implies Erdős Problem #324, with the witness (MX + 1)^7, and that (X + 1)^k works for k ≥ 7, k ≠ 8, k log 2 > ack(13, 30) (`github.com/dannyadkins/vibemath`, `notes/erdos-324`, commit `42b441a0e5`, 8 December 2026, 01:30 ET). A route through a weak form of Bombieri–Lang to (pX + 1)^e, p large, is in `1337isnot1337/solved-conjectures` (branch `research`, `erdos-324-polynomial-sidon`, 1–2 December 2026). The method is that of Cornelissen (1999, Remarque 10) and Poonen (2010): the four-term n-conjecture makes x^n + 3y^n injective. T. Tao described a Bombieri–Lang route on the erdosproblems forum (6 September 2025), citing Bresciani (2025). The problem page notes that the Lander–Parkin–Selfridge conjecture gives the answer. This repository gives an independent Lean proof of the implication from `FourTermEquation`, with the witness f = X^N, and a Lean proof of the implication from the four-term n-conjecture.

**Statement.** Erdős Problem #324 (a polynomial f ∈ ℤ[X] with all f(a) + f(b), 0 ≤ a < b, distinct), copied verbatim from formal-conjectures (`ErdosProblems/324.lean`) as `FCStatement`.

**Theorems** (`AbcCond/Erdos324.lean`, namespace `AbcCond.Erdos324`):

| Theorem | Statement | Axioms |
|---|---|---|
| `erdos_324_of_statement` | `FourTermEquation.Statement → FCStatement`; witness f = X^N for every N ≥ 9 with N log 2 > ack(13, 30) | propext, Classical.choice, Quot.sound |
| `erdos_324_of_nConjecture4` | `NConjecture4 → FCStatement` (four-term n-conjecture) | propext, Classical.choice, Quot.sound |
| `erdos_324` | the same from Alpöge's statement | also `sorryAx` until his proof is released |

`FourTermEquation.Statement` is the statement released by L. Alpöge on 7 December 2026 (`Alpoge/`, fetched by `fetch-alpoge.sh` and checked by SHA-256; its proof is not yet released). A short paper follows in this repository.

**Build.** Lean v4.37.0-rc1, Mathlib `31ce06ea`: `./fetch-alpoge.sh && lake exe cache get && lake build`.

**License.** Apache-2.0 for `AbcCond/`. The files in `Alpoge/` belong to their author (`Alpoge/SOURCE.md`).

Max Guillabert (CRX), 8 December 2026.
