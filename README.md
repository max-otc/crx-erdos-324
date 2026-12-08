# Erdős Problem #324 from the four-term n-conjecture: Palomar snapshot

This branch is the snapshot submitted to the Palomar registry. The `main` branch holds the full release.

**Result.** `Challenge.lean` states, and `Solution.lean` proves, that the n-conjecture of Browkin and Brzeziński (Math. Comp. 62 (1994)) for four terms, in a weak form with some exponent κ, implies Erdős Problem 324 in its formal-conjectures form (`Erdos324.erdos_324`, commit 599cfdf). Axioms: propext, Classical.choice, Quot.sound.

**Proof.** The witness is f = X^N with 4 | N and N large. Fermat for exponent 4 removes a zero entry; a collision a^N + b^N = c^N + d^N gives a coprime four-term relation without vanishing subsums, and the conjecture bounds it. The argument is that of Cornelissen (C. R. Acad. Sci. Paris 328 (1999), Remarque 10) and Poonen (Acta Arith. 145 (2010)) for x^n + 3y^n, applied to X^N on pairs a < b.

**Build.** Lean v4.37.0-rc1, Mathlib `31ce06ea`: `lake exe cache get && lake build`.

**License.** Apache-2.0 for the whole snapshot (`LICENSE`). Definitions and statements copied from formal-conjectures (Google DeepMind) are under its Apache-2.0 licence, as noted in each file.

Max Guillabert (CRX), 8 December 2026.
