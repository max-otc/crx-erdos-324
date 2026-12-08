module

public import AbcCond

/-!
# Proofs of the theorems of `Challenge.lean`

Each theorem is proved from the development in `AbcCond`; `FourTermEquation.Statement` comes from `Alpoge`, the
released file with the module header.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

open scoped Polynomial

namespace Erdos324

/-- Erdős Problem 324: there is a polynomial $f \in \mathbb{Z}[x]$ such that the sums
$f(a) + f(b)$ with $a < b$ nonnegative integers are pairwise distinct.

The conclusion is formal-conjectures `Erdos324.erdos_324`, verbatim; the hypothesis is
`FourTermEquation.Statement`. -/
theorem erdos_324_of_statement (h : FourTermEquation.Statement) :
    ∃ f : ℤ[X], {(a, b) : ℕ × ℕ | a < b}.InjOn fun (a, b) => f.eval (a : ℤ) + f.eval (b : ℤ) :=
  AbcCond.Erdos324.erdos_324_of_statement h

end Erdos324
