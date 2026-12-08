module

public import AbcCond

/-!
# Proofs of the theorems of `Challenge.lean`

Each theorem is proved from the development in `AbcCond`.
-/

@[expose] public section

namespace ABC

/--
The radical of `n` denoted is the product of the distinct prime factors of `n`.
-/
def radical (n : ℕ) : ℕ := n.primeFactors.prod id

end ABC

open scoped Polynomial

namespace Erdos324

open ABC in
/-- Erdős Problem 324: there is a polynomial $f \in \mathbb{Z}[x]$ such that the sums
$f(a) + f(b)$ with $a < b$ nonnegative integers are pairwise distinct.

The conclusion is formal-conjectures `Erdos324.erdos_324`, verbatim; the hypothesis is described in the module documentation. -/
theorem erdos_324_of_nConjecture4
    (hn : ∃ κ C : ℝ, ∀ x : Fin 4 → ℤ, ∑ i, x i = 0 →
      (∀ s : Finset (Fin 4), s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, x i ≠ 0) →
      Finset.univ.gcd x = 1 → (∀ i, x i ≠ 0) →
      ∀ i, |(x i : ℝ)| ≤ C * (radical (∏ i, x i).natAbs : ℝ) ^ κ) :
    ∃ f : ℤ[X], {(a, b) : ℕ × ℕ | a < b}.InjOn fun (a, b) => f.eval (a : ℤ) + f.eval (b : ℤ) :=
  AbcCond.Erdos324.erdos_324_of_nConjecture4 hn

end Erdos324
