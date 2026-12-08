module

public import Mathlib

/-!
# Erdős Problem 324 from the four-term n-conjecture

Each theorem in this file proves a statement of formal-conjectures
(https://github.com/google-deepmind/formal-conjectures, commit `599cfdf`) from a hypothesis.

The hypothesis is the n-conjecture of Browkin and Brzeziński (Math. Comp. 62 (1994)) for four
terms, in a weak form with some exponent `κ`: there are `κ` and `C` such that for all integers
`x₀ + x₁ + x₂ + x₃ = 0` with `gcd = 1` and no vanishing sum over a nonempty proper set of indices,
every `|xᵢ| ≤ C · rad(|x₀ x₁ x₂ x₃|) ^ κ`. Browkin and Brzeziński conjecture this with `κ = 3 + ε`
for every `ε > 0`, which implies the form here. It is open.

The definitions `ABC.radical` and the formal-conjectures statements are copied verbatim from
formal-conjectures (Apache-2.0), files `FormalConjectures/ErdosProblems/324.lean`, `FormalConjectures/Wikipedia/ABC.lean`, with the same names. The hypothesis is written out in
each theorem.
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
  sorry

end Erdos324
