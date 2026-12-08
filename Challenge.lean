module

public import Mathlib

/-!
# Erdős Problem 324 from L. Alpöge's four-term equation statement

L. Alpöge released Lean statements of results he announced, without their proofs, on 7 December 2026
(https://alpo.ge/statements_only.tar.gz). Each theorem in this file proves an implication from one of
those statements, `FourTermEquation.Statement`, to statements of formal-conjectures
(https://github.com/google-deepmind/formal-conjectures, commit `599cfdf`). No theorem proves
`FourTermEquation.Statement`: it is a hypothesis of each theorem.

`FourTermEquation.Statement` is a height bound for the equation
`c₀ x₀ ^ N + c₁ x₁ ^ N + c₂ x₂ ^ N + c₃ x₃ ^ N = 0` over a number field `F`, for `N ≥ 7`, `N ≠ 8`,
nonzero coefficients `c`, and solutions `x` off the lines (no two terms sum to zero):
`N · h(x) ≤ h(c⁻¹) + ack(13, 28) · s(c) + ack(13, [F : ℚ] + 29) · (1 + log |disc F|)`, where `h` is
the logarithmic height, `s(c)` is the sum of `log N(v)` over the finite places `v` at which some `cᵢ`
is not a unit, and `ack` is the Ackermann function.

The text from the first `set_option` to `end FourTermEquation` is copied byte for byte from his file
`FourTermEquation.lean`
(SHA-256 `d3f2dd28ba65e089b505f5f7b7d706464e4b41dcfa8828cb2b170cd33820ca2e`), with two changes: this module header replaces `import Mathlib`, and his closing
declaration `theorem statement : Statement := sorry` is omitted. The definitions and statements copied
from formal-conjectures (`FormalConjectures/ErdosProblems/324.lean`) are verbatim; each theorem is named after its formal-conjectures
statement, with the suffix `_of_statement`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace FourTermEquation

namespace Arithmetic.LevelSeven.NumberFieldForm
open NumberField Height Module
open IsDedekindDomain

def count {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F) → Prop) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : P v), Real.log (Ideal.absNorm v.asIdeal)

end Arithmetic.LevelSeven.NumberFieldForm

namespace Arithmetic.PlaneOctic
open NumberField IsDedekindDomain Height Module Arithmetic.LevelSeven.NumberFieldForm

def HeightLe {F : Type} [Field F] [NumberField F] (n N : ℕ) (c x : Fin 4 → F) : Prop :=
  N * logHeight x ≤ logHeight c⁻¹ + (ack 13 28 * (count fun v : HeightOneSpectrum (𝓞 F) =>
    ∃ i, v.valuation F (c i) ≠ 1) + ack 13 (finrank ℚ F + n) * (1 + Real.log |(discr F : ℝ)|))

def OffLines : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 → ∀ c x : Fin 4 → F,
  (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 → (∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) → HeightLe 29 N c x

end Arithmetic.PlaneOctic

def Bound : Prop :=
  Arithmetic.PlaneOctic.OffLines

def Statement : Prop :=
  Bound

end FourTermEquation

open scoped Polynomial

namespace Erdos324

/-- Erdős Problem 324: there is a polynomial $f \in \mathbb{Z}[x]$ such that the sums
$f(a) + f(b)$ with $a < b$ nonnegative integers are pairwise distinct.

The conclusion is formal-conjectures `Erdos324.erdos_324`, verbatim; the hypothesis is
`FourTermEquation.Statement`. -/
theorem erdos_324_of_statement (h : FourTermEquation.Statement) :
    ∃ f : ℤ[X], {(a, b) : ℕ × ℕ | a < b}.InjOn fun (a, b) => f.eval (a : ℤ) + f.eval (b : ℤ) :=
  sorry

end Erdos324
