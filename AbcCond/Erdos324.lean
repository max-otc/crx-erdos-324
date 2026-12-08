module

public import Mathlib
public import Alpoge.FourTermEquation
public import AbcCond.Conjectures

@[expose] public section

/-!
# Erdős Problem 324 from the released four-term equation statement

`erdos_324_of_statement` derives the formal-conjectures statement of Erdős Problem 324
(formal-conjectures 599cfdf, `Erdos324.erdos_324`) from `FourTermEquation.Statement`
(statements_only release, 7 Dec 2026, SHA-256 d3f2dd28…).

The witness is `f = X ^ N` for one `N ≥ 9` with `N * log 2 > ack 13 30`.
A collision `a ^ N + b ^ N = c ^ N + d ^ N` with `a < b`, `c < d`, `(a, b) ≠ (c, d)` gives a
point `x = (a, b, c, d)` of `x₀ ^ N + x₁ ^ N - x₂ ^ N - x₃ ^ N = 0` over `ℚ` off the lines.
The coefficients `(1, 1, -1, -1)` are units, so `HeightLe 29 N` reads
`N * logHeight x ≤ ack 13 30`. The entries of `x` are distinct, so `logHeight x ≥ log 2`.

`erdos_324_of_nConjecture4` derives the same statement from `NConjecture4`, the
Browkin–Brzeziński n-conjecture for four terms with some exponent `κ`. The witness is `X ^ N`
with `4 ∣ N`: Fermat for exponent 4 removes a zero entry, and the coprime collision
`(y₀ ^ N, y₁ ^ N, -y₂ ^ N, -y₃ ^ N)` gives `M ^ N ≤ C * M ^ (4 * ⌈κ⌉)` with `M ≥ 2`.
-/

open scoped Polynomial

namespace AbcCond.Erdos324

open NumberField Height IsDedekindDomain
open FourTermEquation.Arithmetic.LevelSeven.NumberFieldForm
open FourTermEquation.Arithmetic.PlaneOctic

/-- The formal-conjectures statement `Erdos324.erdos_324`, copied verbatim. -/
def FCStatement : Prop :=
  ∃ f : ℤ[X], {(a, b) : ℕ × ℕ | a < b}.InjOn fun (a, b) => f.eval (a : ℤ) + f.eval (b : ℤ)

/-- Units have valuation `1` at every finite place, so the bad-place term vanishes. -/
lemma count_signs :
    count (fun v : HeightOneSpectrum (𝓞 ℚ) =>
      ∃ i, v.valuation ℚ ((![1, 1, -1, -1] : Fin 4 → ℚ) i) ≠ 1) = 0 := by
  have h : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      ¬ ∃ i, v.valuation ℚ ((![1, 1, -1, -1] : Fin 4 → ℚ) i) ≠ 1 := by
    rintro v ⟨i, hi⟩
    fin_cases i <;> simp at hi
  simp [count, h]

/-- The coefficient vector `(1, 1, -1, -1)⁻¹` has logarithmic height `0`. -/
lemma logHeight_signs_inv : logHeight ((![1, 1, -1, -1] : Fin 4 → ℚ)⁻¹) = 0 := by
  have hc : (![1, 1, -1, -1] : Fin 4 → ℚ)⁻¹ = ((↑) : ℤ → ℚ) ∘ ![1, 1, -1, -1] := by
    funext i
    fin_cases i <;> simp
  have hg : Finset.univ.gcd (![1, 1, -1, -1] : Fin 4 → ℤ) = 1 := by
    have h1 : Finset.univ.gcd (![1, 1, -1, -1] : Fin 4 → ℤ) ∣ 1 :=
      Finset.gcd_dvd (f := (![1, 1, -1, -1] : Fin 4 → ℤ)) (Finset.mem_univ 0)
    rw [← Finset.normalize_gcd, normalize_eq_one]
    exact isUnit_of_dvd_one h1
  have hs : (⨆ i, |(![1, 1, -1, -1] : Fin 4 → ℤ) i|) = 1 := by
    have : (fun i => |(![1, 1, -1, -1] : Fin 4 → ℤ) i|) = fun _ => 1 := by
      funext i
      fin_cases i <;> simp
    rw [this, ciSup_const]
  rw [hc, Rat.logHeight_eq_max_abs_of_gcd_eq_one hg, hs]
  simp

/-- An integer point with pairwise distinct entries has logarithmic height at least `log 2`. -/
lemma log_two_le_logHeight (y : Fin 4 → ℤ) (hy : Function.Injective y) :
    Real.log 2 ≤ logHeight (((↑) : ℤ → ℚ) ∘ y) := by
  obtain ⟨y', hy', hg'⟩ := Finset.extract_gcd y Finset.univ_nonempty
  have hy'' : ∀ i, y i = Finset.univ.gcd y * y' i := fun i => hy' i (Finset.mem_univ i)
  have hg0 : Finset.univ.gcd y ≠ 0 := by
    intro h
    have h01 : y 0 = y 1 := by rw [hy'' 0, hy'' 1, h, zero_mul, zero_mul]
    exact absurd (hy h01) (by decide)
  have hsmul : ((↑) : ℤ → ℚ) ∘ y = ((Finset.univ.gcd y : ℤ) : ℚ) • (((↑) : ℤ → ℚ) ∘ y') := by
    funext i
    simp [hy'' i]
  have hinj : Function.Injective y' := by
    intro i j hij
    apply hy
    rw [hy'' i, hy'' j, hij]
  rw [hsmul, logHeight_eq_log_mulHeight, mulHeight_smul_eq_mulHeight _ (by exact_mod_cast hg0),
    Rat.mulHeight_eq_max_abs_of_gcd_eq_one hg']
  have h2 : (2 : ℤ) ≤ ⨆ i, |y' i| := by
    by_contra hlt
    push Not at hlt
    have hb : ∀ i, |y' i| ≤ 1 := fun i =>
      Int.lt_add_one_iff.mp (lt_of_le_of_lt (le_ciSup (f := fun i => |y' i|) (Set.finite_range _).bddAbove i) hlt)
    have n01 : y' 0 ≠ y' 1 := fun h => absurd (hinj h) (by decide)
    have n02 : y' 0 ≠ y' 2 := fun h => absurd (hinj h) (by decide)
    have n03 : y' 0 ≠ y' 3 := fun h => absurd (hinj h) (by decide)
    have n12 : y' 1 ≠ y' 2 := fun h => absurd (hinj h) (by decide)
    have n13 : y' 1 ≠ y' 3 := fun h => absurd (hinj h) (by decide)
    have n23 : y' 2 ≠ y' 3 := fun h => absurd (hinj h) (by decide)
    have b0 := abs_le.mp (hb 0)
    have b1 := abs_le.mp (hb 1)
    have b2 := abs_le.mp (hb 2)
    have b3 := abs_le.mp (hb 3)
    omega
  exact Real.log_le_log (by norm_num) (by exact_mod_cast h2)

/-- The released four-term equation statement implies Erdős Problem 324. -/
theorem erdos_324_of_statement (h : FourTermEquation.Statement) : FCStatement := by
  classical
  -- `N` with `ack 13 (finrank ℚ ℚ + 29) < N * log 2`; the Ackermann value stays abstract.
  obtain ⟨N, hN7, hN8, hNA⟩ : ∃ N : ℕ, 7 ≤ N ∧ N ≠ 8 ∧
      ((ack 13 (Module.finrank ℚ ℚ + 29) : ℕ) : ℝ) < N * Real.log 2 := by
    generalize ((ack 13 (Module.finrank ℚ ℚ + 29) : ℕ) : ℝ) = A
    refine ⟨⌈A / Real.log 2⌉₊ + 9, by omega, by omega, ?_⟩
    have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : A / Real.log 2 ≤ ⌈A / Real.log 2⌉₊ := Nat.le_ceil _
    rw [div_le_iff₀ hl] at h1
    push_cast
    nlinarith
  refine ⟨Polynomial.X ^ N, ?_⟩
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
  simp only [Set.mem_ofPred_eq] at hab hcd
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at heq
  by_contra hne
  have hN0 : N ≠ 0 := by omega
  have hnat : a ^ N + b ^ N = c ^ N + d ^ N := by exact_mod_cast heq
  have hpow : Function.Injective (fun n : ℕ => n ^ N) := Nat.pow_left_injective hN0
  -- the four entries are pairwise distinct
  have hac : a ≠ c := by
    rintro rfl
    have hbd : b ^ N = d ^ N := by omega
    exact hne (by rw [hpow hbd])
  have hbd : b ≠ d := by
    rintro rfl
    have had : a ^ N = c ^ N := by omega
    exact hne (by rw [hpow had])
  have had : a ≠ d := by
    rintro rfl
    have hbc : b ^ N = c ^ N := by omega
    have := hpow hbc
    omega
  have hbc : b ≠ c := by
    rintro rfl
    have had' : a ^ N = d ^ N := by omega
    have := hpow had'
    omega
  -- the point `x` and the coefficients `c`
  have hx : (![(a : ℚ), b, c, d] : Fin 4 → ℚ) = ((↑) : ℤ → ℚ) ∘ ![(a : ℤ), b, c, d] := by
    funext i
    fin_cases i <;> simp
  have hQ : (a : ℚ) ^ N + (b : ℚ) ^ N = (c : ℚ) ^ N + (d : ℚ) ^ N := by exact_mod_cast hnat
  have qac : (a : ℚ) ^ N ≠ (c : ℚ) ^ N := by exact_mod_cast hpow.ne hac
  have qad : (a : ℚ) ^ N ≠ (d : ℚ) ^ N := by exact_mod_cast hpow.ne had
  have pa : (0 : ℚ) ≤ (a : ℚ) ^ N := by positivity
  have pc : (0 : ℚ) ≤ (c : ℚ) ^ N := by positivity
  have pb : (0 : ℚ) < (b : ℚ) ^ N := by
    have : (0 : ℚ) < b := by exact_mod_cast (show 0 < b by omega)
    positivity
  have pd : (0 : ℚ) < (d : ℚ) ^ N := by
    have : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
    positivity
  have hcoef : ∀ i, (![1, 1, -1, -1] : Fin 4 → ℚ) i ≠ 0 := by
    intro i
    fin_cases i <;> simp
  have hsum : ∑ i, (![1, 1, -1, -1] : Fin 4 → ℚ) i * (![(a : ℚ), b, c, d] : Fin 4 → ℚ) i ^ N
      = 0 := by
    rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val, one_mul, neg_one_mul]
    linarith
  have hoff : ∀ i j, i ≠ j →
      (![1, 1, -1, -1] : Fin 4 → ℚ) i * (![(a : ℚ), b, c, d] : Fin 4 → ℚ) i ^ N +
        (![1, 1, -1, -1] : Fin 4 → ℚ) j * (![(a : ℚ), b, c, d] : Fin 4 → ℚ) j ^ N ≠ 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, one_mul, neg_one_mul] <;>
      first
        | exact absurd rfl hij
        | (intro h0
           first
             | linarith
             | exact qac (by linarith)
             | exact qad (by linarith))
  have key := h ℚ N hN7 hN8 ![1, 1, -1, -1] ![(a : ℚ), b, c, d] hcoef hsum hoff
  unfold HeightLe at key
  rw [logHeight_signs_inv, count_signs, Rat.numberField_discr] at key
  generalize ((ack 13 (Module.finrank ℚ ℚ + 29) : ℕ) : ℝ) = A at key hNA
  generalize ((ack 13 28 : ℕ) : ℝ) = B at key
  simp only [Int.cast_one, abs_one, Real.log_one, add_zero, mul_one, mul_zero, zero_add] at key
  -- lower bound `log 2 ≤ logHeight x`
  have hyinj : Function.Injective (![(a : ℤ), b, c, d] : Fin 4 → ℤ) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> omega
  have hlow := log_two_le_logHeight _ hyinj
  rw [← hx] at hlow
  have hNpos : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith [mul_le_mul_of_nonneg_left hlow hNpos]

/-- Unconditional form. It carries `sorryAx` until the proof of `FourTermEquation.statement`
is released; it then needs no change. -/
theorem erdos_324 : FCStatement := erdos_324_of_statement FourTermEquation.statement

/-! ### Erdős 324 from the four-term n-conjecture -/

/-- The Browkin–Brzeziński n-conjecture for four terms (Math. Comp. 62 (1994)), in the weak
form with some exponent `κ`: for integers `x₀ + x₁ + x₂ + x₃ = 0` with `gcd = 1` and no
vanishing subsum over a nonempty proper index set, every `|xᵢ|` is at most
`C * rad(|x₀ x₁ x₂ x₃|) ^ κ`. Browkin–Brzeziński conjecture this with `κ = 3 + ε` for each
`ε > 0`, which implies the form here. The condition `∀ i, x i ≠ 0` repeats the singleton
case of the subsum condition. -/
def NConjecture4 : Prop :=
  ∃ κ C : ℝ, ∀ x : Fin 4 → ℤ, ∑ i, x i = 0 →
    (∀ s : Finset (Fin 4), s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, x i ≠ 0) →
    Finset.univ.gcd x = 1 → (∀ i, x i ≠ 0) →
    ∀ i, |(x i : ℝ)| ≤ C * (radical (∏ i, x i).natAbs : ℝ) ^ κ

/-- If the total sum vanishes, no single entry vanishes and no pair sum vanishes, then no sum
over a nonempty proper index set vanishes. -/
lemma no_vanishing_subsum (x : Fin 4 → ℤ) (hsum : ∑ i, x i = 0) (h1 : ∀ i, x i ≠ 0)
    (h2 : ∀ i j, i ≠ j → x i + x j ≠ 0) :
    ∀ s : Finset (Fin 4), s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, x i ≠ 0 := by
  intro s hne hu
  have hlo : 1 ≤ s.card := Finset.card_pos.mpr hne
  have hhi : s.card < 4 := by
    have := (Finset.card_lt_iff_ne_univ s).mpr hu
    simpa using this
  interval_cases hs : s.card
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
    simpa using h1 i
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hs
    rw [Finset.sum_pair hij]
    exact h2 i j hij
  · have hc : sᶜ.card = 1 := by
      rw [Finset.card_compl, hs]
      rfl
    obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hc
    have htot := Finset.sum_add_sum_compl s x
    rw [hl, Finset.sum_singleton, hsum] at htot
    intro h0
    rw [h0, zero_add] at htot
    exact h1 l htot

/-- Signed `N`-th powers of a coprime integer vector are coprime. -/
lemma gcd_pow_eq_one (N : ℕ) (y x : Fin 4 → ℤ) (hy : Finset.univ.gcd y = 1)
    (hx : ∀ i, x i = y i ^ N ∨ x i = -(y i ^ N)) (hx0 : ∀ i, x i ≠ 0) :
    Finset.univ.gcd x = 1 := by
  rw [← Finset.normalize_gcd, normalize_eq_one]
  by_contra hu
  have hg0 : Finset.univ.gcd x ≠ 0 := by
    intro h0
    exact hx0 0 (Finset.gcd_eq_zero_iff.mp h0 0 (Finset.mem_univ 0))
  obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hu hg0
  have hpp : Prime p := hp.prime
  have hdy : p ∣ Finset.univ.gcd y := by
    refine Finset.dvd_gcd fun i _ => ?_
    have hxi : p ∣ x i := hpd.trans (Finset.gcd_dvd (Finset.mem_univ i))
    have hyi : p ∣ y i ^ N := by
      rcases hx i with h | h
      · rwa [h] at hxi
      · rwa [h, dvd_neg] at hxi
    exact hpp.dvd_of_dvd_pow hyi
  rw [hy] at hdy
  exact hp.not_isUnit (isUnit_of_dvd_one hdy)

/-- The radical of an `N`-th power is at most the base. -/
lemma radical_pow_le (m N : ℕ) (hm : m ≠ 0) (hN : N ≠ 0) : radical (m ^ N) ≤ m := by
  unfold radical
  rw [Nat.primeFactors_pow m hN]
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

/-- The numerical contradiction: `M ^ (4k + j) ≤ C * R ^ κ` fails when `κ ≤ k`, `C < 2 ^ j`,
`2 ≤ M` and `1 ≤ R ≤ M ^ 4`. -/
lemma pow_le_rpow_false (κ C M R : ℝ) (k j : ℕ) (hk : κ ≤ k) (hj : C < 2 ^ j) (hM : 2 ≤ M)
    (hR1 : 1 ≤ R) (hRM : R ≤ M ^ 4) (h : M ^ (4 * k + j) ≤ C * R ^ κ) : False := by
  have h1 : R ^ κ ≤ R ^ k := by
    have := Real.rpow_le_rpow_of_exponent_le hR1 hk
    rwa [Real.rpow_natCast] at this
  have h2 : R ^ k ≤ M ^ (4 * k) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by linarith) hRM k
  have hRpos : 0 < R ^ κ := Real.rpow_pos_of_pos (by linarith) κ
  have hMpos : 0 < M ^ (4 * k) := by positivity
  have hMNpos : 0 < M ^ (4 * k + j) := by positivity
  have hC : 0 < C := by
    by_contra hC
    push Not at hC
    nlinarith
  have h3 : M ^ (4 * k) * M ^ j ≤ M ^ (4 * k) * C := by
    rw [← pow_add]
    calc M ^ (4 * k + j) ≤ C * R ^ κ := h
      _ ≤ C * R ^ k := by gcongr
      _ ≤ C * M ^ (4 * k) := by gcongr
      _ = M ^ (4 * k) * C := mul_comm _ _
  have h4 : M ^ j ≤ C := le_of_mul_le_mul_left h3 hMpos
  have h5 : (2 : ℝ) ^ j ≤ M ^ j := pow_le_pow_left₀ (by norm_num) hM j
  linarith

/-- The four-term n-conjecture implies Erdős Problem 324. The witness is `X ^ N` with
`4 ∣ N`; the case of a zero entry is Fermat's equation of exponent `N`, excluded by
`fermatLastTheoremFour`. -/
theorem erdos_324_of_nConjecture4 (h : NConjecture4) : FCStatement := by
  classical
  obtain ⟨κ, C, hn⟩ := h
  obtain ⟨k, j, hk, hj, hj4, hj1⟩ : ∃ k j : ℕ, κ ≤ k ∧ C < 2 ^ j ∧ 4 ∣ j ∧ 1 ≤ j := by
    refine ⟨⌈κ⌉₊, 4 * (⌈C⌉₊ + 1), Nat.le_ceil κ, ?_, dvd_mul_right 4 _, by omega⟩
    have h1 : C ≤ ⌈C⌉₊ := Nat.le_ceil C
    have h2 : (⌈C⌉₊ : ℝ) + 1 < 2 ^ (⌈C⌉₊ + 1) := by
      exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ (⌈C⌉₊ + 1) ≤ 2 ^ (4 * (⌈C⌉₊ + 1)) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  refine ⟨Polynomial.X ^ (4 * k + j), ?_⟩
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd heq
  simp only [Set.mem_ofPred_eq] at hab hcd
  simp only [Polynomial.eval_pow, Polynomial.eval_X] at heq
  by_contra hne
  set N := 4 * k + j with hNdef
  have hN0 : N ≠ 0 := by omega
  have h4N : 4 ∣ N := dvd_add (dvd_mul_right 4 k) hj4
  have hnat : a ^ N + b ^ N = c ^ N + d ^ N := by exact_mod_cast heq
  have hpow : Function.Injective (fun n : ℕ => n ^ N) := Nat.pow_left_injective hN0
  have hac : a ≠ c := by
    rintro rfl
    have hbd : b ^ N = d ^ N := by omega
    exact hne (by rw [hpow hbd])
  have hbd : b ≠ d := by
    rintro rfl
    have had : a ^ N = c ^ N := by omega
    exact hne (by rw [hpow had])
  have had : a ≠ d := by
    rintro rfl
    have hbc : b ^ N = c ^ N := by omega
    have := hpow hbc
    omega
  have hbc : b ≠ c := by
    rintro rfl
    have had' : a ^ N = d ^ N := by omega
    have := hpow had'
    omega
  -- a zero entry gives Fermat's equation of exponent `N`, excluded since `4 ∣ N`
  have hFLT : FermatLastTheoremFor N := fermatLastTheoremFour.mono h4N
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_pow hN0, zero_add] at hnat
    exact hFLT c d b (by omega) (by omega) (by omega) hnat.symm
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow hN0, zero_add] at hnat
    exact hFLT a b d ha0 (by omega) (by omega) hnat
  -- divide by `g = gcd (a, b, c, d)`
  obtain ⟨y', hy', hg'⟩ := Finset.extract_gcd (![(a : ℤ), b, c, d] : Fin 4 → ℤ)
    Finset.univ_nonempty
  set g := Finset.univ.gcd (![(a : ℤ), b, c, d] : Fin 4 → ℤ) with hgdef
  have ya : (a : ℤ) = g * y' 0 := hy' 0 (Finset.mem_univ _)
  have yb : (b : ℤ) = g * y' 1 := hy' 1 (Finset.mem_univ _)
  have yc : (c : ℤ) = g * y' 2 := hy' 2 (Finset.mem_univ _)
  have yd : (d : ℤ) = g * y' 3 := hy' 3 (Finset.mem_univ _)
  have hg0 : 0 ≤ g := Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
  have ia : (0 : ℤ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha0
  have ib : (0 : ℤ) < b := by exact_mod_cast (show 0 < b by omega)
  have ic : (0 : ℤ) < c := by exact_mod_cast Nat.pos_of_ne_zero hc0
  have id : (0 : ℤ) < d := by exact_mod_cast (show 0 < d by omega)
  have p0 : 0 < y' 0 := pos_of_mul_pos_right (ya ▸ ia) hg0
  have p1 : 0 < y' 1 := pos_of_mul_pos_right (yb ▸ ib) hg0
  have p2 : 0 < y' 2 := pos_of_mul_pos_right (yc ▸ ic) hg0
  have p3 : 0 < y' 3 := pos_of_mul_pos_right (yd ▸ id) hg0
  have hg : 0 < g := by
    rcases hg0.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at ya
      omega
  have l01 : y' 0 < y' 1 := by
    have : (a : ℤ) < b := by exact_mod_cast hab
    rw [ya, yb] at this
    exact lt_of_mul_lt_mul_left this hg0
  have l23 : y' 2 < y' 3 := by
    have : (c : ℤ) < d := by exact_mod_cast hcd
    rw [yc, yd] at this
    exact lt_of_mul_lt_mul_left this hg0
  have n02 : y' 0 ≠ y' 2 := by
    intro h0
    apply hac
    have : (a : ℤ) = c := by rw [ya, yc, h0]
    exact_mod_cast this
  have n03 : y' 0 ≠ y' 3 := by
    intro h0
    apply had
    have : (a : ℤ) = d := by rw [ya, yd, h0]
    exact_mod_cast this
  have hEq : y' 0 ^ N + y' 1 ^ N = y' 2 ^ N + y' 3 ^ N := by
    have h1 : g ^ N * (y' 0 ^ N + y' 1 ^ N) = g ^ N * (y' 2 ^ N + y' 3 ^ N) := by
      rw [ya, yb, yc, yd] at heq
      linear_combination heq
    exact mul_left_cancel₀ (pow_ne_zero N hg.ne') h1
  have q02 : y' 0 ^ N ≠ y' 2 ^ N := fun h0 => n02 ((pow_left_inj₀ p0.le p2.le hN0).mp h0)
  have q03 : y' 0 ^ N ≠ y' 3 ^ N := fun h0 => n03 ((pow_left_inj₀ p0.le p3.le hN0).mp h0)
  have r0 : 0 < y' 0 ^ N := pow_pos p0 N
  have r1 : 0 < y' 1 ^ N := pow_pos p1 N
  have r2 : 0 < y' 2 ^ N := pow_pos p2 N
  have r3 : 0 < y' 3 ^ N := pow_pos p3 N
  -- the four-term point `x = (y₀ ^ N, y₁ ^ N, -y₂ ^ N, -y₃ ^ N)`
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → ℤ, x = ![y' 0 ^ N, y' 1 ^ N, -(y' 2 ^ N), -(y' 3 ^ N)] :=
    ⟨_, rfl⟩
  have hsum : ∑ i, x i = 0 := by
    rw [Fin.sum_univ_four, hx]
    simp only [Matrix.cons_val]
    linarith
  have h1 : ∀ i, x i ≠ 0 := by
    intro i
    fin_cases i <;>
      simp only [hx, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
      intro h0 <;> linarith
  have h2 : ∀ i j, i ≠ j → x i + x j ≠ 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp only [hx, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;>
      first
        | exact absurd rfl hij
        | (intro h0
           first
             | linarith
             | exact q02 (by linarith)
             | exact q03 (by linarith))
  have hgcd : Finset.univ.gcd x = 1 := by
    refine gcd_pow_eq_one N y' x hg' (fun i => ?_) h1
    fin_cases i <;> simp [hx]
  have hb := hn x hsum (no_vanishing_subsum x hsum h1 h2) hgcd h1
  -- the radical is at most `y₀ y₁ y₂ y₃ ≤ M ^ 4`
  set M : ℤ := max (y' 1) (y' 3) with hMdef
  have hM1 : y' 1 ≤ M := le_max_left _ _
  have hM3 : y' 3 ≤ M := le_max_right _ _
  have hprod : ∏ i, x i = (y' 0 * y' 1 * y' 2 * y' 3) ^ N := by
    rw [Fin.prod_univ_four, hx]
    simp only [Matrix.cons_val]
    ring
  have hmpos : 0 < y' 0 * y' 1 * y' 2 * y' 3 := by positivity
  have hmM : y' 0 * y' 1 * y' 2 * y' 3 ≤ M ^ 4 := by
    have := mul_le_mul (mul_le_mul (mul_le_mul (show y' 0 ≤ M by linarith) hM1 p1.le (by linarith))
      (show y' 2 ≤ M by linarith) p2.le (by positivity)) hM3 p3.le (by positivity)
    linarith [this, show M ^ 4 = M * M * M * M by ring]
  have hR : radical (∏ i, x i).natAbs ≤ (y' 0 * y' 1 * y' 2 * y' 3).natAbs := by
    rw [hprod, Int.natAbs_pow]
    exact radical_pow_le _ N (by omega) hN0
  have hRM : ((radical (∏ i, x i).natAbs : ℕ) : ℝ) ≤ (M : ℝ) ^ 4 := by
    have h3 : ((radical (∏ i, x i).natAbs : ℕ) : ℤ) ≤ M ^ 4 := by
      have := Int.natAbs_of_nonneg hmpos.le
      omega
    exact_mod_cast h3
  have hR1 : (1 : ℝ) ≤ ((radical (∏ i, x i).natAbs : ℕ) : ℝ) := by
    exact_mod_cast one_le_radical
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by
    have : (2 : ℤ) ≤ M := by linarith
    exact_mod_cast this
  have hMN : (M : ℝ) ^ N ≤ C * ((radical (∏ i, x i).natAbs : ℕ) : ℝ) ^ κ := by
    rcases le_total (y' 1) (y' 3) with hle | hle
    · have hM : M = y' 3 := max_eq_right hle
      have := hb 3
      have hx3 : x 3 = -(y' 3 ^ N) := by rw [hx]; rfl
      rw [hx3] at this
      rw [hM]
      push_cast at this
      rwa [abs_neg, abs_of_pos (by positivity)] at this
    · have hM : M = y' 1 := max_eq_left hle
      have := hb 1
      have hx1 : x 1 = y' 1 ^ N := by rw [hx]; rfl
      rw [hx1] at this
      rw [hM]
      push_cast at this
      rwa [abs_of_pos (by positivity)] at this
  exact pow_le_rpow_false κ C M _ k j hk hj hM2 hR1 hRM hMN

end AbcCond.Erdos324
