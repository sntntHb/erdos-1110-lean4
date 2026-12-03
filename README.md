# Erdős Problem #1110 in Lean 4 (`v2.0.0`)

[![Verify Lean 4](https://github.com/sntntHb/erdos-1110-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/erdos-1110-lean4/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24770250.svg)](https://doi.org/10.5281/zenodo.24770250)
[![Concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24770249.svg)](https://doi.org/10.5281/zenodo.24770249)

Complete, unconditional, standalone Mathlib-only Lean 4 (`v4.33.1`) formalization of **Erdős Problem #1110** (`FormalConjectures.ErdosProblems.erdos_1110`), verified with **zero `sorry`**, **zero compiler warnings**, **zero `native_decide`**, and **only standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

> **Full Resolution (`v2.0.0`):** `erdos_1110` is proved unconditionally for **all** coprime pairs $(p, q)$ with $2 \le q < p$ and $(p, q) \neq (3, 2)$, including the three critical high-entropy pairs **$(5, 2)$, $(9, 2)$, and $(5, 3)$** (`erdos_1110_5_2`, `erdos_1110_9_2`, `erdos_1110_5_3`). Zero open pairs remain.

## Exact Specification Match

The definitions in [Erdos1110Solution.lean](Erdos1110Solution.lean) match `FormalConjectures/ErdosProblems/246.lean` (`Erdos246.Gamma`) and `FormalConjectures/ErdosProblems/1110.lean` (`Erdos1110.Representable`) verbatim, and `erdos_1110` matches the target statement in `FormalConjectures/ErdosProblems/1110.lean`:

```lean
def Gamma (a b : ℕ) : Set ℕ :=
  {x | ∃ k l : ℕ, x = a ^ k * b ^ l}

def Representable (p q n : ℕ) : Prop :=
  ∃ s : Finset ℕ,
    (s : Set ℕ) ⊆ Gamma p q ∧
    IsAntichain (· ∣ ·) (s : Set ℕ) ∧
    s.sum id = n

theorem erdos_1110 :
    ∀ (p q : ℕ), q < p → 2 ≤ q →
      Nat.Coprime p q → ¬(p = 3 ∧ q = 2) →
      ∃ A : Set ℕ, A.Infinite ∧ A.Pairwise Nat.Coprime ∧
        ∀ n ∈ A, ¬Representable p q n
```

## Main Theorems Verified in Lean (`Erdos1110Solution`)

1. **`erdos_1110` (Complete Unconditional Resolution, Section 8)**
   - **Critical Pair `(5, 2)` (`erdos_1110_5_2` & `not_representable_5_2_family`):** Proves $\neg \mathrm{Representable}\; 5\; 2\; (11 \cdot 5^a + 2^B)$ whenever $a \ge 1$ and $55 \cdot 5^a < 4 \cdot 2^B < 56 \cdot 5^a$.
   - **Critical Pair `(9, 2)` (`erdos_1110_9_2` & `not_representable_9_2_family`):** Proves $\neg \mathrm{Representable}\; 9\; 2\; (31 \cdot 9^a + 2^B)$ whenever $a \ge 1$ and $279 \cdot 9^a < 8 \cdot 2^B < 400 \cdot 9^a$.
   - **Critical Pair `(5, 3)` (`erdos_1110_5_3` & `not_representable_5_3_family`):** Proves $\neg \mathrm{Representable}\; 5\; 3\; (4 \cdot 5^a + 3^B)$ whenever $a \ge 1$ and $5 \cdot 5^a < 3^B < 21 \cdot 5^a$.
   - **Unified Mechanism (`not_representable_top_two_levels`, `no_antichain_bounded_p_exp_of_descent`):** Any antichain representation splits cleanly across top levels $\{a, a+1\}$ and lower levels $< a$; top-two-level divisibility leaves a strictly positive remainder whose $q$-adic valuation peels down by `factor_out_prime_pow` and `antichain_div_q_pow` until forced below $p$-exponent $0$ (`k = 0`), contradicting $q \nmid C + q^{B'}$.
   - **Infinite Pairwise-Coprime Sequence (`exists_pow_ratio_modEq`, `erdos_1110_of_euler_family`):** Pigeonhole modular power-ratio density modulo $T = \varphi(P)$ combined with Euler's totient theorem (`Nat.ModEq.pow_totient`) aligns $p^{a + \mathrm{shift}} \equiv 1 \pmod{P}$ and $q^B \equiv 1 \pmod{P}$ so $p^{\mathrm{shift}} n \equiv u_1 + p^{\mathrm{shift}} \pmod{P}$ lies in $\Gamma(p, q)$ (`11 + 5 = 16 = 2^4`, `31 + 1 = 32 = 2^5`, `4 + 1 = 5`), forcing $\gcd(n, P) = 1$ at every step.
2. **`erdos_1110_except_three_pairs` (Sections 3–6)**
   - **`(4, 3)` (`erdos_1110_case_4_3`):** Modulo-3 obstruction ($n \equiv 2 \pmod{3}$) + Euclid's infinitude of primes $\equiv 2 \pmod{3}$.
   - **`(7, 2)` (`erdos_1110_case_7_2`):** Modulo-7 obstruction ($n \bmod 7 \in \{3, 5, 6\}$) + elementary infinitude of primes outside $\{1, 2, 4\} \pmod{7}$.
   - **All remaining pairs** ($q = 2, p \ge 11$; $q = 3, p \ge 7$; $q \ge 4, p \ge 5$): Pascal-triangle recurrence bound $\binom{K + L}{K}$ on divisibility antichains in $[0, K) \times [0, L)$, pure-$\mathbb{N}$ binomial entropy bounds, and Chebyshev's elementary lower bound on $\pi(2m)$.
3. **`erdos_lewin_infinite_nonrep` (Section 2)** & **Universal 2D Frobenius Theorem (Section 7)** (`not_semigroupSum_outside_lowerSet`, `antichain_lstrip_of_sum_eq_frobNum`, `threshold_frobNum_requires_small_term`, `not_representable_frobenius_one`, `not_representable_frobenius_two`).

## Audit Summary (`-j 1`)

From [erdos_1110_audit_output.txt](erdos_1110_audit_output.txt):

```text
=== 1. STATIC FORBIDDEN-TOKEN SCAN ===
STATIC_SCAN_OK (0 forbidden tokens)

=== 2. LAKE ENV LEAN -j 1 COMPILE (Erdos1110Solution.lean) ===
COMPILE_EXIT_CODE=0

=== 3. AXIOM AUDIT (Lean.collectAxioms) ===
AXIOMS_OK decls=420 allowed=[propext, Classical.choice, Quot.sound]
AUDIT_EXIT_CODE=0
```

## Repository Contents

- `Erdos1110Solution.lean` — Standalone Mathlib-only Lean 4 (`v4.33.1`) formalization (3,211 lines, 420 audited declarations).
- `run_lean_audit_j1.py` — Single-threaded (`-j 1`) forbidden-token scanner, Lean compiler check, and `Lean.collectAxioms` auditor.
- `erdos_1110_audit_output.txt` — Recorded `-j 1` verification output.
- `erdos_abc_arsenal_scout.py` & `erdos_abc_arsenal_scout_output.txt` — Numerical scouting script and output.
- `lean-toolchain` — Pinned to `leanprover/lean4:v4.33.1`.

## Reproduce Locally

Inside a Mathlib workspace pinned to `leanprover/lean4:v4.33.1` (e.g., `google-deepmind/formal-conjectures`):

```bash
lake env lean Erdos1110Solution.lean
```

Or run the full single-threaded audit script (`run_lean_audit_j1.py`, adjusting `FC_DIR` / `OUT_DIR` paths to your local checkout):

```bash
python run_lean_audit_j1.py Erdos1110Solution.lean erdos_1110_audit_output.txt
```
