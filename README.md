# Erdős Problem #1110 in Lean 4 (`v1.1.0`)

Standalone Mathlib-only Lean 4 (`v4.33.1`) formalization of **Erdős Problem #1110** (`FormalConjectures.ErdosProblems.erdos_1110`), verified with **zero `sorry`**, **zero compiler warnings**, **zero `native_decide`**, and **only standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

> **Scope & Open Status Note:** In `v1.1.0`, `erdos_1110_except_three_pairs` unconditionally proves the existence of an infinite **pairwise coprime** set of non-representable integers for **all** coprime pairs $(p, q)$ with $2 \le q < p$ except the known $d$-complete pair $(3, 2)$ and the three critical high-entropy pairs **$(5, 2)$, $(9, 2)$, and $(5, 3)$** (matching the reduction boundary of Yu–Chen 2022). In addition, `erdos_lewin_infinite_nonrep` unconditionally proves `{n : ℕ | ¬ Representable p q n}.Infinite` for **all** coprime $2 \le q < p$ with $(p, q) \neq (3, 2)$, including $(5, 2)$, $(9, 2)$, and $(5, 3)$, and Section 7 establishes the **Universal 2D Frobenius Theorem** for all coprime $p, q \ge 2$ and all finite lower sets $F \subset \mathbb{N}^2$. Closing pairwise-coprime infinite non-representability for the three remaining critical pairs $(5, 2)$, $(9, 2)$, and $(5, 3)$ remains **open** in `v1.1.0` and is under active investigation.

## Exact Specification Match

The definitions in [Erdos1110Solution.lean](Erdos1110Solution.lean) match `FormalConjectures/ErdosProblems/246.lean` (`Erdos246.Gamma`) and `FormalConjectures/ErdosProblems/1110.lean` (`Erdos1110.Representable`) verbatim:

```lean
def Gamma (a b : ℕ) : Set ℕ :=
  {x | ∃ k l : ℕ, x = a ^ k * b ^ l}

def Representable (p q n : ℕ) : Prop :=
  ∃ s : Finset ℕ,
    (s : Set ℕ) ⊆ Gamma p q ∧
    IsAntichain (· ∣ ·) (s : Set ℕ) ∧
    s.sum id = n
```

## Main Theorems Verified in Lean (`Erdos1110Solution`)

1. **`erdos_1110_except_three_pairs`**
   For every coprime pair $2 \le q < p$ with $(p, q) \notin \{(3, 2), (5, 2), (9, 2), (5, 3)\}$:
   $$\exists A \subseteq \mathbb{N},\quad A\text{ is infinite} \;\wedge\; A\text{ is pairwise coprime} \;\wedge\; \forall n \in A,\; \neg \mathrm{Representable}\; p\; q\; n.$$
   - **`(4, 3)` (`erdos_1110_case_4_3`):** Modulo-3 obstruction ($n \equiv 2 \pmod{3}$ is non-representable) combined with Euclid's elementary infinitude of primes $\equiv 2 \pmod{3}$.
   - **`(7, 2)` (`erdos_1110_case_7_2`):** Modulo-7 obstruction ($n \bmod 7 \in \{3, 5, 6\}$ is non-representable) combined with elementary infinitude of primes outside $\{1, 2, 4\} \pmod{7}$.
   - **All remaining low-entropy pairs** ($q = 2, p \ge 11$; $q = 3, p \ge 7$; $q \ge 4, p \ge 5$): Pascal-triangle recurrence bound $\binom{K + L}{K}$ on divisibility antichains in $[0, K) \times [0, L)$, pure-$\mathbb{N}$ binomial entropy bounds (with explicit integer-power witnesses $(D=101)$, $(D=15)$, $(D=14)$), and Chebyshev's elementary lower bound on $\pi(2m)$ via prime factorization of $\binom{2m}{m}$.
2. **`erdos_lewin_infinite_nonrep`**
   For **all** coprime pairs $2 \le q < p$ with $(p, q) \neq (3, 2)$ (including $(5, 2)$, $(9, 2)$, and $(5, 3)$):
   $$\{n \in \mathbb{N} \mid \neg \mathrm{Representable}\; p\; q\; n\} \text{ is infinite},$$
   via Erdős–Lewin scale invariance `Representable p q (p^a * n) ↔ Representable p q n` applied to explicit non-representable witnesses (`3` for `(5, 2)`, `5` for `(9, 2)`, and `2` for `(5, 3)`).
3. **Universal 2D Frobenius Theorem (`Section 7`, new in `v1.1.0`)**
   - **`not_semigroupSum_outside_lowerSet`**: For **all** coprime $p, q \ge 2$ and **all** finite lower sets (order ideals) $F \subset \mathbb{N}^2$, the 2D Frobenius threshold
     $$N(F) = (p - 1)(q - 1)\sum_{(k, l) \in F} p^k q^l - 1$$
     cannot be written as any nonnegative integer linear combination $\sum_{(k, l) \notin F} c_{k,l} p^k q^l$, proved unconditionally via the exact 2D telescoping recurrence `frobNumZ_recurrence` and strong induction on $|F|$.
   - **`antichain_lstrip_of_sum_eq_frobNum`**: Forced L-strip localization — any divisibility antichain summing to $N(F)$ must pick an element $(k_0, l_0) \in F$, trapping all remaining summands in $([0, k_0) \times (l_0, \infty)) \cup ((k_0, \infty) \times [0, l_0))$.
   - **`threshold_frobNum_requires_small_term`**: Generalization of Blecksmith–McCallum–Selfridge (1998, Theorem 2) from $(3, 2)$ to **all** coprime $(p, q)$ and all thresholds $m \ge 1$.
   - **`frobNum_rect`**: Rectangular closed form $N([0, K) \times [0, L)) = p^K q^L - p^K - q^L$.
   - **`not_representable_frobenius_one`** & **`not_representable_frobenius_two`**: Uniform non-computational proofs that $pq - p - q$ (for all coprime $2 \le q < p$, $(p, q) \neq (3, 2)$) and $pq^2 - p - q^2$ (for all coprime $2 \le q$, $q + 2 \le p$, including $(5, 2), (9, 2), (5, 3)$) are non-representable.

## Audit Summary (`-j 1`)

From [erdos_1110_audit_output.txt](erdos_1110_audit_output.txt):

```text
=== 1. STATIC FORBIDDEN-TOKEN SCAN ===
STATIC_SCAN_OK (0 forbidden tokens)

=== 2. LAKE ENV LEAN -j 1 COMPILE (Erdos1110Solution.lean) ===
COMPILE_EXIT_CODE=0

=== 3. AXIOM AUDIT (Lean.collectAxioms) ===
AXIOMS_OK decls=217 allowed=[propext, Classical.choice, Quot.sound]
AUDIT_EXIT_CODE=0
```

## Repository Contents

- `Erdos1110Solution.lean` — Standalone Mathlib-only Lean 4 (`v4.33.1`) formalization (1,821 lines, 217 audited declarations).
- `run_lean_audit_j1.py` — Single-threaded (`-j 1`) forbidden-token scanner, Lean compiler check, and `Lean.collectAxioms` auditor.
- `erdos_1110_audit_output.txt` — Recorded `-j 1` verification output.
- `erdos_abc_arsenal_scout.py` & `erdos_abc_arsenal_scout_output.txt` — Numerical scouting script and output (entropy thresholds, modular obstructions, DP density measurements).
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
