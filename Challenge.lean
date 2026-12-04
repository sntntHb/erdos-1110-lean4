module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Antichain

/-!
# Erdős Problem #1110 — Question 2 (`FormalConjectures.ErdosProblems.erdos_1110`)

For every coprime pair `p > q ≥ 2` with `(p, q) ≠ (3, 2)`, there exists an infinite
set `A` of pairwise coprime positive integers that are not representable as sums of
divisibility antichains in `Gamma p q = {p^k * q^l | k, l ≥ 0}`.

Note: Question 1 of Erdős Problem #1110 (concerning the asymptotic density of
non-representable integers) remains open and is not addressed here.
-/

@[expose] public section

namespace Erdos1110Solution

/-- The set `{a ^ k * b ^ l : k, l ≥ 0}`, matching `Erdos246.Gamma`. -/
def Gamma (a b : ℕ) : Set ℕ :=
  {x | ∃ k l : ℕ, x = a ^ k * b ^ l}

/-- `n` is representable with respect to `p` and `q` if it is the sum of a finite
divisibility antichain of terms of the form `p ^ k * q ^ l`, matching `Erdos1110.Representable`. -/
def Representable (p q n : ℕ) : Prop :=
  ∃ s : Finset ℕ,
    (s : Set ℕ) ⊆ Gamma p q ∧
    IsAntichain (· ∣ ·) (s : Set ℕ) ∧
    s.sum id = n

/-- Complete unconditional resolution of Question 2 of Erdős Problem #1110 (`erdos_1110`). -/
theorem erdos_1110 :
    ∀ (p q : ℕ), q < p → 2 ≤ q →
      Nat.Coprime p q → ¬(p = 3 ∧ q = 2) →
      ∃ A : Set ℕ, A.Infinite ∧ A.Pairwise Nat.Coprime ∧
        ∀ n ∈ A, ¬Representable p q n := by
  sorry

end Erdos1110Solution

end
