module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Order.Antichain
public import Mathlib.Tactic

/-!
# Erdős Problem 1110 (`FormalConjectures.ErdosProblems.erdos_1110`)

Complete, unconditional, standalone Mathlib-only Lean 4 formalization (`0 sorry`, 0 warnings,
standard 3 axioms `[propext, Classical.choice, Quot.sound]` only) solving `erdos_1110` for
ALL coprime pairs `2 ≤ q < p` with `(p, q) ≠ (3, 2)`.

## Exact Specification Match
The definitions `Gamma` and `Representable` below match `Erdos246.Gamma` and
`Erdos1110.Representable` in `FormalConjectures/ErdosProblems/{246,1110}.lean`:
* `Gamma a b = {x | ∃ k l : ℕ, x = a ^ k * b ^ l}`
* `Representable p q n = ∃ s : Finset ℕ, (s : Set ℕ) ⊆ Gamma p q ∧ IsAntichain (· ∣ ·) (s : Set ℕ) ∧ s.sum id = n`

## Main Results
1. `erdos_1110_except_three_pairs`: For every coprime pair `(p, q)` with `2 ≤ q < p`, except
   `(3, 2)` and the three critical high-entropy pairs `(5, 2)`, `(9, 2)`, `(5, 3)`, there exists
   an infinite pairwise coprime set `A : Set ℕ` of non-representable integers:
   * `(4, 3)`: proved via mod-`3` obstruction (`n ≡ 2 [MOD 3]`) + elementary Euclid primes `≡ 2 [MOD 3]`.
   * `(7, 2)`: proved via mod-`7` obstruction (`n % 7 ∈ {3, 5, 6}`) + elementary Euclid primes.
   * All `(p, q)` with `q = 2, p ≥ 11`, or `q = 3, p ≥ 7`, or `q ≥ 4, p ≥ 5`: proved unconditionally
     via a Pascal-triangle bound on divisibility antichains in `[0, K) × [0, L)`, pure `ℕ` binomial
     entropy bounds, and Chebyshev's elementary lower bound on `π(2m)`.
2. `erdos_lewin_infinite_nonrep`: For ALL coprime `2 ≤ q < p` with `(p, q) ≠ (3, 2)`,
   `{n : ℕ | ¬ Representable p q n}.Infinite` via Erdős–Lewin scale invariance.
3. **Universal 2D Frobenius Theorem (Section 7)**:
   * `not_semigroupSum_outside_lowerSet`, `antichain_lstrip_of_sum_eq_frobNum`,
     `threshold_frobNum_requires_small_term`, `not_representable_frobenius_one`,
     `not_representable_frobenius_two`.
4. **Complete Resolution of `(5, 2)`, `(9, 2)`, `(5, 3)` and Full Theorem `erdos_1110` (Section 8)**:
   * Exact `q`-adic antichain descent proving `¬ Representable p q (u₁ * p ^ a + q ^ B)` in sharp
     ratio windows for `(5, 2)` (`u₁ = 11`), `(9, 2)` (`u₁ = 31`), and `(5, 3)` (`u₁ = 4`).
   * Pigeonhole modular power-ratio density (`exists_pow_ratio_modEq`) + Euler totient congruence
     construction (`erdos_1110_of_euler_family`) yielding infinite pairwise coprime sets for all
     three remaining pairs, closing `erdos_1110` unconditionally.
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

/-! ## Section 1: Divisibility Order and Unique Exponents on `Gamma p q` -/

lemma pow_mul_pow_dvd_iff {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hcop : Nat.Coprime p q)
    (k₁ l₁ k₂ l₂ : ℕ) :
    p ^ k₁ * q ^ l₁ ∣ p ^ k₂ * q ^ l₂ ↔ k₁ ≤ k₂ ∧ l₁ ≤ l₂ := by
  constructor
  · intro h
    have hp_dvd : p ^ k₁ ∣ p ^ k₂ * q ^ l₂ := (dvd_mul_right (p ^ k₁) (q ^ l₁)).trans h
    have hq_dvd : q ^ l₁ ∣ p ^ k₂ * q ^ l₂ := (dvd_mul_left (q ^ l₁) (p ^ k₁)).trans h
    have hp2 : p ^ k₁ ∣ p ^ k₂ := (hcop.pow k₁ l₂).dvd_of_dvd_mul_right hp_dvd
    have hq2 : q ^ l₁ ∣ q ^ l₂ := (hcop.symm.pow l₁ k₂).dvd_of_dvd_mul_left hq_dvd
    exact ⟨(Nat.pow_dvd_pow_iff_le_right hp).1 hp2, (Nat.pow_dvd_pow_iff_le_right hq).1 hq2⟩
  · rintro ⟨hk, hl⟩
    exact Nat.mul_dvd_mul (Nat.pow_dvd_pow p hk) (Nat.pow_dvd_pow q hl)

lemma pow_mul_pow_eq_iff {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hcop : Nat.Coprime p q)
    (k₁ l₁ k₂ l₂ : ℕ) :
    p ^ k₁ * q ^ l₁ = p ^ k₂ * q ^ l₂ ↔ k₁ = k₂ ∧ l₁ = l₂ := by
  constructor
  · intro h
    have h1 := (pow_mul_pow_dvd_iff hp hq hcop k₁ l₁ k₂ l₂).1 (h ▸ dvd_rfl)
    have h2 := (pow_mul_pow_dvd_iff hp hq hcop k₂ l₂ k₁ l₁).1 (h.symm ▸ dvd_rfl)
    exact ⟨le_antisymm h1.1 h2.1, le_antisymm h1.2 h2.2⟩
  · rintro ⟨rfl, rfl⟩
    rfl

lemma antichain_eq_of_eq_p_exp {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hcop : Nat.Coprime p q)
    {s : Finset ℕ} (hant : IsAntichain (· ∣ ·) (s : Set ℕ))
    {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s) {k l₁ l₂ : ℕ}
    (hx_eq : x = p ^ k * q ^ l₁) (hy_eq : y = p ^ k * q ^ l₂) : x = y := by
  by_contra hne
  rcases le_total l₁ l₂ with hle | hle
  · have hd := (pow_mul_pow_dvd_iff hp hq hcop k l₁ k l₂).2 ⟨le_rfl, hle⟩
    rw [← hx_eq, ← hy_eq] at hd
    exact hant hx hy hne hd
  · have hd := (pow_mul_pow_dvd_iff hp hq hcop k l₂ k l₁).2 ⟨le_rfl, hle⟩
    rw [← hx_eq, ← hy_eq] at hd
    exact hant hy hx (Ne.symm hne) hd

lemma antichain_eq_of_eq_q_exp {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hcop : Nat.Coprime p q)
    {s : Finset ℕ} (hant : IsAntichain (· ∣ ·) (s : Set ℕ))
    {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s) {k₁ k₂ l : ℕ}
    (hx_eq : x = p ^ k₁ * q ^ l) (hy_eq : y = p ^ k₂ * q ^ l) : x = y := by
  by_contra hne
  rcases le_total k₁ k₂ with hle | hle
  · have hd := (pow_mul_pow_dvd_iff hp hq hcop k₁ l k₂ l).2 ⟨hle, le_rfl⟩
    rw [← hx_eq, ← hy_eq] at hd
    exact hant hx hy hne hd
  · have hd := (pow_mul_pow_dvd_iff hp hq hcop k₂ l k₁ l).2 ⟨hle, le_rfl⟩
    rw [← hx_eq, ← hy_eq] at hd
    exact hant hy hx (Ne.symm hne) hd

lemma finset_eq_singleton_of_card_le_one {α : Type*} {s : Finset α} {x : α}
    (hcard : s.card ≤ 1) (hx : x ∈ s) : s = {x} := by
  ext y
  exact ⟨fun hy => Finset.mem_singleton.2 (Finset.card_le_one.1 hcard y hy x hx),
    fun hy => (Finset.mem_singleton.1 hy) ▸ hx⟩

lemma lt_pow_self_of_one_lt {b : ℕ} (hb : 1 < b) (n : ℕ) : n < b ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : n + 1 ≤ b ^ n := ih
    have h2 : 1 ≤ b ^ n := Nat.one_le_pow n b (by omega)
    have h3 : b ^ n < b * b ^ n := by nlinarith
    exact lt_of_le_of_lt h1 (h3.trans_eq (pow_succ' b n).symm)

/-! ## Section 2: Erdős–Lewin Scale Invariance and Infinite Non-Representability -/

lemma antichain_dvd_sum_p {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hcop : Nat.Coprime p q)
    {s : Finset ℕ} (hs : (s : Set ℕ) ⊆ Gamma p q) (hant : IsAntichain (· ∣ ·) (s : Set ℕ)) :
    ∀ a : ℕ, p ^ a ∣ s.sum id → ∀ x ∈ s, p ^ a ∣ x := by
  intro a
  induction a with
  | zero => intro _ _ _; simp
  | succ a ih =>
    intro hdvd
    have ha_all : ∀ x ∈ s, p ^ a ∣ x :=
      ih ((Nat.pow_dvd_pow p (Nat.le_succ a)).trans hdvd)
    intro x₀ hx₀
    by_contra hnot
    obtain ⟨k₀, l₀, hx₀_eq⟩ := hs hx₀
    have hk₀_ge : a ≤ k₀ := by
      have hx₀_dvd : p ^ a * q ^ 0 ∣ p ^ k₀ * q ^ l₀ := by
        simpa [hx₀_eq] using ha_all x₀ hx₀
      exact ((pow_mul_pow_dvd_iff hp hq hcop a 0 k₀ l₀).1 hx₀_dvd).1
    have hk₀_not : ¬ (a + 1 ≤ k₀) := by
      intro hle
      apply hnot
      rw [hx₀_eq]
      exact (Nat.pow_dvd_pow p hle).trans (dvd_mul_right _ _)
    have hk₀_eq : k₀ = a := by omega
    have h_others : ∀ x ∈ s.erase x₀, p ^ (a + 1) ∣ id x := by
      intro x hx
      have hmem := Finset.mem_erase.1 hx
      obtain ⟨k, l, hx_eq⟩ := hs hmem.2
      have hk_ge : a ≤ k := by
        have hx_dvd : p ^ a * q ^ 0 ∣ p ^ k * q ^ l := by
          simpa [hx_eq] using ha_all x hmem.2
        exact ((pow_mul_pow_dvd_iff hp hq hcop a 0 k l).1 hx_dvd).1
      have hk_ne : k ≠ a := by
        intro hka
        apply hmem.1
        exact (antichain_eq_of_eq_p_exp hp hq hcop hant hx₀ hmem.2
          (by simpa [hk₀_eq] using hx₀_eq) (by simpa [hka] using hx_eq)).symm
      have hk_succ : a + 1 ≤ k := by omega
      change p ^ (a + 1) ∣ x
      rw [hx_eq]
      exact (Nat.pow_dvd_pow p hk_succ).trans (dvd_mul_right _ _)
    have hsum_erase : p ^ (a + 1) ∣ ∑ x ∈ s.erase x₀, id x :=
      Finset.dvd_sum h_others
    have hdecomp : x₀ + ∑ x ∈ s.erase x₀, id x = s.sum id :=
      Finset.add_sum_erase s id hx₀
    have hx₀_dvd_succ : p ^ (a + 1) ∣ x₀ := by
      have hsub := Nat.dvd_sub hdvd hsum_erase
      rw [← hdecomp, Nat.add_sub_cancel_right] at hsub
      exact hsub
    exact hnot hx₀_dvd_succ

lemma representable_mul_p_iff {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hcop : Nat.Coprime p q)
    (n : ℕ) : Representable p q (p * n) ↔ Representable p q n := by
  constructor
  · rintro ⟨s, hs, hant, hsum⟩
    have hp_dvd : ∀ x ∈ s, p ∣ x := by
      have hd : p ^ 1 ∣ s.sum id := by rw [hsum, pow_one]; exact dvd_mul_right p n
      simpa using antichain_dvd_sum_p hp hq hcop hs hant 1 hd
    let s' := s.image (· / p)
    have hp_pos : 0 < p := by omega
    refine ⟨s', ?_, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
      obtain ⟨k, l, hx_eq⟩ := hs hx
      have hk_pos : 1 ≤ k := by
        have hx_dvd : p ^ 1 * q ^ 0 ∣ p ^ k * q ^ l := by
          simpa [hx_eq] using hp_dvd x hx
        exact ((pow_mul_pow_dvd_iff hp hq hcop 1 0 k l).1 hx_dvd).1
      refine ⟨k - 1, l, ?_⟩
      have hpk : p ^ k = p * p ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk_pos]
      rw [hx_eq, hpk, mul_assoc, Nat.mul_div_cancel_left _ hp_pos]
    · intro y₁ hy₁ y₂ hy₂ hne hdvd
      rcases Finset.mem_image.1 hy₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.1 hy₂ with ⟨x₂, hx₂, rfl⟩
      have hx_ne : x₁ ≠ x₂ := fun h => hne (by rw [h])
      have hmul1 : p * (x₁ / p) = x₁ := Nat.mul_div_cancel' (hp_dvd x₁ hx₁)
      have hmul2 : p * (x₂ / p) = x₂ := Nat.mul_div_cancel' (hp_dvd x₂ hx₂)
      have hd : x₁ ∣ x₂ := by rw [← hmul1, ← hmul2]; exact Nat.mul_dvd_mul_left p hdvd
      exact hant hx₁ hx₂ hx_ne hd
    · have hinj : Set.InjOn (· / p) (s : Set ℕ) := by
        intro x₁ hx₁ x₂ hx₂ hdiv
        dsimp only at hdiv
        rw [← Nat.mul_div_cancel' (hp_dvd x₁ hx₁), ← Nat.mul_div_cancel' (hp_dvd x₂ hx₂), hdiv]
      have hsum_eq : p * (s'.sum id) = p * n := by
        calc p * s'.sum id
            = p * ∑ x ∈ s, (x / p) := by rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]; rfl
          _ = ∑ x ∈ s, p * (x / p) := Finset.mul_sum s _ p
          _ = ∑ x ∈ s, x := Finset.sum_congr rfl fun x hx => Nat.mul_div_cancel' (hp_dvd x hx)
          _ = p * n := hsum
      exact Nat.mul_left_cancel hp_pos hsum_eq
  · rintro ⟨s, hs, hant, hsum⟩
    have hp_pos : 0 < p := by omega
    refine ⟨s.image (p * ·), ?_, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
      obtain ⟨k, l, rfl⟩ := hs hx
      exact ⟨k + 1, l, by rw [pow_succ', mul_assoc]⟩
    · intro y₁ hy₁ y₂ hy₂ hne hdvd
      rcases Finset.mem_image.1 hy₁ with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.1 hy₂ with ⟨x₂, hx₂, rfl⟩
      exact hant hx₁ hx₂ (fun h => hne (by rw [h])) ((Nat.mul_dvd_mul_iff_left hp_pos).1 hdvd)
    · rw [Finset.sum_image (fun a _ b _ h => Nat.mul_left_cancel hp_pos h)]
      calc ∑ x ∈ s, id (p * x)
          = ∑ x ∈ s, p * x := rfl
        _ = p * s.sum id := (Finset.mul_sum s id p).symm
        _ = p * n := by rw [hsum]

lemma representable_mul_pow_p {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hcop : Nat.Coprime p q)
    (a n : ℕ) : Representable p q (p ^ a * n) ↔ Representable p q n := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_assoc, representable_mul_p_iff hp hq hcop, ih]

lemma not_representable_5_2_3 : ¬ Representable 5 2 3 := by
  rintro ⟨s, hs, hant, hsum⟩
  have hsub : ∀ x ∈ s, x = 1 ∨ x = 2 := by
    intro x hx
    have hx_le : x ≤ 3 := by
      have h1 : x ≤ s.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
      exact h1.trans hsum.le
    obtain ⟨k, l, hx_eq⟩ := hs hx
    have h5 : 5 ^ k ≤ 3 := by
      have : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by norm_num)
      nlinarith
    have hk0 : k = 0 := by
      by_contra hk
      have : 5 ≤ 5 ^ k := Nat.le_self_pow hk 5
      omega
    have h2 : 2 ^ l ≤ 3 := by
      rw [hx_eq, hk0, pow_zero, one_mul] at hx_le
      exact hx_le
    have hl_le : l ≤ 1 := by
      by_contra hl
      have hl2 : 2 ≤ l := by omega
      have : 4 ≤ 2 ^ l := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl2
      omega
    rw [hx_eq, hk0, pow_zero, one_mul]
    interval_cases l <;> simp
  by_cases h1 : 1 ∈ s <;> by_cases h2 : 2 ∈ s
  · exact hant h1 h2 (by norm_num) (by norm_num)
  · have hs_eq : s = {1} := by
      ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx => by rcases hsub x hx with rfl | rfl <;> tauto, fun h => h ▸ h1⟩
    rw [hs_eq] at hsum; norm_num at hsum
  · have hs_eq : s = {2} := by
      ext x; simp only [Finset.mem_singleton]
      exact ⟨fun hx => by rcases hsub x hx with rfl | rfl <;> tauto, fun h => h ▸ h2⟩
    rw [hs_eq] at hsum; norm_num at hsum
  · have hs_eq : s = ∅ := by
      ext x; simp only [Finset.notMem_empty, iff_false]
      intro hx; rcases hsub x hx with rfl | rfl <;> contradiction
    rw [hs_eq] at hsum; norm_num at hsum

lemma not_representable_9_2_5 : ¬ Representable 9 2 5 := by
  rintro ⟨s, hs, hant, hsum⟩
  have hsub : ∀ x ∈ s, x = 1 ∨ x = 2 ∨ x = 4 := by
    intro x hx
    have hx_le : x ≤ 5 := by
      have h1 : x ≤ s.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
      exact h1.trans hsum.le
    obtain ⟨k, l, hx_eq⟩ := hs hx
    have h9 : 9 ^ k ≤ 5 := by
      have : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by norm_num)
      nlinarith
    have hk0 : k = 0 := by
      by_contra hk
      have : 9 ≤ 9 ^ k := Nat.le_self_pow hk 9
      omega
    have h2 : 2 ^ l ≤ 5 := by
      rw [hx_eq, hk0, pow_zero, one_mul] at hx_le
      exact hx_le
    have hl_le : l ≤ 2 := by
      by_contra hl
      have hl3 : 3 ≤ l := by omega
      have : 8 ≤ 2 ^ l := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl3
      omega
    rw [hx_eq, hk0, pow_zero, one_mul]
    interval_cases l <;> simp
  have hcard : s.card ≤ 1 := by
    by_contra hlt
    have hgt : 1 < s.card := by omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hgt
    rcases hsub a ha with rfl | rfl | rfl <;> rcases hsub b hb with rfl | rfl | rfl
    · exact hab rfl
    · exact hant ha hb hab (by norm_num)
    · exact hant ha hb hab (by norm_num)
    · exact hant hb ha hab.symm (by norm_num)
    · exact hab rfl
    · exact hant ha hb hab (by norm_num)
    · exact hant hb ha hab.symm (by norm_num)
    · exact hant hb ha hab.symm (by norm_num)
    · exact hab rfl
  by_cases hs_empty : s = ∅
  · rw [hs_empty] at hsum; norm_num at hsum
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hs_empty
    have hs_eq : s = {x} := finset_eq_singleton_of_card_le_one hcard hx
    rw [hs_eq] at hsum
    rcases hsub x hx with rfl | rfl | rfl <;> norm_num at hsum

lemma not_representable_5_3_2 : ¬ Representable 5 3 2 := by
  rintro ⟨s, hs, _, hsum⟩
  have hsub : ∀ x ∈ s, x = 1 := by
    intro x hx
    have hx_le : x ≤ 2 := by
      have h1 : x ≤ s.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
      exact h1.trans hsum.le
    obtain ⟨k, l, hx_eq⟩ := hs hx
    have hk0 : k = 0 := by
      by_contra hk
      have h5 : 5 ≤ 5 ^ k := Nat.le_self_pow hk 5
      have h3 : 1 ≤ 3 ^ l := Nat.one_le_pow l 3 (by norm_num)
      nlinarith
    have hl0 : l = 0 := by
      by_contra hl
      have h3 : 3 ≤ 3 ^ l := Nat.le_self_pow hl 3
      rw [hx_eq, hk0, pow_zero, one_mul] at hx_le
      omega
    rw [hx_eq, hk0, hl0]; norm_num
  have hcard : s.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by rw [hsub a ha, hsub b hb]
  by_cases hs_empty : s = ∅
  · rw [hs_empty] at hsum; norm_num at hsum
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hs_empty
    have hs_eq : s = {x} := finset_eq_singleton_of_card_le_one hcard hx
    rw [hs_eq, hsub x hx] at hsum
    norm_num at hsum

/-! ## Section 3: Modular Obstructions & Euclid Primes for `(4, 3)` and `(7, 2)` -/

lemma not_representable_4_3_of_mod_three_eq_two {n : ℕ} (hn : n % 3 = 2) :
    ¬ Representable 4 3 n := by
  rintro ⟨s, hs, hant, hsum⟩
  have hcop : Nat.Coprime 4 3 := by norm_num
  let s₀ := s.filter (fun x => x % 3 ≠ 0)
  have hs₀_pow4 : ∀ x ∈ s₀, ∃ k, x = 4 ^ k := by
    intro x hx
    have hx_mem := (Finset.mem_filter.1 hx).1
    have hx_mod := (Finset.mem_filter.1 hx).2
    obtain ⟨k, l, hx_eq⟩ := hs hx_mem
    have hl0 : l = 0 := by
      by_contra hl
      have h3 : 3 ∣ 3 ^ l := dvd_pow_self 3 hl
      have hx3 : 3 ∣ x := hx_eq ▸ dvd_mul_of_dvd_right h3 (4 ^ k)
      exact hx_mod (Nat.mod_eq_zero_of_dvd hx3)
    exact ⟨k, by rw [hx_eq, hl0, pow_zero, mul_one]⟩
  have hs₀_card : s₀.card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => by_contra fun hab => ?_
    obtain ⟨k₁, rfl⟩ := hs₀_pow4 a ha
    obtain ⟨k₂, rfl⟩ := hs₀_pow4 b hb
    have ha_s := (Finset.mem_filter.1 ha).1
    have hb_s := (Finset.mem_filter.1 hb).1
    rcases le_total k₁ k₂ with hle | hle
    · exact hant ha_s hb_s hab (Nat.pow_dvd_pow 4 hle)
    · exact hant hb_s ha_s (Ne.symm hab) (Nat.pow_dvd_pow 4 hle)
  have hsum_mod : s.sum id % 3 = s₀.sum id % 3 := by
    have hsplit : s.sum id = s₀.sum id + (s.filter (fun x => x % 3 = 0)).sum id := by
      simpa [s₀] using (Finset.sum_filter_add_sum_filter_not s (fun x => x % 3 ≠ 0) id).symm
    rw [hsplit, Nat.add_mod]
    have hzero : (s.filter (fun x => x % 3 = 0)).sum id % 3 = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      apply Finset.dvd_sum
      intro x hx
      exact Nat.dvd_of_mod_eq_zero (Finset.mem_filter.1 hx).2
    rw [hzero, add_zero, Nat.mod_mod]
  have hpow4_mod : ∀ k, (4 ^ k) % 3 = 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih => rw [pow_succ', Nat.mul_mod, ih]
  rw [hsum] at hsum_mod
  by_cases hs₀_e : s₀ = ∅
  · rw [hs₀_e, Finset.sum_empty] at hsum_mod; omega
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hs₀_e
    have hs₀_eq : s₀ = {x} := finset_eq_singleton_of_card_le_one hs₀_card hx
    obtain ⟨k, rfl⟩ := hs₀_pow4 x hx
    rw [hs₀_eq, Finset.sum_singleton, id_eq, hpow4_mod k] at hsum_mod
    omega

lemma infinite_primes_mod_three_eq_two :
    {r : ℕ | r.Prime ∧ r % 3 = 2}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  let M : ℕ := 6 * Nat.factorial N - 1
  have hNpos : 1 ≤ Nat.factorial N := Nat.factorial_pos N
  have hM_ge : 5 ≤ M := by dsimp [M]; omega
  have hM_ne : M ≠ 0 := by have := hM_ge; omega
  have hM_add : M + 1 = 3 * (2 * Nat.factorial N) := by dsimp [M]; omega
  have hM_mod : M % 3 = 2 := by omega
  have hnot_all_one : ¬ (∀ q ∈ M.primeFactors, q % 3 = 1) := by
    intro hall
    have hprod_eq : ∏ q ∈ M.primeFactors, q ^ M.factorization q = M :=
      (Nat.prod_primeFactors_pow_factorization hM_ne).symm
    have hmod_one : (∏ q ∈ M.primeFactors, q ^ M.factorization q) % 3 = 1 := by
      rw [Finset.prod_nat_mod]
      have h1 : ∀ q ∈ M.primeFactors, (q ^ M.factorization q) % 3 = 1 := by
        intro q hq
        rw [Nat.pow_mod, hall q hq, one_pow]
        norm_num
      rw [Finset.prod_eq_one h1]
      norm_num
    rw [hprod_eq, hM_mod] at hmod_one
    omega
  push Not at hnot_all_one
  obtain ⟨q, hq_mem, hq_ne1⟩ := hnot_all_one
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd : q ∣ M := Nat.dvd_of_mem_primeFactors hq_mem
  have hq_ne3 : q ≠ 3 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hq_dvd
    omega
  have hq_mod2 : q % 3 = 2 := by
    have hq_mod0 : q % 3 ≠ 0 := by
      intro h0
      have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
      exact hq_ne3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq_prime).1 h3q).symm
    omega
  have hq_gt : N < q := by
    by_contra hle
    have hq_le : q ≤ N := by omega
    have hq_fac : q ∣ Nat.factorial N := (Nat.Prime.dvd_factorial hq_prime).2 hq_le
    have hq_6fac : q ∣ 6 * Nat.factorial N := dvd_mul_of_dvd_right hq_fac 6
    have hq_1 : q ∣ 1 := by
      have := Nat.dvd_sub hq_6fac hq_dvd
      have hsub : 6 * Nat.factorial N - M = 1 := by dsimp [M]; omega
      rwa [hsub] at this
    exact hq_prime.ne_one (Nat.dvd_one.1 hq_1)
  exact ⟨q, ⟨hq_prime, hq_mod2⟩, hq_gt⟩

theorem erdos_1110_case_4_3 :
    ∃ A : Set ℕ, A.Infinite ∧ A.Pairwise Nat.Coprime ∧ ∀ n ∈ A, ¬ Representable 4 3 n := by
  refine ⟨{r : ℕ | r.Prime ∧ r % 3 = 2}, infinite_primes_mod_three_eq_two, ?_, ?_⟩
  · intro x hx y hy hne
    exact (Nat.coprime_primes hx.1 hy.1).2 hne
  · intro n hn
    exact not_representable_4_3_of_mod_three_eq_two hn.2

lemma two_pow_mod_seven (l : ℕ) : (2 ^ l) % 7 = 1 ∨ (2 ^ l) % 7 = 2 ∨ (2 ^ l) % 7 = 4 := by
  induction l with
  | zero => left; norm_num
  | succ l ih =>
    rw [pow_succ', Nat.mul_mod]
    rcases ih with h | h | h <;> simp [h]

lemma not_representable_7_2_of_mod_seven {n : ℕ}
    (hn : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) : ¬ Representable 7 2 n := by
  rintro ⟨s, hs, hant, hsum⟩
  let s₀ := s.filter (fun x => x % 7 ≠ 0)
  have hs₀_pow2 : ∀ x ∈ s₀, ∃ l, x = 2 ^ l := by
    intro x hx
    have hx_mem := (Finset.mem_filter.1 hx).1
    have hx_mod := (Finset.mem_filter.1 hx).2
    obtain ⟨k, l, hx_eq⟩ := hs hx_mem
    have hk0 : k = 0 := by
      by_contra hk
      have h7 : 7 ∣ 7 ^ k := dvd_pow_self 7 hk
      have hx7 : 7 ∣ x := hx_eq ▸ dvd_mul_of_dvd_left h7 (2 ^ l)
      exact hx_mod (Nat.mod_eq_zero_of_dvd hx7)
    exact ⟨l, by rw [hx_eq, hk0, pow_zero, one_mul]⟩
  have hs₀_card : s₀.card ≤ 1 := by
    refine Finset.card_le_one.2 fun a ha b hb => by_contra fun hab => ?_
    obtain ⟨l₁, rfl⟩ := hs₀_pow2 a ha
    obtain ⟨l₂, rfl⟩ := hs₀_pow2 b hb
    have ha_s := (Finset.mem_filter.1 ha).1
    have hb_s := (Finset.mem_filter.1 hb).1
    rcases le_total l₁ l₂ with hle | hle
    · exact hant ha_s hb_s hab (Nat.pow_dvd_pow 2 hle)
    · exact hant hb_s ha_s (Ne.symm hab) (Nat.pow_dvd_pow 2 hle)
  have hsum_mod : s.sum id % 7 = s₀.sum id % 7 := by
    have hsplit : s.sum id = s₀.sum id + (s.filter (fun x => x % 7 = 0)).sum id := by
      simpa [s₀] using (Finset.sum_filter_add_sum_filter_not s (fun x => x % 7 ≠ 0) id).symm
    rw [hsplit, Nat.add_mod]
    have hzero : (s.filter (fun x => x % 7 = 0)).sum id % 7 = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      apply Finset.dvd_sum
      intro x hx
      exact Nat.dvd_of_mod_eq_zero (Finset.mem_filter.1 hx).2
    rw [hzero, add_zero, Nat.mod_mod]
  rw [hsum] at hsum_mod
  by_cases hs₀_e : s₀ = ∅
  · rw [hs₀_e, Finset.sum_empty] at hsum_mod
    rcases hn with h | h | h <;> omega
  · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.2 hs₀_e
    have hs₀_eq : s₀ = {x} := finset_eq_singleton_of_card_le_one hs₀_card hx
    obtain ⟨l, rfl⟩ := hs₀_pow2 x hx
    rw [hs₀_eq, Finset.sum_singleton, id_eq] at hsum_mod
    rcases two_pow_mod_seven l with h | h | h <;> rcases hn with hn' | hn' | hn' <;> omega

lemma infinite_primes_mod_seven_nqr :
    {r : ℕ | r.Prime ∧ (r % 7 = 3 ∨ r % 7 = 5 ∨ r % 7 = 6)}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  let M : ℕ := 7 * Nat.factorial N - 1
  have hNpos : 1 ≤ Nat.factorial N := Nat.factorial_pos N
  have hM_ge : 6 ≤ M := by dsimp [M]; omega
  have hM_ne : M ≠ 0 := by have := hM_ge; omega
  have hM_add : M + 1 = 7 * Nat.factorial N := by dsimp [M]; omega
  have hM_mod : M % 7 = 6 := by omega
  have hnot_all_qr : ¬ (∀ q ∈ M.primeFactors, q % 7 = 1 ∨ q % 7 = 2 ∨ q % 7 = 4) := by
    intro hall
    have hprod_eq : ∏ q ∈ M.primeFactors, q ^ M.factorization q = M :=
      (Nat.prod_primeFactors_pow_factorization hM_ne).symm
    have hpow_qr : ∀ q ∈ M.primeFactors,
        (q ^ M.factorization q) % 7 = 1 ∨ (q ^ M.factorization q) % 7 = 2 ∨
          (q ^ M.factorization q) % 7 = 4 := by
      intro q hq
      have hq_qr := hall q hq
      induction (M.factorization q) with
      | zero => left; norm_num
      | succ e ih =>
        rw [pow_succ', Nat.mul_mod]
        rcases ih with h1 | h1 | h1 <;> rcases hq_qr with h2 | h2 | h2 <;> simp [h1, h2]
    have hprod_qr : ∀ (T : Finset ℕ),
        (∀ q ∈ T, (q ^ M.factorization q) % 7 = 1 ∨ (q ^ M.factorization q) % 7 = 2 ∨
          (q ^ M.factorization q) % 7 = 4) →
        (∏ q ∈ T, q ^ M.factorization q) % 7 = 1 ∨
          (∏ q ∈ T, q ^ M.factorization q) % 7 = 2 ∨
          (∏ q ∈ T, q ^ M.factorization q) % 7 = 4 := by
      classical
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; left; norm_num
      | insert a T ha ih =>
        intro hT
        rw [Finset.prod_insert ha, Nat.mul_mod]
        have ha_qr := hT a (Finset.mem_insert_self a T)
        have hT_qr := ih (fun q hq => hT q (Finset.mem_insert_of_mem hq))
        rcases ha_qr with h1 | h1 | h1 <;> rcases hT_qr with h2 | h2 | h2 <;> simp [h1, h2]
    have hM_qr := hprod_qr M.primeFactors hpow_qr
    rw [hprod_eq, hM_mod] at hM_qr
    omega
  push Not at hnot_all_qr
  obtain ⟨q, hq_mem, hq_nqr⟩ := hnot_all_qr
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hq_dvd : q ∣ M := Nat.dvd_of_mem_primeFactors hq_mem
  have hq_ne7 : q ≠ 7 := by
    rintro rfl
    have := Nat.mod_eq_zero_of_dvd hq_dvd
    omega
  have hq_mod0 : q % 7 ≠ 0 := by
    intro h0
    have h7q : 7 ∣ q := Nat.dvd_of_mod_eq_zero h0
    exact hq_ne7 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hq_prime).1 h7q).symm
  have hq_mod : q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6 := by omega
  have hq_gt : N < q := by
    by_contra hle
    have hq_fac : q ∣ Nat.factorial N := (Nat.Prime.dvd_factorial hq_prime).2 (by omega)
    have hq_7fac : q ∣ 7 * Nat.factorial N := dvd_mul_of_dvd_right hq_fac 7
    have hq_1 : q ∣ 1 := by
      have := Nat.dvd_sub hq_7fac hq_dvd
      have hsub : 7 * Nat.factorial N - M = 1 := by dsimp [M]; omega
      rwa [hsub] at this
    exact hq_prime.ne_one (Nat.dvd_one.1 hq_1)
  exact ⟨q, ⟨hq_prime, hq_mod⟩, hq_gt⟩

theorem erdos_1110_case_7_2 :
    ∃ A : Set ℕ, A.Infinite ∧ A.Pairwise Nat.Coprime ∧ ∀ n ∈ A, ¬ Representable 7 2 n := by
  refine ⟨{r : ℕ | r.Prime ∧ (r % 7 = 3 ∨ r % 7 = 5 ∨ r % 7 = 6)},
    infinite_primes_mod_seven_nqr, ?_, ?_⟩
  · intro x hx y hy hne
    exact (Nat.coprime_primes hx.1 hy.1).2 hne
  · intro n hn
    exact not_representable_7_2_of_mod_seven hn.2

/-! ## Section 4: Pascal-Triangle Antichain Bound and Binomial Exponent Bounds -/

def coordLe (u v : ℕ × ℕ) : Prop := u.1 ≤ v.1 ∧ u.2 ≤ v.2

open Classical in
noncomputable def gridAntichains (K L : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  (Finset.range K ×ˢ Finset.range L).powerset.filter fun A => IsAntichain coordLe (A : Set (ℕ × ℕ))

open Classical in
lemma card_gridAntichains_le_choose :
    ∀ s K L : ℕ, K + L = s → (gridAntichains K L).card ≤ (K + L).choose K := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro K L hKL
    cases K with
    | zero =>
      have hsub : gridAntichains 0 L ⊆ {∅} := by
        intro A hA
        simp only [gridAntichains, Finset.mem_filter, Finset.mem_powerset] at hA
        rw [Finset.mem_singleton]
        ext ⟨a, b⟩
        simp only [Finset.notMem_empty, iff_false]
        intro hab
        have hmem := hA.1 hab
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmem
        omega
      calc (gridAntichains 0 L).card ≤ ({∅} : Finset (Finset (ℕ × ℕ))).card :=
            Finset.card_le_card hsub
        _ = (0 + L).choose 0 := by simp
    | succ K =>
      cases L with
      | zero =>
        have hsub : gridAntichains (K + 1) 0 ⊆ {∅} := by
          intro A hA
          simp only [gridAntichains, Finset.mem_filter, Finset.mem_powerset] at hA
          rw [Finset.mem_singleton]
          ext ⟨a, b⟩
          simp only [Finset.notMem_empty, iff_false]
          intro hab
          have hmem := hA.1 hab
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmem
          omega
        calc (gridAntichains (K + 1) 0).card ≤ ({∅} : Finset (Finset (ℕ × ℕ))).card :=
              Finset.card_le_card hsub
          _ = (K + 1 + 0).choose (K + 1) := by simp
      | succ L =>
        let G := gridAntichains (K + 1) (L + 1)
        let S₁ := G.filter fun A : Finset (ℕ × ℕ) => ∀ x ∈ A, x.1 < K
        let S₂ := G.filter fun A : Finset (ℕ × ℕ) => ¬ (∀ x ∈ A, x.1 < K)
        have hsplit : G.card = S₁.card + S₂.card :=
          (Finset.card_filter_add_card_filter_not (s := G)
            (fun A : Finset (ℕ × ℕ) => ∀ x ∈ A, x.1 < K)).symm
        have hS₁_sub : S₁ ⊆ gridAntichains K (L + 1) := by
          intro A hA
          rw [Finset.mem_filter] at hA
          rcases hA with ⟨hAG, hlt⟩
          simp only [G, gridAntichains, Finset.mem_filter, Finset.mem_powerset] at hAG ⊢
          refine ⟨fun x hx => ?_, hAG.2⟩
          have hx_prod := Finset.mem_product.1 (hAG.1 hx)
          exact Finset.mem_product.2 ⟨Finset.mem_range.2 (hlt x hx), hx_prod.2⟩
        have hS₁_card : S₁.card ≤ (K + (L + 1)).choose K :=
          (Finset.card_le_card hS₁_sub).trans (ih (K + (L + 1)) (by omega) K (L + 1) rfl)
        let shiftDown : Finset (ℕ × ℕ) → Finset (ℕ × ℕ) :=
          fun A => (A.erase (K, 0)).image fun y => (y.1, y.2 - 1)
        have hS₂_pos : ∀ A ∈ S₂, ∀ x ∈ A.erase (K, 0), 1 ≤ x.2 := by
          intro A hA x hx
          rcases Finset.mem_filter.1 hA with ⟨hAG, hnot⟩
          push Not at hnot
          obtain ⟨z, hzA, hz_ge⟩ := hnot
          simp only [G, gridAntichains, Finset.mem_filter, Finset.mem_powerset] at hAG
          have hz_mem := Finset.mem_product.1 (hAG.1 hzA)
          have hz1 : z.1 = K := by have := Finset.mem_range.1 hz_mem.1; omega
          rcases Finset.mem_erase.1 hx with ⟨hx_ne, hxA⟩
          have hx_mem := Finset.mem_product.1 (hAG.1 hxA)
          have hx1 : x.1 ≤ K := by have := Finset.mem_range.1 hx_mem.1; omega
          by_contra hx2
          have hx2_eq : x.2 = 0 := by omega
          have hx_lt : x.1 < K := by
            by_contra hxk
            have : x = (K, 0) := Prod.ext (by omega) hx2_eq
            exact hx_ne this
          have hxz_ne : x ≠ z := fun h => by rw [h] at hx_lt; omega
          exact hAG.2 hxA hzA hxz_ne ⟨by omega, by omega⟩
        have hS₂_map : ∀ A ∈ S₂, shiftDown A ∈ gridAntichains (K + 1) L := by
          intro A hA
          rcases Finset.mem_filter.1 hA with ⟨hAG, hnot⟩
          have hpos := hS₂_pos A hA
          simp only [G, gridAntichains, Finset.mem_filter, Finset.mem_powerset] at hAG ⊢
          refine ⟨?_, ?_⟩
          · intro u hu
            rcases Finset.mem_image.1 hu with ⟨y, hy, rfl⟩
            have hy_mem := Finset.mem_product.1 (hAG.1 (Finset.mem_erase.1 hy).2)
            have hy2_pos := hpos y hy
            have hy2_lt := Finset.mem_range.1 hy_mem.2
            exact Finset.mem_product.2 ⟨hy_mem.1, Finset.mem_range.2 (by omega)⟩
          · intro u hu v hv huv_ne huv_le
            rcases Finset.mem_image.1 hu with ⟨y₁, hy₁, rfl⟩
            rcases Finset.mem_image.1 hv with ⟨y₂, hy₂, rfl⟩
            have hy₁_pos := hpos y₁ hy₁
            have hy₂_pos := hpos y₂ hy₂
            have hy₁₂_ne : y₁ ≠ y₂ := fun h => huv_ne (by rw [h])
            have hy₁₂_le : coordLe y₁ y₂ := ⟨huv_le.1, by have := huv_le.2; omega⟩
            exact hAG.2 (Finset.mem_erase.1 hy₁).2 (Finset.mem_erase.1 hy₂).2 hy₁₂_ne hy₁₂_le
        have hK0_iff : ∀ A ∈ S₂, ((K, 0) ∈ A ↔ ¬ ∃ u ∈ shiftDown A, u.1 = K) := by
          intro A hA
          rcases Finset.mem_filter.1 hA with ⟨hAG, hnot⟩
          simp only [G, gridAntichains, Finset.mem_filter, Finset.mem_powerset] at hAG
          constructor
          · rintro hK0 ⟨u, hu, hu1⟩
            rcases Finset.mem_image.1 hu with ⟨y, hy, rfl⟩
            rcases Finset.mem_erase.1 hy with ⟨hy_ne, hyA⟩
            exact hAG.2 hK0 hyA (Ne.symm hy_ne) ⟨by simpa using hu1.ge, Nat.zero_le _⟩
          · intro hno
            by_contra hnotK0
            push Not at hnot
            obtain ⟨z, hzA, hz_ge⟩ := hnot
            have hz_mem := Finset.mem_product.1 (hAG.1 hzA)
            have hz1 : z.1 = K := by have := Finset.mem_range.1 hz_mem.1; omega
            have hz_ne : z ≠ (K, 0) := fun h => hnotK0 (h ▸ hzA)
            exact hno ⟨(z.1, z.2 - 1),
              Finset.mem_image.2 ⟨z, Finset.mem_erase.2 ⟨hz_ne, hzA⟩, rfl⟩, hz1⟩
        have hS₂_inj : Set.InjOn shiftDown (S₂ : Set (Finset (ℕ × ℕ))) := by
          intro A hA B hB hAB
          have hposA := hS₂_pos A hA
          have hposB := hS₂_pos B hB
          have hmemK0 : (K, 0) ∈ A ↔ (K, 0) ∈ B := by
            rw [hK0_iff A hA, hK0_iff B hB, hAB]
          have herase : A.erase (K, 0) = B.erase (K, 0) := by
            have recover : ∀ X ∈ S₂,
                X.erase (K, 0) = (shiftDown X).image fun u => (u.1, u.2 + 1) := by
              intro X hX
              have hposX := hS₂_pos X hX
              ext ⟨a, b⟩
              simp only [shiftDown, Finset.mem_image]
              constructor
              · intro hab
                refine ⟨(a, b - 1), ⟨(a, b), hab, rfl⟩, ?_⟩
                ext <;> simp only
                have hb1 := hposX (a, b) hab
                omega
              · rintro ⟨u, ⟨y, hy, rfl⟩, heq⟩
                have hy1 := hposX y hy
                have ha_eq : y.1 = a := congrArg Prod.fst heq
                have hb_eq : y.2 - 1 + 1 = b := congrArg Prod.snd heq
                have hy_eq : y = (a, b) := Prod.ext ha_eq (by omega)
                exact hy_eq ▸ hy
            rw [recover A hA, recover B hB, hAB]
          ext z
          by_cases hz : z = (K, 0)
          · subst hz; exact hmemK0
          · have h1 := Finset.ext_iff.1 herase z
            simpa [Finset.mem_erase, hz] using h1
        have hS₂_card : S₂.card ≤ ((K + 1) + L).choose (K + 1) := by
          calc S₂.card
              = (S₂.image shiftDown).card := (Finset.card_image_of_injOn hS₂_inj).symm
            _ ≤ (gridAntichains (K + 1) L).card := by
              apply Finset.card_le_card
              intro U hU
              rcases Finset.mem_image.1 hU with ⟨A, hA, rfl⟩
              exact hS₂_map A hA
            _ ≤ ((K + 1) + L).choose (K + 1) :=
              ih ((K + 1) + L) (by omega) (K + 1) L rfl
        have hchoose : (K + (L + 1)).choose K + ((K + 1) + L).choose (K + 1) =
            ((K + 1) + (L + 1)).choose (K + 1) := by
          have h1 := Nat.choose_succ_succ (K + L + 1) K
          have hk1 : K + (L + 1) = K + L + 1 := by ring
          have hk2 : (K + 1) + L = K + L + 1 := by ring
          have hk3 : (K + 1) + (L + 1) = (K + L + 1).succ := by omega
          rw [hk1, hk2, hk3]
          exact h1.symm
        calc (gridAntichains (K + 1) (L + 1)).card
            = S₁.card + S₂.card := hsplit
          _ ≤ (K + (L + 1)).choose K + ((K + 1) + L).choose (K + 1) :=
            Nat.add_le_add hS₁_card hS₂_card
          _ = ((K + 1) + (L + 1)).choose (K + 1) := hchoose

open Classical in
lemma card_representable_le_choose {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hcop : Nat.Coprime p q)
    {N : ℕ} (_hN : 1 ≤ N) :
    ((Finset.Icc 1 N).filter (Representable p q)).card ≤
      ((Nat.log p N + 1) + (Nat.log q N + 1)).choose (Nat.log p N + 1) := by
  let K := Nat.log p N + 1
  let L := Nat.log q N + 1
  let decode : Finset (ℕ × ℕ) → ℕ := fun A => ∑ u ∈ A, p ^ u.1 * q ^ u.2
  have hsub : (Finset.Icc 1 N).filter (Representable p q) ⊆
      (gridAntichains K L).image decode := by
    intro n hn
    rcases Finset.mem_filter.1 hn with ⟨hn_Icc, ⟨s, hs, hant, hsum⟩⟩
    have hn_le : n ≤ N := (Finset.mem_Icc.1 hn_Icc).2
    have hex_kl : ∀ x ∈ s, ∃ kl : ℕ × ℕ, x = p ^ kl.1 * q ^ kl.2 ∧ kl.1 < K ∧ kl.2 < L := by
      intro x hx
      obtain ⟨k, l, hx_eq⟩ := hs hx
      have hx_le_n : x ≤ n := by
        rw [← hsum]
        exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
      have hx_le_N : x ≤ N := hx_le_n.trans hn_le
      have hpk_le : p ^ k ≤ N := by
        have hql : 1 ≤ q ^ l := Nat.one_le_pow l q (by omega)
        calc p ^ k = p ^ k * 1 := (mul_one _).symm
          _ ≤ p ^ k * q ^ l := Nat.mul_le_mul_left _ hql
          _ = x := hx_eq.symm
          _ ≤ N := hx_le_N
      have hql_le : q ^ l ≤ N := by
        have hpk : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
        calc q ^ l = 1 * q ^ l := (one_mul _).symm
          _ ≤ p ^ k * q ^ l := Nat.mul_le_mul_right _ hpk
          _ = x := hx_eq.symm
          _ ≤ N := hx_le_N
      have hk_lt : k < K := by
        have : k ≤ Nat.log p N := Nat.le_log_of_pow_le hp hpk_le
        dsimp [K]; omega
      have hl_lt : l < L := by
        have : l ≤ Nat.log q N := Nat.le_log_of_pow_le hq hql_le
        dsimp [L]; omega
      exact ⟨(k, l), hx_eq, hk_lt, hl_lt⟩
    let kl : ℕ → ℕ × ℕ := fun x =>
      if h : x ∈ s then Classical.choose (hex_kl x h) else (0, 0)
    have hkl_spec : ∀ x ∈ s, x = p ^ (kl x).1 * q ^ (kl x).2 ∧ (kl x).1 < K ∧ (kl x).2 < L := by
      intro x hx
      dsimp [kl]
      simp only [hx, ↓reduceDIte]
      exact Classical.choose_spec (hex_kl x hx)
    have hkl_inj : Set.InjOn kl (s : Set ℕ) := by
      intro x₁ hx₁ x₂ hx₂ heq
      rw [(hkl_spec x₁ hx₁).1, (hkl_spec x₂ hx₂).1, heq]
    let A := s.image kl
    have hA_grid : A ∈ gridAntichains K L := by
      rw [gridAntichains, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_⟩
      · intro u hu
        rcases Finset.mem_image.1 hu with ⟨x, hx, rfl⟩
        have hsx := hkl_spec x hx
        exact Finset.mem_product.2 ⟨Finset.mem_range.2 hsx.2.1, Finset.mem_range.2 hsx.2.2⟩
      · intro u hu v hv huv_ne huv_le
        rcases Finset.mem_image.1 hu with ⟨x₁, hx₁, rfl⟩
        rcases Finset.mem_image.1 hv with ⟨x₂, hx₂, rfl⟩
        have hx_ne : x₁ ≠ x₂ := fun h => huv_ne (by rw [h])
        have hdvd : x₁ ∣ x₂ := by
          rw [(hkl_spec x₁ hx₁).1, (hkl_spec x₂ hx₂).1]
          exact (pow_mul_pow_dvd_iff hp hq hcop _ _ _ _).2 huv_le
        exact hant hx₁ hx₂ hx_ne hdvd
    have hdecode : decode A = n := by
      dsimp [decode, A]
      rw [Finset.sum_image (fun a ha b hb h => hkl_inj ha hb h)]
      calc ∑ x ∈ s, p ^ (kl x).1 * q ^ (kl x).2
          = ∑ x ∈ s, id x := Finset.sum_congr rfl fun x hx => (hkl_spec x hx).1.symm
        _ = n := hsum
    exact Finset.mem_image.2 ⟨A, hA_grid, hdecode⟩
  calc ((Finset.Icc 1 N).filter (Representable p q)).card
      ≤ ((gridAntichains K L).image decode).card := Finset.card_le_card hsub
    _ ≤ (gridAntichains K L).card := Finset.card_image_le
    _ ≤ (K + L).choose K := card_gridAntichains_le_choose (K + L) K L rfl

lemma choose_mul_pow_le_add_pow (K L u v : ℕ) :
    (K + L).choose K * u ^ K * v ^ L ≤ (u + v) ^ (K + L) := by
  rw [add_pow]
  have hmem : K ∈ Finset.range (K + L + 1) := Finset.mem_range.2 (by omega)
  have hsingle := Finset.single_le_sum (f := fun m => u ^ m * v ^ (K + L - m) * (K + L).choose m)
    (fun _ _ => Nat.zero_le _) hmem
  simpa [Nat.add_sub_cancel_left, mul_assoc, mul_left_comm, mul_comm] using hsingle

lemma choose_pow_le_of_thresholds {p q K L D a b u v : ℕ}
    (hu : 0 < u) (hv : 0 < v)
    (hp_th : (u + v) ^ D ≤ u ^ D * p ^ a)
    (hq_th : (u + v) ^ D ≤ v ^ D * q ^ b) :
    ((K + L).choose K) ^ D ≤ (p ^ K) ^ a * (q ^ L) ^ b := by
  have h1 : (K + L).choose K * u ^ K * v ^ L ≤ (u + v) ^ (K + L) :=
    choose_mul_pow_le_add_pow K L u v
  have h2 : ((K + L).choose K) ^ D * (u ^ D) ^ K * (v ^ D) ^ L ≤
      ((u + v) ^ D) ^ K * ((u + v) ^ D) ^ L := by
    have hp1 := Nat.pow_le_pow_left h1 D
    have hL : ((K + L).choose K * u ^ K * v ^ L) ^ D =
        ((K + L).choose K) ^ D * (u ^ D) ^ K * (v ^ D) ^ L := by
      simp only [mul_pow, ← pow_mul, mul_comm K D, mul_comm L D]
    have hR : ((u + v) ^ (K + L)) ^ D = ((u + v) ^ D) ^ K * ((u + v) ^ D) ^ L := by
      rw [← pow_mul, mul_comm (K + L) D, pow_mul, pow_add]
    rwa [hL, hR] at hp1
  have h3 : ((u + v) ^ D) ^ K * ((u + v) ^ D) ^ L ≤
      (u ^ D * p ^ a) ^ K * (v ^ D * q ^ b) ^ L :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hp_th K) (Nat.pow_le_pow_left hq_th L)
  have h4 : (u ^ D * p ^ a) ^ K * (v ^ D * q ^ b) ^ L =
      (p ^ K) ^ a * (q ^ L) ^ b * ((u ^ D) ^ K * (v ^ D) ^ L) := by
    simp only [mul_pow, ← pow_mul]
    rw [mul_comm a K, mul_comm b L]
    ring
  have h5 : ((K + L).choose K) ^ D * ((u ^ D) ^ K * (v ^ D) ^ L) ≤
      (p ^ K) ^ a * (q ^ L) ^ b * ((u ^ D) ^ K * (v ^ D) ^ L) := by
    calc ((K + L).choose K) ^ D * ((u ^ D) ^ K * (v ^ D) ^ L)
        = ((K + L).choose K) ^ D * (u ^ D) ^ K * (v ^ D) ^ L := by ring
      _ ≤ ((u + v) ^ D) ^ K * ((u + v) ^ D) ^ L := h2
      _ ≤ (u ^ D * p ^ a) ^ K * (v ^ D * q ^ b) ^ L := h3
      _ = (p ^ K) ^ a * (q ^ L) ^ b * ((u ^ D) ^ K * (v ^ D) ^ L) := h4
  have hpos : 0 < (u ^ D) ^ K * (v ^ D) ^ L := by positivity
  exact Nat.le_of_mul_le_mul_right h5 hpos

open Classical in
lemma repCount_pow_le_of_thresholds {p q D a b u v : ℕ}
    (hp : 1 < p) (hq : 1 < q) (hcop : Nat.Coprime p q)
    (hu : 0 < u) (hv : 0 < v) (hab : a + b = D - 1)
    (hp_th : (u + v) ^ D ≤ u ^ D * p ^ a)
    (hq_th : (u + v) ^ D ≤ v ^ D * q ^ b) :
    ∀ N : ℕ, 1 ≤ N →
      ((Finset.Icc 1 N).filter (Representable p q)).card ^ D ≤
        (p ^ a * q ^ b) * N ^ (D - 1) := by
  intro N hN
  let K := Nat.log p N + 1
  let L := Nat.log q N + 1
  have hcard : ((Finset.Icc 1 N).filter (Representable p q)).card ≤ (K + L).choose K :=
    card_representable_le_choose hp hq hcop hN
  have hpK : p ^ K ≤ p * N := by
    have hlog : p ^ Nat.log p N ≤ N := Nat.pow_log_le_self p (by omega)
    calc p ^ K = p * p ^ Nat.log p N := by dsimp [K]; rw [pow_succ']
      _ ≤ p * N := Nat.mul_le_mul_left p hlog
  have hqL : q ^ L ≤ q * N := by
    have hlog : q ^ Nat.log q N ≤ N := Nat.pow_log_le_self q (by omega)
    calc q ^ L = q * q ^ Nat.log q N := by dsimp [L]; rw [pow_succ']
      _ ≤ q * N := Nat.mul_le_mul_left q hlog
  calc ((Finset.Icc 1 N).filter (Representable p q)).card ^ D
      ≤ ((K + L).choose K) ^ D := Nat.pow_le_pow_left hcard D
    _ ≤ (p ^ K) ^ a * (q ^ L) ^ b :=
      choose_pow_le_of_thresholds hu hv hp_th hq_th
    _ ≤ (p * N) ^ a * (q * N) ^ b :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hpK a) (Nat.pow_le_pow_left hqL b)
    _ = (p ^ a * q ^ b) * N ^ (a + b) := by
      rw [mul_pow, mul_pow, pow_add]; ring
    _ = (p ^ a * q ^ b) * N ^ (D - 1) := by rw [hab]

open Classical in
lemma repCount_pow_bound_three_regimes {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p)
    (hcop : Nat.Coprime p q)
    (hreg : (q = 2 ∧ 11 ≤ p) ∨ (q = 3 ∧ 7 ≤ p) ∨ (4 ≤ q ∧ 5 ≤ p)) :
    ∃ C D : ℕ, 1 ≤ D ∧ ∀ N : ℕ, 1 ≤ N →
      ((Finset.Icc 1 N).filter (Representable p q)).card ^ D ≤ C * N ^ (D - 1) := by
  have hp : 1 < p := by omega
  have hq1 : 1 < q := by omega
  rcases hreg with ⟨rfl, hp11⟩ | ⟨rfl, hp7⟩ | ⟨hq4, hp5⟩
  · refine ⟨p ^ 63 * 2 ^ 37, 101, by norm_num, ?_⟩
    apply repCount_pow_le_of_thresholds hp hq1 hcop (u := 13) (v := 45) (by norm_num) (by norm_num)
      (by norm_num)
    · have hbase : (13 + 45) ^ 101 ≤ 13 ^ 101 * 11 ^ 63 := by norm_num
      exact hbase.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp11 63))
    · norm_num
  · refine ⟨p ^ 8 * 3 ^ 6, 15, by norm_num, ?_⟩
    apply repCount_pow_le_of_thresholds hp hq1 hcop (u := 11) (v := 20) (by norm_num) (by norm_num)
      (by norm_num)
    · have hbase : (11 + 20) ^ 15 ≤ 11 ^ 15 * 7 ^ 8 := by norm_num
      exact hbase.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp7 8))
    · norm_num
  · refine ⟨p ^ 7 * q ^ 6, 14, by norm_num, ?_⟩
    apply repCount_pow_le_of_thresholds hp hq1 hcop (u := 17) (v := 21) (by norm_num) (by norm_num)
      (by norm_num)
    · have hbase : (17 + 21) ^ 14 ≤ 17 ^ 14 * 5 ^ 7 := by norm_num
      exact hbase.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp5 7))
    · have hbase : (17 + 21) ^ 14 ≤ 21 ^ 14 * 4 ^ 6 := by norm_num
      exact hbase.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq4 6))

/-! ## Section 5: Chebyshev Prime-Counting Lower Bound and Small-Entropy Closure -/

lemma four_pow_le_mul_centralBinom (m : ℕ) :
    4 ^ m ≤ (2 * m + 1) * (2 * m).choose m := by
  have hsum : ∑ i ∈ Finset.range (2 * m + 1), (2 * m).choose i = 2 ^ (2 * m) :=
    Nat.sum_range_choose (2 * m)
  have hle : ∑ i ∈ Finset.range (2 * m + 1), (2 * m).choose i ≤
      ∑ _i ∈ Finset.range (2 * m + 1), (2 * m).choose m :=
    Finset.sum_le_sum fun i _ => Nat.choose_le_centralBinom i m
  have hcard : ∑ _i ∈ Finset.range (2 * m + 1), (2 * m).choose m = (2 * m + 1) * (2 * m).choose m := by
    simp
  have h4 : (4 : ℕ) ^ m = 2 ^ (2 * m) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [h4, ← hsum]
  exact hle.trans_eq hcard

lemma centralBinom_le_pow_primeCounting (m : ℕ) (hm : 1 ≤ m) :
    (2 * m).choose m ≤ (2 * m) ^ ((Finset.Icc 1 (2 * m)).filter Nat.Prime).card := by
  have hpos : 0 < (2 * m).choose m := Nat.choose_pos (by omega)
  have hprod : (2 * m).choose m =
      ∏ r ∈ ((2 * m).choose m).primeFactors, r ^ (((2 * m).choose m).factorization r) :=
    Nat.prod_primeFactors_pow_factorization hpos.ne'
  have hsub : ((2 * m).choose m).primeFactors ⊆ (Finset.Icc 1 (2 * m)).filter Nat.Prime := by
    intro r hr
    have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
    have hr_dvd_c : r ∣ (2 * m).choose m := Nat.dvd_of_mem_primeFactors hr
    have hr_dvd_fac : r ∣ Nat.factorial (2 * m) := by
      have hmul : (2 * m).choose m ∣ Nat.factorial (2 * m) :=
        ⟨Nat.factorial m * Nat.factorial (2 * m - m), by
          rw [← mul_assoc]
          exact (Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ 2 * m)).symm⟩
      exact hr_dvd_c.trans hmul
    have hr_le : r ≤ 2 * m := (Nat.Prime.dvd_factorial hr_prime).1 hr_dvd_fac
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hr_prime.pos, hr_le⟩, hr_prime⟩
  have hterm : ∀ r ∈ ((2 * m).choose m).primeFactors,
      r ^ (((2 * m).choose m).factorization r) ≤ 2 * m := by
    intro r _
    exact Nat.pow_factorization_choose_le (by omega)
  calc (2 * m).choose m
      = ∏ r ∈ ((2 * m).choose m).primeFactors, r ^ (((2 * m).choose m).factorization r) := hprod
    _ ≤ ∏ _r ∈ ((2 * m).choose m).primeFactors, (2 * m) := Finset.prod_le_prod hterm
    _ = (2 * m) ^ ((2 * m).choose m).primeFactors.card := Finset.prod_const _
    _ ≤ (2 * m) ^ ((Finset.Icc 1 (2 * m)).filter Nat.Prime).card :=
      Nat.pow_le_pow_right (by omega) (Finset.card_le_card hsub)

lemma two_mul_add_one_lt_pow {v : ℕ} (hv : 3 ≤ v) : 2 * v + 1 < 2 ^ v := by
  induction v with
  | zero => omega
  | succ v ih =>
    rcases eq_or_lt_of_le hv with h | h
    · have hv2 : v = 2 := by omega
      subst hv2; norm_num
    · have ih' := ih (by omega)
      rw [pow_succ']
      omega

lemma exists_two_pow_gt_linear (a b : ℕ) : ∃ u : ℕ, a * u + b < 2 ^ u := by
  let v := a + b + 3
  have hv_eq : v = a + b + 3 := rfl
  have hv : 3 ≤ v := by omega
  have h1 : 2 * v + 1 < 2 ^ v := two_mul_add_one_lt_pow hv
  have h2 : v < 2 ^ v := lt_pow_self_of_one_lt (by norm_num) v
  refine ⟨2 * v, ?_⟩
  have h3 : (v + 1) * (2 * v + 2) ≤ (2 ^ v) * (2 ^ v) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h4 : a * (2 * v) + b < (v + 1) * (2 * v + 2) := by
    rw [hv_eq]
    nlinarith
  calc a * (2 * v) + b < (v + 1) * (2 * v + 2) := h4
    _ ≤ 2 ^ v * 2 ^ v := h3
    _ = (2 ^ v) ^ 2 := by ring
    _ = 2 ^ (v * 2) := (pow_mul 2 v 2).symm
    _ = 2 ^ (2 * v) := by rw [mul_comm v 2]

open Classical in
lemma erdos_1110_of_small_entropy {p q : ℕ}
    (hbound : ∃ C D : ℕ, 1 ≤ D ∧ ∀ N : ℕ, 1 ≤ N →
      ((Finset.Icc 1 N).filter (Representable p q)).card ^ D ≤ C * N ^ (D - 1)) :
    ∃ A : Set ℕ, A.Infinite ∧ A.Pairwise Nat.Coprime ∧ ∀ n ∈ A, ¬ Representable p q n := by
  obtain ⟨C, D, hD1, hboundN⟩ := hbound
  refine ⟨{r : ℕ | r.Prime ∧ ¬ Representable p q r}, ?_, ?_, fun _ hn => hn.2⟩
  · rw [Set.infinite_iff_exists_gt]
    intro B
    by_contra hno
    push Not at hno
    have hall : ∀ r : ℕ, r.Prime → B < r → Representable p q r := by
      intro r hr hBr
      by_contra hnrep
      exact (not_le_of_gt hBr) (hno r ⟨hr, hnrep⟩)
    let K₀ := C * 2 ^ (D - 1) + 1
    obtain ⟨u, hu⟩ := exists_two_pow_gt_linear (D * (B + K₀ + 2)) ((B + K₀) + 2)
    let m := 2 ^ (D * u)
    let N := 2 * m
    have hm1 : 1 ≤ m := Nat.one_le_pow _ 2 (by norm_num)
    have hN1 : 1 ≤ N := by dsimp [N]; omega
    have hN_pow : N = 2 ^ (D * u + 1) := by
      dsimp [N, m]; rw [pow_succ']
    have hrep_le : ((Finset.Icc 1 N).filter (Representable p q)).card ≤
        K₀ * 2 ^ ((D - 1) * u) := by
      have h1 := hboundN N hN1
      have hNpow_le : (2 ^ (D * u + 1)) ^ (D - 1) ≤ 2 ^ (D - 1) * (2 ^ ((D - 1) * u)) ^ D := by
        rw [← pow_mul, ← pow_mul, mul_comm ((D - 1) * u) D]
        have hadd : (D * u + 1) * (D - 1) = (D - 1) + D * ((D - 1) * u) := by ring
        rw [hadd, pow_add]
      have hK₀ : C * 2 ^ (D - 1) ≤ K₀ ^ D := by
        have h1K : C * 2 ^ (D - 1) ≤ K₀ := by dsimp [K₀]; omega
        exact h1K.trans (Nat.le_self_pow (by omega) K₀)
      have hpowD : ((Finset.Icc 1 N).filter (Representable p q)).card ^ D ≤
          (K₀ * 2 ^ ((D - 1) * u)) ^ D := by
        calc ((Finset.Icc 1 N).filter (Representable p q)).card ^ D
            ≤ C * N ^ (D - 1) := h1
          _ = C * (2 ^ (D * u + 1)) ^ (D - 1) := by rw [hN_pow]
          _ ≤ C * (2 ^ (D - 1) * (2 ^ ((D - 1) * u)) ^ D) :=
            Nat.mul_le_mul_left C hNpow_le
          _ = (C * 2 ^ (D - 1)) * (2 ^ ((D - 1) * u)) ^ D := by ring
          _ ≤ K₀ ^ D * (2 ^ ((D - 1) * u)) ^ D := Nat.mul_le_mul_right _ hK₀
          _ = (K₀ * 2 ^ ((D - 1) * u)) ^ D := (mul_pow _ _ _).symm
      exact (Nat.pow_le_pow_iff_left (by omega : D ≠ 0)).1 hpowD
    have hpi_sub : (Finset.Icc 1 N).filter Nat.Prime ⊆
        Finset.Icc 1 B ∪ (Finset.Icc 1 N).filter (Representable p q) := by
      intro r hr
      rcases Finset.mem_filter.1 hr with ⟨hr_Icc, hr_prime⟩
      rw [Finset.mem_union]
      by_cases hrB : r ≤ B
      · left
        exact Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hr_Icc).1, hrB⟩
      · right
        exact Finset.mem_filter.2 ⟨hr_Icc, hall r hr_prime (by omega)⟩
    have hpi_le : ((Finset.Icc 1 N).filter Nat.Prime).card ≤ B + K₀ * 2 ^ ((D - 1) * u) := by
      calc ((Finset.Icc 1 N).filter Nat.Prime).card
          ≤ (Finset.Icc 1 B ∪ (Finset.Icc 1 N).filter (Representable p q)).card :=
            Finset.card_le_card hpi_sub
        _ ≤ (Finset.Icc 1 B).card + ((Finset.Icc 1 N).filter (Representable p q)).card :=
          Finset.card_union_le _ _
        _ ≤ B + K₀ * 2 ^ ((D - 1) * u) := by
          rw [Nat.card_Icc]; omega
    have hcheb : 4 ^ m ≤ (N + 1) * N ^ ((Finset.Icc 1 N).filter Nat.Prime).card := by
      calc 4 ^ m ≤ (2 * m + 1) * (2 * m).choose m := four_pow_le_mul_centralBinom m
        _ ≤ (2 * m + 1) * (2 * m) ^ ((Finset.Icc 1 (2 * m)).filter Nat.Prime).card :=
          Nat.mul_le_mul_left _ (centralBinom_le_pow_primeCounting m hm1)
        _ = (N + 1) * N ^ ((Finset.Icc 1 N).filter Nat.Prime).card := rfl
    have hLHS : 4 ^ m = 2 ^ (2 ^ (D * u + 1)) := by
      dsimp [m]
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_succ']
    have hN1_le : N + 1 ≤ 2 ^ (D * u + 2) := by
      rw [hN_pow, pow_succ (2 : ℕ) (D * u + 1)]
      have : 1 ≤ 2 ^ (D * u + 1) := Nat.one_le_pow _ 2 (by norm_num)
      omega
    have hRHS : (N + 1) * N ^ ((Finset.Icc 1 N).filter Nat.Prime).card ≤
        2 ^ ((D * u + 2) + (D * u + 1) * (B + K₀ * 2 ^ ((D - 1) * u))) := by
      calc (N + 1) * N ^ ((Finset.Icc 1 N).filter Nat.Prime).card
          ≤ 2 ^ (D * u + 2) * (2 ^ (D * u + 1)) ^ (B + K₀ * 2 ^ ((D - 1) * u)) := by
            apply Nat.mul_le_mul hN1_le
            rw [← hN_pow]
            exact Nat.pow_le_pow_right hN1 hpi_le
        _ = 2 ^ ((D * u + 2) + (D * u + 1) * (B + K₀ * 2 ^ ((D - 1) * u))) := by
          rw [← pow_mul, ← pow_add]
    have hpow_le : 2 ^ (2 ^ (D * u + 1)) ≤
        2 ^ ((D * u + 2) + (D * u + 1) * (B + K₀ * 2 ^ ((D - 1) * u))) := by
      rw [← hLHS]; exact hcheb.trans hRHS
    have hexp_le : 2 ^ (D * u + 1) ≤
        (D * u + 2) + (D * u + 1) * (B + K₀ * 2 ^ ((D - 1) * u)) :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hpow_le
    have h2pow_factor : 2 ^ (D * u + 1) = 2 * 2 ^ u * 2 ^ ((D - 1) * u) := by
      have hDu : D * u + 1 = 1 + u + (D - 1) * u := by
        calc D * u + 1 = (1 + (D - 1)) * u + 1 := by congr 2; omega
          _ = 1 + u + (D - 1) * u := by ring
      rw [hDu, pow_add, pow_add, pow_one]
    have h1pow : 1 ≤ 2 ^ ((D - 1) * u) := Nat.one_le_pow _ 2 (by norm_num)
    have hrhs_bound : (D * u + 2) + (D * u + 1) * (B + K₀ * 2 ^ ((D - 1) * u)) ≤
        ((D * (B + K₀ + 2)) * u + ((B + K₀) + 2)) * 2 ^ ((D - 1) * u) := by
      calc (D * u + 2) + (D * u + 1) * (B + K₀ * 2 ^ ((D - 1) * u))
          ≤ (D * u + 2) * 2 ^ ((D - 1) * u) +
              (D * u + 1) * (B * 2 ^ ((D - 1) * u) + K₀ * 2 ^ ((D - 1) * u)) := by
            apply Nat.add_le_add
            · exact Nat.le_mul_of_pos_right _ h1pow
            · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ h1pow) _)
        _ = ((D * u + 2) + (D * u + 1) * (B + K₀)) * 2 ^ ((D - 1) * u) := by ring
        _ ≤ ((D * (B + K₀ + 2)) * u + ((B + K₀) + 2)) * 2 ^ ((D - 1) * u) := by
          apply Nat.mul_le_mul_right
          have hlin : (D * u + 2) + (D * u + 1) * (B + K₀) =
              (D * (B + K₀ + 1)) * u + ((B + K₀) + 2) := by ring
          rw [hlin]
          nlinarith
    have hfinal : 2 * 2 ^ u * 2 ^ ((D - 1) * u) ≤
        ((D * (B + K₀ + 2)) * u + ((B + K₀) + 2)) * 2 ^ ((D - 1) * u) := by
      rw [← h2pow_factor]; exact hexp_le.trans hrhs_bound
    have hcancel := Nat.le_of_mul_le_mul_right hfinal h1pow
    omega
  · intro x hx y hy hne
    exact (Nat.coprime_primes hx.1 hy.1).2 hne

/-! ## Section 6: Master Theorems -/

theorem erdos_1110_except_three_pairs (p q : ℕ) (hqp : q < p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q)
    (_h32 : ¬(p = 3 ∧ q = 2))
    (h52 : ¬(p = 5 ∧ q = 2))
    (h92 : ¬(p = 9 ∧ q = 2))
    (h53 : ¬(p = 5 ∧ q = 3)) :
    ∃ A : Set ℕ, A.Infinite ∧ A.Pairwise Nat.Coprime ∧
      ∀ n ∈ A, ¬Representable p q n := by
  by_cases hq2 : q = 2
  · subst hq2
    have hodd : ¬ 2 ∣ p := fun h => by
      have : 2 ∣ Nat.gcd p 2 := Nat.dvd_gcd h dvd_rfl
      rw [hcop] at this
      omega
    rcases lt_trichotomy p 7 with hlt | rfl | hgt
    · have : p = 3 ∨ p = 5 := by omega
      rcases this with rfl | rfl <;> contradiction
    · exact erdos_1110_case_7_2
    · have hp11 : 11 ≤ p := by
        by_contra h
        have : p = 9 := by omega
        exact h92 ⟨this, rfl⟩
      exact erdos_1110_of_small_entropy
        (repCount_pow_bound_three_regimes (by omega) hqp hcop (Or.inl ⟨rfl, hp11⟩))
  · by_cases hq3 : q = 3
    · subst hq3
      have hndvd3 : ¬ 3 ∣ p := fun h => by
        have : 3 ∣ Nat.gcd p 3 := Nat.dvd_gcd h dvd_rfl
        rw [hcop] at this
        omega
      rcases lt_trichotomy p 5 with hlt | rfl | hgt
      · have hp4 : p = 4 := by omega
        subst hp4; exact erdos_1110_case_4_3
      · exact absurd ⟨rfl, rfl⟩ h53
      · have hp7 : 7 ≤ p := by
          by_contra h
          have : p = 6 := by omega
          exact hndvd3 (by omega)
        exact erdos_1110_of_small_entropy
          (repCount_pow_bound_three_regimes (by omega) hqp hcop (Or.inr (Or.inl ⟨rfl, hp7⟩)))
    · have hq4 : 4 ≤ q := by omega
      have hp5 : 5 ≤ p := by omega
      exact erdos_1110_of_small_entropy
        (repCount_pow_bound_three_regimes hq hqp hcop (Or.inr (Or.inr ⟨hq4, hp5⟩)))

theorem erdos_lewin_infinite_nonrep (p q : ℕ) (hqp : q < p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) (h32 : ¬(p = 3 ∧ q = 2)) :
    {n : ℕ | ¬ Representable p q n}.Infinite := by
  by_cases h52 : p = 5 ∧ q = 2
  · rcases h52 with ⟨rfl, rfl⟩
    rw [Set.infinite_iff_exists_gt]
    intro N
    refine ⟨5 ^ (N + 1) * 3, ?_, ?_⟩
    · change ¬ Representable 5 2 (5 ^ (N + 1) * 3)
      rw [representable_mul_pow_p (by norm_num) (by norm_num) (by norm_num)]
      exact not_representable_5_2_3
    · have : N + 1 ≤ 5 ^ (N + 1) := Nat.le_of_lt (lt_pow_self_of_one_lt (by norm_num) (N + 1))
      nlinarith
  · by_cases h92 : p = 9 ∧ q = 2
    · rcases h92 with ⟨rfl, rfl⟩
      rw [Set.infinite_iff_exists_gt]
      intro N
      refine ⟨9 ^ (N + 1) * 5, ?_, ?_⟩
      · change ¬ Representable 9 2 (9 ^ (N + 1) * 5)
        rw [representable_mul_pow_p (by norm_num) (by norm_num) (by norm_num)]
        exact not_representable_9_2_5
      · have : N + 1 ≤ 9 ^ (N + 1) := Nat.le_of_lt (lt_pow_self_of_one_lt (by norm_num) (N + 1))
        nlinarith
    · by_cases h53 : p = 5 ∧ q = 3
      · rcases h53 with ⟨rfl, rfl⟩
        rw [Set.infinite_iff_exists_gt]
        intro N
        refine ⟨5 ^ (N + 1) * 2, ?_, ?_⟩
        · change ¬ Representable 5 3 (5 ^ (N + 1) * 2)
          rw [representable_mul_pow_p (by norm_num) (by norm_num) (by norm_num)]
          exact not_representable_5_3_2
        · have : N + 1 ≤ 5 ^ (N + 1) := Nat.le_of_lt (lt_pow_self_of_one_lt (by norm_num) (N + 1))
          nlinarith
      · obtain ⟨A, hA_inf, _, hA_nrep⟩ :=
          erdos_1110_except_three_pairs p q hqp hq hcop h32 h52 h92 h53
        exact hA_inf.mono hA_nrep

/-! ## Section 7: Universal 2D Frobenius Theorem and Corollaries -/

/-- A finite subset `F ⊆ ℕ × ℕ` is a lower set (order ideal) if whenever `(k, l) ∈ F` and
`k' ≤ k`, `l' ≤ l`, then `(k', l') ∈ F`. -/
def IsLowerSet (F : Finset (ℕ × ℕ)) : Prop :=
  ∀ x ∈ F, ∀ y : ℕ × ℕ, y.1 ≤ x.1 → y.2 ≤ x.2 → y ∈ F

/-- The sum `∑_{(k, l) ∈ F} p^k q^l` over a finite set `F ⊆ ℕ × ℕ`. -/
def lowerSetSum (p q : ℕ) (F : Finset (ℕ × ℕ)) : ℕ :=
  ∑ x ∈ F, p ^ x.1 * q ^ x.2

/-- The generalized 2D Frobenius threshold in `ℤ`: `(p - 1)(q - 1) * S(F) - 1`. -/
def frobNumZ (p q : ℕ) (F : Finset (ℕ × ℕ)) : ℤ :=
  ((p : ℤ) - 1) * ((q : ℤ) - 1) * (lowerSetSum p q F : ℤ) - 1

/-- The generalized 2D Frobenius threshold in `ℕ` (well-defined whenever `F` is nonempty and `p, q ≥ 2`). -/
def frobNum (p q : ℕ) (F : Finset (ℕ × ℕ)) : ℕ :=
  (p - 1) * (q - 1) * lowerSetSum p q F - 1

/-- The rectangular lower set `[0, K) × [0, L)`. -/
def rectLowerSet (K L : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range K ×ˢ Finset.range L

/-- The threshold lower set `{(k, l) : p^k q^l ≤ m}`. -/
def thresholdLowerSet (p q m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter (fun x => p ^ x.1 * q ^ x.2 ≤ m)

lemma finset_nat_eq_range_of_downward {S : Finset ℕ}
    (hS : ∀ a ∈ S, ∀ b ≤ a, b ∈ S) : S = Finset.range S.card := by
  have hsub : S ⊆ Finset.range S.card := by
    intro a ha
    have hr : Finset.range (a + 1) ⊆ S := fun b hb =>
      hS a ha b (Nat.lt_succ_iff.1 (Finset.mem_range.1 hb))
    have hc : (Finset.range (a + 1)).card ≤ S.card := Finset.card_le_card hr
    rw [Finset.card_range] at hc
    exact Finset.mem_range.2 hc
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range])

lemma int_sub_one_mul_geom_sum (p k : ℕ) :
    ((p : ℤ) - 1) * (∑ i ∈ Finset.range k, (p : ℤ) ^ i) = (p : ℤ) ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

lemma frobNum_cast_eq_frobNumZ {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    {F : Finset (ℕ × ℕ)} (hF : F.Nonempty) :
    (frobNum p q F : ℤ) = frobNumZ p q F := by
  obtain ⟨x, hx⟩ := hF
  have hp_pos : 1 ≤ p := by omega
  have hq_pos : 1 ≤ q := by omega
  have hterm : 1 ≤ p ^ x.1 * q ^ x.2 :=
    Nat.mul_pos (Nat.pow_pos hp_pos) (Nat.pow_pos hq_pos)
  have hsum : 1 ≤ lowerSetSum p q F :=
    hterm.trans (Finset.single_le_sum (f := fun x : ℕ × ℕ => p ^ x.1 * q ^ x.2)
      (fun _ _ => Nat.zero_le _) hx)
  have hp1 : 1 ≤ p - 1 := by omega
  have hq1 : 1 ≤ q - 1 := by omega
  have hprod : 1 ≤ (p - 1) * (q - 1) * lowerSetSum p q F :=
    Nat.mul_pos (Nat.mul_pos hp1 hq1) hsum
  rw [frobNum, frobNumZ, Nat.cast_sub hprod, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub hp_pos, Nat.cast_sub hq_pos]
  simp

lemma frobNumZ_recurrence (p q : ℕ) {F : Finset (ℕ × ℕ)}
    (hL : IsLowerSet F) (hne : F.Nonempty) :
    ∃ k₀ : ℕ, ∃ F' : Finset (ℕ × ℕ),
      IsLowerSet F' ∧ F' ⊆ F ∧ F'.card < F.card ∧
      (∀ k : ℕ, (k, 0) ∈ F ↔ k < k₀) ∧
      (∀ x : ℕ × ℕ, (x.1, x.2 + 1) ∈ F ↔ x ∈ F') ∧
      frobNumZ p q F = (q : ℤ) * frobNumZ p q F' + ((q : ℤ) - 1) * (p : ℤ) ^ k₀ := by
  let F0 := F.filter (fun x => x.2 = 0)
  let Fpos := F.filter (fun x => 0 < x.2)
  let F' := Fpos.image (fun x => (x.1, x.2 - 1))
  let Kset := F0.image Prod.fst
  let k₀ := Kset.card
  have h00_mem : (0, 0) ∈ F := by
    obtain ⟨x, hx⟩ := hne
    exact hL x hx (0, 0) (Nat.zero_le _) (Nat.zero_le _)
  have h00_F0 : (0, 0) ∈ F0 := Finset.mem_filter.2 ⟨h00_mem, rfl⟩
  have hF0_pos : 0 < F0.card := Finset.card_pos.2 ⟨(0, 0), h00_F0⟩
  have hKset_down : ∀ a ∈ Kset, ∀ b ≤ a, b ∈ Kset := by
    intro a ha b hba
    rcases Finset.mem_image.1 ha with ⟨x, hx, rfl⟩
    have hxF : x ∈ F := (Finset.mem_filter.1 hx).1
    have hx2 : x.2 = 0 := (Finset.mem_filter.1 hx).2
    refine Finset.mem_image.2 ⟨(b, 0), Finset.mem_filter.2 ⟨?_, rfl⟩, rfl⟩
    exact hL x hxF (b, 0) hba (by omega)
  have hKset_eq : Kset = Finset.range k₀ :=
    finset_nat_eq_range_of_downward hKset_down
  have hmem_zero : ∀ k : ℕ, (k, 0) ∈ F ↔ k < k₀ := by
    intro k
    rw [← Finset.mem_range, ← hKset_eq]
    constructor
    · intro hk
      exact Finset.mem_image.2 ⟨(k, 0), Finset.mem_filter.2 ⟨hk, rfl⟩, rfl⟩
    · intro hk
      rcases Finset.mem_image.1 hk with ⟨x, hx, hxk⟩
      have hxF : x ∈ F := (Finset.mem_filter.1 hx).1
      have hx2 : x.2 = 0 := (Finset.mem_filter.1 hx).2
      have hx_eq : x = (k, 0) := Prod.ext (by simpa using hxk) hx2
      rwa [← hx_eq]
  have hmem_F' : ∀ x : ℕ × ℕ, (x.1, x.2 + 1) ∈ F ↔ x ∈ F' := by
    intro x
    constructor
    · intro hx
      refine Finset.mem_image.2 ⟨(x.1, x.2 + 1), Finset.mem_filter.2 ⟨hx, by omega⟩, ?_⟩
      ext <;> simp
    · intro hx
      rcases Finset.mem_image.1 hx with ⟨y, hy, hyx⟩
      have hyF : y ∈ F := (Finset.mem_filter.1 hy).1
      have hy2 : 0 < y.2 := (Finset.mem_filter.1 hy).2
      have hfst : y.1 = x.1 := by
        have h := congrArg Prod.fst hyx
        simpa using h
      have hsnd : y.2 = x.2 + 1 := by
        have h := congrArg Prod.snd hyx
        dsimp at h
        omega
      have hy_eq : y = (x.1, x.2 + 1) := Prod.ext hfst hsnd
      rwa [← hy_eq]
  have hF'_lower : IsLowerSet F' := by
    intro x hx y hy1 hy2
    rw [← hmem_F'] at hx ⊢
    exact hL (x.1, x.2 + 1) hx (y.1, y.2 + 1) hy1 (Nat.add_le_add_right hy2 1)
  have hF'_sub : F' ⊆ F := by
    intro x hx
    rw [← hmem_F'] at hx
    exact hL (x.1, x.2 + 1) hx x le_rfl (Nat.le_succ _)
  have hF'_card : F'.card < F.card := by
    have hcard_split : F0.card + Fpos.card = F.card := by
      have h := Finset.card_filter_add_card_filter_not (s := F) (p := fun x => x.2 = 0)
      have hnot : F.filter (fun x => ¬ x.2 = 0) = Fpos := by
        ext x
        simp [Fpos, Nat.pos_iff_ne_zero]
      rwa [hnot] at h
    have hle : F'.card ≤ Fpos.card := Finset.card_image_le
    omega
  have hF0_sum : ∑ x ∈ F0, p ^ x.1 * q ^ x.2 = ∑ k ∈ Finset.range k₀, p ^ k := by
    have hinj : Set.InjOn Prod.fst (F0 : Set (ℕ × ℕ)) := by
      intro x hx y hy hxy
      exact Prod.ext hxy ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm)
    have hcongr : ∑ x ∈ F0, p ^ x.1 * q ^ x.2 = ∑ x ∈ F0, p ^ x.1 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.1 hx).2, pow_zero, mul_one]
    rw [hcongr, ← Finset.sum_image hinj]
    change ∑ k ∈ Kset, p ^ k = ∑ k ∈ Finset.range k₀, p ^ k
    rw [hKset_eq]
  have hFpos_sum : ∑ x ∈ Fpos, p ^ x.1 * q ^ x.2 = q * lowerSetSum p q F' := by
    have hinj : Set.InjOn (fun x : ℕ × ℕ => (x.1, x.2 - 1)) (Fpos : Set (ℕ × ℕ)) := by
      intro x hx y hy hxy
      have hx2 : 0 < x.2 := (Finset.mem_filter.1 hx).2
      have hy2 : 0 < y.2 := (Finset.mem_filter.1 hy).2
      have h1 : x.1 = y.1 := by
        have h := congrArg Prod.fst hxy
        simpa using h
      have h2 : x.2 - 1 = y.2 - 1 := by
        have h := congrArg Prod.snd hxy
        simpa using h
      exact Prod.ext h1 (by omega)
    have hmul : q * lowerSetSum p q F' = ∑ y ∈ F', q * (p ^ y.1 * q ^ y.2) :=
      Finset.mul_sum F' _ q
    rw [hmul, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx2 : 0 < x.2 := (Finset.mem_filter.1 hx).2
    have hqpow : q ^ x.2 = q * q ^ (x.2 - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hx2]
    rw [hqpow]
    ring
  have hS_split : lowerSetSum p q F = (∑ k ∈ Finset.range k₀, p ^ k) + q * lowerSetSum p q F' := by
    have hsum_split := Finset.sum_filter_add_sum_filter_not
      (s := F) (p := fun x => x.2 = 0) (f := fun x => p ^ x.1 * q ^ x.2)
    have hnot : F.filter (fun x => ¬ x.2 = 0) = Fpos := by
      ext x
      simp [Fpos, Nat.pos_iff_ne_zero]
    rw [hnot] at hsum_split
    change (∑ x ∈ F0, p ^ x.1 * q ^ x.2) + ∑ x ∈ Fpos, p ^ x.1 * q ^ x.2 = lowerSetSum p q F at hsum_split
    rw [← hsum_split, hF0_sum, hFpos_sum]
  refine ⟨k₀, F', hF'_lower, hF'_sub, hF'_card, hmem_zero, hmem_F', ?_⟩
  rw [frobNumZ, frobNumZ, hS_split]
  push_cast
  have hgeom : ((p : ℤ) - 1) * (∑ k ∈ Finset.range k₀, (p : ℤ) ^ k) = (p : ℤ) ^ k₀ - 1 :=
    int_sub_one_mul_geom_sum p k₀
  calc ((p : ℤ) - 1) * ((q : ℤ) - 1) *
        ((∑ x ∈ Finset.range k₀, (p : ℤ) ^ x) + (q : ℤ) * (lowerSetSum p q F' : ℤ)) - 1
      = ((q : ℤ) - 1) * (((p : ℤ) - 1) * ∑ x ∈ Finset.range k₀, (p : ℤ) ^ x) +
          (q : ℤ) * (((p : ℤ) - 1) * ((q : ℤ) - 1) * (lowerSetSum p q F' : ℤ)) - 1 := by ring
    _ = ((q : ℤ) - 1) * ((p : ℤ) ^ k₀ - 1) +
          (q : ℤ) * (((p : ℤ) - 1) * ((q : ℤ) - 1) * (lowerSetSum p q F' : ℤ)) - 1 := by rw [hgeom]
    _ = (q : ℤ) * (((p : ℤ) - 1) * ((q : ℤ) - 1) * (lowerSetSum p q F' : ℤ) - 1) +
          ((q : ℤ) - 1) * (p : ℤ) ^ k₀ := by ring

/-- **Universal 2D Frobenius Theorem**: For all coprime `p, q ≥ 2` and every finite lower set
`F ⊆ ℕ × ℕ`, `frobNumZ p q F = (p - 1)(q - 1) * S(F) - 1` cannot be expressed as a nonnegative
integer combination of terms `p^k q^l` with `(k, l) ∉ F`. -/
theorem not_semigroupSum_outside_lowerSet {p q : ℕ} (_hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) (F : Finset (ℕ × ℕ)) (hL : IsLowerSet F)
    (s : Finset (ℕ × ℕ)) (hdisj : ∀ x ∈ s, x ∉ F) (c : ℕ × ℕ → ℕ) :
    ((∑ x ∈ s, c x * (p ^ x.1 * q ^ x.2) : ℕ) : ℤ) ≠ frobNumZ p q F := by
  induction hn : F.card using Nat.strong_induction_on generalizing F s c with
  | ind n ih =>
    rcases F.eq_empty_or_nonempty with rfl | hne
    · simp only [frobNumZ, lowerSetSum, Finset.sum_empty, Nat.cast_zero, mul_zero, zero_sub]
      omega
    · obtain ⟨k₀, F', hF'_lower, hF'_sub, hF'_card, hmem_zero, hmem_F', hrec⟩ :=
        frobNumZ_recurrence p q hL hne
      intro heq
      let s0 := s.filter (fun x => x.2 = 0)
      let spos := s.filter (fun x => 0 < x.2)
      let s' := spos.image (fun x => (x.1, x.2 - 1))
      let c' : ℕ × ℕ → ℕ := fun y => c (y.1, y.2 + 1)
      let a : ℕ := ∑ x ∈ s0, c x * p ^ (x.1 - k₀)
      let Y : ℕ := ∑ y ∈ s', c' y * (p ^ y.1 * q ^ y.2)
      have hs0_k : ∀ x ∈ s0, k₀ ≤ x.1 := by
        intro x hx
        have hx_s : x ∈ s := (Finset.mem_filter.1 hx).1
        have hx2 : x.2 = 0 := (Finset.mem_filter.1 hx).2
        have hx_not : (x.1, 0) ∉ F := by
          have : (x.1, 0) = x := Prod.ext rfl hx2.symm
          rw [this]
          exact hdisj x hx_s
        by_contra hlt
        exact hx_not ((hmem_zero x.1).2 (by omega))
      have hs0_sum : ∑ x ∈ s0, c x * (p ^ x.1 * q ^ x.2) = a * p ^ k₀ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx2 : x.2 = 0 := (Finset.mem_filter.1 hx).2
        have hxk : k₀ ≤ x.1 := hs0_k x hx
        rw [hx2, pow_zero, mul_one, mul_assoc, ← pow_add, Nat.sub_add_cancel hxk]
      have hspos_sum : ∑ x ∈ spos, c x * (p ^ x.1 * q ^ x.2) = q * Y := by
        have hinj : Set.InjOn (fun x : ℕ × ℕ => (x.1, x.2 - 1)) (spos : Set (ℕ × ℕ)) := by
          intro x hx y hy hxy
          have hx2 : 0 < x.2 := (Finset.mem_filter.1 hx).2
          have hy2 : 0 < y.2 := (Finset.mem_filter.1 hy).2
          exact Prod.ext (by
            have h := congrArg Prod.fst hxy
            simpa using h) (by
            have h := congrArg Prod.snd hxy
            dsimp at h
            omega)
        have hmul : q * Y = ∑ y ∈ s', q * (c' y * (p ^ y.1 * q ^ y.2)) :=
          Finset.mul_sum s' _ q
        rw [hmul, Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx2 : 0 < x.2 := (Finset.mem_filter.1 hx).2
        have hx_succ : (x.1, x.2 - 1 + 1) = x := Prod.ext rfl (Nat.sub_add_cancel hx2)
        have hqpow : q ^ x.2 = q * q ^ (x.2 - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hx2]
        dsimp [c']
        rw [hx_succ, hqpow]
        ring
      have htotal : ∑ x ∈ s, c x * (p ^ x.1 * q ^ x.2) = a * p ^ k₀ + q * Y := by
        have hsplit := Finset.sum_filter_add_sum_filter_not
          (s := s) (p := fun x => x.2 = 0) (f := fun x => c x * (p ^ x.1 * q ^ x.2))
        have hnot : s.filter (fun x => ¬ x.2 = 0) = spos := by
          ext x
          simp [spos, Nat.pos_iff_ne_zero]
        rw [hnot] at hsplit
        change ∑ x ∈ s0, c x * (p ^ x.1 * q ^ x.2) + ∑ x ∈ spos, c x * (p ^ x.1 * q ^ x.2) =
          ∑ x ∈ s, c x * (p ^ x.1 * q ^ x.2) at hsplit
        rw [← hsplit, hs0_sum, hspos_sum]
      rw [htotal, hrec] at heq
      have hdvd_mul : (q : ℤ) ∣ ((a : ℤ) - ((q : ℤ) - 1)) * (p : ℤ) ^ k₀ := by
        refine ⟨(frobNumZ p q F' - (Y : ℤ)), ?_⟩
        push_cast at heq
        linarith
      have hcopZ : IsCoprime (q : ℤ) ((p : ℤ) ^ k₀) := by
        have hc := (hcop.symm.pow_right k₀).isCoprime
        simpa using hc
      have hdvd_diff : (q : ℤ) ∣ (a : ℤ) - ((q : ℤ) - 1) :=
        hcopZ.dvd_of_dvd_mul_right hdvd_mul
      rcases hdvd_diff with ⟨tz, htz⟩
      have htz_nonneg : 0 ≤ tz := by
        have ha_nonneg : (0 : ℤ) ≤ a := Int.natCast_nonneg a
        have hq2 : (2 : ℤ) ≤ q := by omega
        nlinarith
      let t : ℕ := tz.toNat
      have ht_cast : (t : ℤ) = tz := Int.toNat_of_nonneg htz_nonneg
      have ha_eq : (a : ℤ) = ((q : ℤ) - 1) + (q : ℤ) * (t : ℤ) := by
        rw [ht_cast]
        linarith
      have hred_mul : (q : ℤ) * ((t * p ^ k₀ + Y : ℕ) : ℤ) = (q : ℤ) * frobNumZ p q F' := by
        push_cast at heq ⊢
        rw [ha_eq] at heq
        linarith
      have hq_ne : (q : ℤ) ≠ 0 := by omega
      have hred : ((t * p ^ k₀ + Y : ℕ) : ℤ) = frobNumZ p q F' :=
        mul_left_cancel₀ hq_ne hred_mul
      have hk0_not_F' : (k₀, 0) ∉ F' := by
        intro hmem
        exact ((hmem_zero k₀).1 (hF'_sub hmem)).false
      have hs'_disj : ∀ y ∈ s', y ∉ F' := by
        intro y hy hyF'
        rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
        have hx_s : x ∈ s := (Finset.mem_filter.1 hx).1
        have hx2 : 0 < x.2 := (Finset.mem_filter.1 hx).2
        have hxF : x ∈ F := by
          have hx_in := (hmem_F' (x.1, x.2 - 1)).2 hyF'
          have hxe : (x.1, x.2 - 1 + 1) = x := Prod.ext rfl (Nat.sub_add_cancel hx2)
          rwa [hxe] at hx_in
        exact hdisj x hx_s hxF
      let s'' := insert (k₀, 0) s'
      let c'' : ℕ × ℕ → ℕ := fun y =>
        (if y = (k₀, 0) then t else 0) + (if y ∈ s' then c' y else 0)
      have hs''_disj : ∀ y ∈ s'', y ∉ F' := by
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy'
        · exact hk0_not_F'
        · exact hs'_disj y hy'
      have hs''_sum : ∑ y ∈ s'', c'' y * (p ^ y.1 * q ^ y.2) = t * p ^ k₀ + Y := by
        have hsplit : ∑ y ∈ s'', c'' y * (p ^ y.1 * q ^ y.2) =
            (∑ y ∈ s'', (if y = (k₀, 0) then t else 0) * (p ^ y.1 * q ^ y.2)) +
            (∑ y ∈ s'', (if y ∈ s' then c' y else 0) * (p ^ y.1 * q ^ y.2)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun y _ => ?_
          dsimp [c'']
          ring
        have h1 : ∑ y ∈ s'', (if y = (k₀, 0) then t else 0) * (p ^ y.1 * q ^ y.2) = t * p ^ k₀ := by
          have hk0_mem : (k₀, 0) ∈ s'' := Finset.mem_insert_self (k₀, 0) s'
          rw [← Finset.add_sum_erase s'' _ hk0_mem]
          have hhead : (if (k₀, 0) = (k₀, 0) then t else 0) * (p ^ (k₀, 0).1 * q ^ (k₀, 0).2) =
              t * p ^ k₀ := by simp
          have htail : ∑ y ∈ s''.erase (k₀, 0),
              (if y = (k₀, 0) then t else 0) * (p ^ y.1 * q ^ y.2) = 0 := by
            refine Finset.sum_eq_zero fun y hy => ?_
            have hne : y ≠ (k₀, 0) := (Finset.mem_erase.1 hy).1
            simp [hne]
          rw [hhead, htail, add_zero]
        have h2 : ∑ y ∈ s'', (if y ∈ s' then c' y else 0) * (p ^ y.1 * q ^ y.2) = Y := by
          have hs'_sub : s' ⊆ s'' := Finset.subset_insert (k₀, 0) s'
          rw [← Finset.sum_subset hs'_sub]
          · refine Finset.sum_congr rfl fun y hy => ?_
            simp [hy]
          · intro y _ hy_not
            simp [hy_not]
        rw [hsplit, h1, h2]
      exact ih F'.card (hn ▸ hF'_card) F' hF'_lower s'' hs''_disj c'' rfl (by rw [hs''_sum]; exact hred)

/-- Any finite subset of `Gamma p q` whose sum equals `frobNum p q F` (for a nonempty lower set
`F`) must contain at least one element `(p^k * q^l)` with `(k, l) ∈ F`. -/
lemma subset_gamma_intersects_lowerSet_of_sum_eq_frobNum {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) {F : Finset (ℕ × ℕ)} (hL : IsLowerSet F) (hF : F.Nonempty)
    {s : Finset ℕ} (hs : (s : Set ℕ) ⊆ Gamma p q) (hsum : s.sum id = frobNum p q F) :
    ∃ x ∈ F, p ^ x.1 * q ^ x.2 ∈ s := by
  classical
  by_contra hnone
  push Not at hnone
  let expOf : ℕ → ℕ × ℕ := fun m =>
    if hm : m ∈ s then (Classical.choose (hs hm), Classical.choose (Classical.choose_spec (hs hm)))
    else (0, 0)
  have hexp_eq : ∀ m ∈ s, p ^ (expOf m).1 * q ^ (expOf m).2 = m := by
    intro m hm
    dsimp [expOf]
    simp only [hm, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec (hs hm))).symm
  let s_exp : Finset (ℕ × ℕ) := s.image expOf
  have hinj : Set.InjOn expOf (s : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    rw [← hexp_eq m₁ hm₁, ← hexp_eq m₂ hm₂, heq]
  have hdisj : ∀ x ∈ s_exp, x ∉ F := by
    intro x hx hxF
    rcases Finset.mem_image.1 hx with ⟨m, hm, rfl⟩
    have hm_eq : p ^ (expOf m).1 * q ^ (expOf m).2 = m := hexp_eq m hm
    exact hnone (expOf m) hxF (hm_eq.symm ▸ hm)
  have hsum_exp : ∑ x ∈ s_exp, 1 * (p ^ x.1 * q ^ x.2) = s.sum id := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [one_mul, hexp_eq m hm]
    rfl
  have hZ : ((∑ x ∈ s_exp, 1 * (p ^ x.1 * q ^ x.2) : ℕ) : ℤ) = frobNumZ p q F := by
    rw [hsum_exp, hsum, frobNum_cast_eq_frobNumZ hp hq hF]
  exact not_semigroupSum_outside_lowerSet hp hq hcop F hL s_exp hdisj (fun _ => 1) hZ

/-- **L-Strip Localization Corollary**: Every divisibility antichain `s ⊆ Gamma p q` summing to
`frobNum p q F` intersects `F` at some `(k₀, l₀)`, forcing all other elements of `s` into the
L-strip `([0, k₀) × (l₀, ∞)) ∪ ((k₀, ∞) × [0, l₀))`. -/
lemma antichain_lstrip_of_sum_eq_frobNum {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) {F : Finset (ℕ × ℕ)} (hL : IsLowerSet F) (hF : F.Nonempty)
    {s : Finset ℕ} (hs : (s : Set ℕ) ⊆ Gamma p q) (hant : IsAntichain (· ∣ ·) (s : Set ℕ))
    (hsum : s.sum id = frobNum p q F) :
    ∃ x ∈ F, p ^ x.1 * q ^ x.2 ∈ s ∧
      ∀ k l : ℕ, p ^ k * q ^ l ∈ s → p ^ k * q ^ l ≠ p ^ x.1 * q ^ x.2 →
        (k < x.1 ∧ x.2 < l) ∨ (x.1 < k ∧ l < x.2) := by
  obtain ⟨x, hxF, hx_mem⟩ :=
    subset_gamma_intersects_lowerSet_of_sum_eq_frobNum hp hq hcop hL hF hs hsum
  refine ⟨x, hxF, hx_mem, fun k l hmem hne => ?_⟩
  have hp1 : 1 < p := by omega
  have hq1 : 1 < q := by omega
  have hnot1 : ¬ (k ≤ x.1 ∧ l ≤ x.2) := by
    intro hle
    have hd := (pow_mul_pow_dvd_iff hp1 hq1 hcop k l x.1 x.2).2 hle
    exact hant hmem hx_mem hne hd
  have hnot2 : ¬ (x.1 ≤ k ∧ x.2 ≤ l) := by
    intro hle
    have hd := (pow_mul_pow_dvd_iff hp1 hq1 hcop x.1 x.2 k l).2 hle
    exact hant hx_mem hmem (Ne.symm hne) hd
  omega

/-- **Generalized Blecksmith–McCallum–Selfridge (1998) Theorem 2**: For ALL coprime `p, q ≥ 2` and
all `m ≥ 1`, any `Gamma p q`-sum equaling `(p - 1)(q - 1) * (∑_{x ∈ Gamma p q, x ≤ m} x) - 1`
must use at least one term `≤ m`. -/
theorem threshold_frobNum_requires_small_term {p q m : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hcop : Nat.Coprime p q) (hm : 1 ≤ m) {s : Finset ℕ} (hs : (s : Set ℕ) ⊆ Gamma p q)
    (hsum : s.sum id = frobNum p q (thresholdLowerSet p q m)) :
    ∃ a ∈ s, a ≤ m := by
  have hp1 : 1 ≤ p := by omega
  have hq1 : 1 ≤ q := by omega
  have hL : IsLowerSet (thresholdLowerSet p q m) := by
    intro x hx y hy1 hy2
    rw [thresholdLowerSet, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_range] at hx ⊢
    refine ⟨⟨lt_of_le_of_lt hy1 hx.1.1, lt_of_le_of_lt hy2 hx.1.2⟩, ?_⟩
    exact (Nat.mul_le_mul (Nat.pow_le_pow_right hp1 hy1) (Nat.pow_le_pow_right hq1 hy2)).trans hx.2
  have hF : (thresholdLowerSet p q m).Nonempty := by
    refine ⟨(0, 0), ?_⟩
    rw [thresholdLowerSet, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨Finset.mem_range.2 (Nat.succ_pos m), Finset.mem_range.2 (Nat.succ_pos m)⟩, by simpa using hm⟩
  obtain ⟨x, hxF, hx_mem⟩ :=
    subset_gamma_intersects_lowerSet_of_sum_eq_frobNum hp hq hcop hL hF hs hsum
  rw [thresholdLowerSet, Finset.mem_filter] at hxF
  exact ⟨p ^ x.1 * q ^ x.2, hx_mem, hxF.2⟩

lemma rectLowerSet_isLowerSet (K L : ℕ) : IsLowerSet (rectLowerSet K L) := by
  intro x hx y hy1 hy2
  rw [rectLowerSet, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx ⊢
  exact ⟨lt_of_le_of_lt hy1 hx.1, lt_of_le_of_lt hy2 hx.2⟩

lemma frobNumZ_rect (p q K L : ℕ) :
    frobNumZ p q (rectLowerSet K L) = (p : ℤ) ^ K * (q : ℤ) ^ L - (p : ℤ) ^ K - (q : ℤ) ^ L := by
  have hsum : lowerSetSum p q (rectLowerSet K L) =
      (∑ k ∈ Finset.range K, p ^ k) * (∑ l ∈ Finset.range L, q ^ l) := by
    rw [lowerSetSum, rectLowerSet, Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
  rw [frobNumZ, hsum]
  push_cast
  have hp_geom := int_sub_one_mul_geom_sum p K
  have hq_geom := int_sub_one_mul_geom_sum q L
  calc ((p : ℤ) - 1) * ((q : ℤ) - 1) *
        ((∑ k ∈ Finset.range K, (p : ℤ) ^ k) * (∑ l ∈ Finset.range L, (q : ℤ) ^ l)) - 1
      = (((p : ℤ) - 1) * ∑ k ∈ Finset.range K, (p : ℤ) ^ k) *
          (((q : ℤ) - 1) * ∑ l ∈ Finset.range L, (q : ℤ) ^ l) - 1 := by ring
    _ = ((p : ℤ) ^ K - 1) * ((q : ℤ) ^ L - 1) - 1 := by rw [hp_geom, hq_geom]
    _ = (p : ℤ) ^ K * (q : ℤ) ^ L - (p : ℤ) ^ K - (q : ℤ) ^ L := by ring

lemma frobNum_rect {p q K L : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hK : 1 ≤ K) (hL : 1 ≤ L) :
    frobNum p q (rectLowerSet K L) = p ^ K * q ^ L - p ^ K - q ^ L := by
  have hne : (rectLowerSet K L).Nonempty := by
    refine ⟨(0, 0), ?_⟩
    rw [rectLowerSet, Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨hK, hL⟩
  have hz : (frobNum p q (rectLowerSet K L) : ℤ) =
      ((p ^ K * q ^ L - p ^ K - q ^ L : ℕ) : ℤ) := by
    rw [frobNum_cast_eq_frobNumZ hp hq hne, frobNumZ_rect]
    have hpK : 1 ≤ p ^ K := Nat.one_le_pow K p (by omega)
    have hqL : 1 ≤ q ^ L := Nat.one_le_pow L q (by omega)
    have hp2 : 2 ≤ p ^ K :=
      hp.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) hK)
    have hq2 : 2 ≤ q ^ L :=
      hq.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ q) hL)
    have hle1 : p ^ K ≤ p ^ K * q ^ L := Nat.le_mul_of_pos_right _ hqL
    have hle2 : q ^ L ≤ p ^ K * q ^ L - p ^ K := by
      have : p ^ K + q ^ L ≤ p ^ K * q ^ L := by nlinarith
      omega
    rw [Nat.cast_sub hle2, Nat.cast_sub hle1, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  exact Int.ofNat.inj hz

/-- **Uniform Frobenius Witness I**: For ALL coprime `2 ≤ q < p` with `(p, q) ≠ (3, 2)`,
`p * q - p - q` is never representable (no case-splitting needed). -/
theorem not_representable_frobenius_one {p q : ℕ} (hq : 2 ≤ q) (hqp : q < p)
    (hcop : Nat.Coprime p q) (h32 : ¬(p = 3 ∧ q = 2)) :
    ¬ Representable p q (p * q - p - q) := by
  rintro ⟨s, hs, hant, hsum⟩
  have hp : 2 ≤ p := by omega
  have hfrob : frobNum p q (rectLowerSet 1 1) = p * q - p - q := by
    simpa using frobNum_rect hp hq (K := 1) (L := 1) le_rfl le_rfl
  have hne : (rectLowerSet 1 1).Nonempty := ⟨(0, 0), by simp [rectLowerSet]⟩
  obtain ⟨x, hxF, hx_mem⟩ := subset_gamma_intersects_lowerSet_of_sum_eq_frobNum hp hq hcop
    (rectLowerSet_isLowerSet 1 1) hne hs (hsum.trans hfrob.symm)
  rw [rectLowerSet, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hxF
  have hx0 : x = (0, 0) := Prod.ext (by omega) (by omega)
  rw [hx0, pow_zero, pow_zero, one_mul] at hx_mem
  have hs_eq : s = {1} := by
    ext y
    constructor
    · intro hy
      rw [Finset.mem_singleton]
      by_contra hy1
      exact hant hx_mem hy (Ne.symm hy1) (one_dvd y)
    · intro hy
      rw [Finset.mem_singleton] at hy
      exact hy ▸ hx_mem
  rw [hs_eq, Finset.sum_singleton] at hsum
  change 1 = p * q - p - q at hsum
  have hle1 : p ≤ p * q := Nat.le_mul_of_pos_right p (by omega)
  have hle2 : q ≤ p * q - p := by
    have : p + q ≤ p * q := by nlinarith
    omega
  have hz : (1 : ℤ) = (p : ℤ) * (q : ℤ) - (p : ℤ) - (q : ℤ) := by
    rw [← Nat.cast_mul, ← Nat.cast_sub hle1, ← Nat.cast_sub hle2]
    exact_mod_cast hsum
  have hfact : ((p : ℤ) - 1) * ((q : ℤ) - 1) = 2 := by linarith
  have hq_lt : q < 3 := by
    by_contra hq3
    have hp4 : 4 ≤ p := by omega
    have hmul6 : (6 : ℤ) ≤ ((p : ℤ) - 1) * ((q : ℤ) - 1) := by nlinarith
    omega
  have hq_val : q = 2 := by omega
  have hp_val : p = 3 := by
    subst hq_val
    omega
  exact h32 ⟨hp_val, hq_val⟩

/-- **Uniform Frobenius Witness II**: For ALL coprime `2 ≤ q < p` with `q + 2 ≤ p` (including
`(5, 2)`, `(9, 2)`, and `(5, 3)`!), `p * q^2 - p - q^2` is never representable. -/
theorem not_representable_frobenius_two {p q : ℕ} (hq : 2 ≤ q) (hqp2 : q + 2 ≤ p)
    (hcop : Nat.Coprime p q) :
    ¬ Representable p q (p * q ^ 2 - p - q ^ 2) := by
  rintro ⟨s, hs, hant, hsum⟩
  have hp : 2 ≤ p := by omega
  have hp1 : 1 < p := by omega
  have hq1 : 1 < q := by omega
  have hfrob : frobNum p q (rectLowerSet 1 2) = p * q ^ 2 - p - q ^ 2 := by
    simpa using frobNum_rect hp hq (K := 1) (L := 2) le_rfl (by omega)
  have hne : (rectLowerSet 1 2).Nonempty := ⟨(0, 0), by simp [rectLowerSet]⟩
  obtain ⟨x, hxF, hx_mem, hstrip⟩ := antichain_lstrip_of_sum_eq_frobNum hp hq hcop
    (rectLowerSet_isLowerSet 1 2) hne hs hant (hsum.trans hfrob.symm)
  rw [rectLowerSet, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hxF
  have hx1_eq : x.1 = 0 := by omega
  have hq2_ge : 4 ≤ q ^ 2 := by nlinarith
  have hval_gt : q + 2 < p * q ^ 2 - p - q ^ 2 := by
    have hp4 : 4 ≤ p := by omega
    have : p + q ^ 2 + q + 2 < p * q ^ 2 := by nlinarith
    omega
  rcases (by omega : x.2 = 0 ∨ x.2 = 1) with hx2_eq | hx2_eq
  · have hx0 : x = (0, 0) := Prod.ext hx1_eq hx2_eq
    rw [hx0, pow_zero, pow_zero, one_mul] at hx_mem
    have hs_eq : s = {1} := by
      ext y
      constructor
      · intro hy
        rw [Finset.mem_singleton]
        by_contra hy1
        exact hant hx_mem hy (Ne.symm hy1) (one_dvd y)
      · intro hy
        rw [Finset.mem_singleton] at hy
        exact hy ▸ hx_mem
    rw [hs_eq, Finset.sum_singleton] at hsum
    change 1 = p * q ^ 2 - p - q ^ 2 at hsum
    omega
  · have hx0 : x = (0, 1) := Prod.ext hx1_eq hx2_eq
    have hq_mem : q ∈ s := by simpa [hx0] using hx_mem
    have h_others : ∀ y ∈ s.erase q, ∃ k : ℕ, 1 ≤ k ∧ y = p ^ k := by
      intro y hy
      rcases Finset.mem_erase.1 hy with ⟨hy_ne, hy_s⟩
      obtain ⟨k, l, rfl⟩ := hs hy_s
      have hkl := hstrip k l hy_s (by simpa [hx0] using hy_ne)
      rw [hx1_eq, hx2_eq] at hkl
      rcases hkl with ⟨hk0, _⟩ | ⟨hk_pos, hl0⟩
      · omega
      · refine ⟨k, hk_pos, ?_⟩
        have hl : l = 0 := by omega
        rw [hl, pow_zero, mul_one]
    have hcard_erase : (s.erase q).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro y₁ hy₁ y₂ hy₂
      obtain ⟨k₁, _, hy₁_eq⟩ := h_others y₁ hy₁
      obtain ⟨k₂, _, hy₂_eq⟩ := h_others y₂ hy₂
      exact antichain_eq_of_eq_q_exp hp1 hq1 hcop hant
        (Finset.mem_erase.1 hy₁).2 (Finset.mem_erase.1 hy₂).2
        (k₁ := k₁) (k₂ := k₂) (l := 0) (by simpa using hy₁_eq) (by simpa using hy₂_eq)
    rcases (s.erase q).eq_empty_or_nonempty with hemp | hne_er
    · have hs_eq : s = {q} := by
        have h := Finset.insert_erase hq_mem
        rw [hemp] at h
        exact h.symm
      rw [hs_eq, Finset.sum_singleton] at hsum
      change q = p * q ^ 2 - p - q ^ 2 at hsum
      omega
    · obtain ⟨y, hy⟩ := hne_er
      have her_eq : s.erase q = {y} := finset_eq_singleton_of_card_le_one hcard_erase hy
      have hsum_split : q + y = p * q ^ 2 - p - q ^ 2 := by
        have h1 := Finset.add_sum_erase s id hq_mem
        rw [her_eq, Finset.sum_singleton] at h1
        change q + y = s.sum id at h1
        exact h1.trans hsum
      obtain ⟨k, hk1, rfl⟩ := h_others y hy
      have h_eq : p * q ^ 2 = p + p ^ k + q ^ 2 + q := by
        have hle1 : p ≤ p * q ^ 2 := Nat.le_mul_of_pos_right p (by omega)
        have hle2 : q ^ 2 ≤ p * q ^ 2 - p := by
          have : p + q ^ 2 ≤ p * q ^ 2 := by nlinarith
          omega
        omega
      have hp_dvd_pk : p ∣ p ^ k := by
        rw [← Nat.sub_add_cancel hk1, pow_succ']
        exact dvd_mul_right p _
      have hp_dvd_rhs : p ∣ q * (q + 1) := by
        have hsub : p ∣ p * q ^ 2 - (p + p ^ k) :=
          Nat.dvd_sub (dvd_mul_right p _) (Nat.dvd_add dvd_rfl hp_dvd_pk)
        have hrem : p * q ^ 2 - (p + p ^ k) = q * (q + 1) := by
          have : q * (q + 1) = q ^ 2 + q := by ring
          omega
        rwa [hrem] at hsub
      have hp_dvd_q1 : p ∣ q + 1 := hcop.dvd_of_dvd_mul_left hp_dvd_rhs
      have hp_le : p ≤ q + 1 := Nat.le_of_dvd (by omega) hp_dvd_q1
      omega

/-! ## Section 8: Complete Resolution of `(5, 2)`, `(9, 2)`, `(5, 3)` and Full Theorem `erdos_1110` -/

lemma factor_out_prime_pow {q : ℕ} (hq : 2 ≤ q) :
    ∀ m : ℕ, 0 < m → ∃ v d : ℕ, 0 < d ∧ ¬(q ∣ d) ∧ m = q ^ v * d := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    by_cases hd : q ∣ m
    · obtain ⟨m', rfl⟩ := hd
      have hm'_pos : 0 < m' := by nlinarith
      have hm'_lt : m' < q * m' := by nlinarith
      obtain ⟨v, d, hd_pos, hnd, hm'_eq⟩ := ih m' hm'_lt hm'_pos
      refine ⟨v + 1, d, hd_pos, hnd, ?_⟩
      rw [hm'_eq, pow_succ']
      ring
    · exact ⟨0, m, hm, hd, by simp⟩

lemma antichain_dvd_sum_q {p q : ℕ} (hp : 1 < p) (hq : 1 < q) (hcop : Nat.Coprime p q)
    {s : Finset ℕ} (hs : (s : Set ℕ) ⊆ Gamma p q) (hant : IsAntichain (· ∣ ·) (s : Set ℕ)) :
    ∀ v : ℕ, q ^ v ∣ s.sum id → ∀ x ∈ s, q ^ v ∣ x := by
  intro v
  induction v with
  | zero => intro _ _ _; simp
  | succ v ih =>
    intro hdvd
    have hv_all : ∀ x ∈ s, q ^ v ∣ x :=
      ih ((Nat.pow_dvd_pow q (Nat.le_succ v)).trans hdvd)
    intro x₀ hx₀
    by_contra hnot
    obtain ⟨k₀, l₀, hx₀_eq⟩ := hs hx₀
    have hl₀_ge : v ≤ l₀ := by
      have hx₀_dvd : p ^ 0 * q ^ v ∣ p ^ k₀ * q ^ l₀ := by
        simpa [hx₀_eq] using hv_all x₀ hx₀
      exact ((pow_mul_pow_dvd_iff hp hq hcop 0 v k₀ l₀).1 hx₀_dvd).2
    have hl₀_not : ¬(v + 1 ≤ l₀) := by
      intro hle
      apply hnot
      rw [hx₀_eq]
      exact (Nat.pow_dvd_pow q hle).trans (dvd_mul_left _ _)
    have hl₀_eq : l₀ = v := by omega
    have h_others : ∀ x ∈ s.erase x₀, q ^ (v + 1) ∣ id x := by
      intro x hx
      have hmem := Finset.mem_erase.1 hx
      obtain ⟨k, l, hx_eq⟩ := hs hmem.2
      have hl_ge : v ≤ l := by
        have hx_dvd : p ^ 0 * q ^ v ∣ p ^ k * q ^ l := by
          simpa [hx_eq] using hv_all x hmem.2
        exact ((pow_mul_pow_dvd_iff hp hq hcop 0 v k l).1 hx_dvd).2
      have hl_ne : l ≠ v := by
        intro hlv
        apply hmem.1
        exact (antichain_eq_of_eq_q_exp hp hq hcop hant hx₀ hmem.2
          (by simpa [hl₀_eq] using hx₀_eq) (by simpa [hlv] using hx_eq)).symm
      have hl_succ : v + 1 ≤ l := by omega
      change q ^ (v + 1) ∣ x
      rw [hx_eq]
      exact (Nat.pow_dvd_pow q hl_succ).trans (dvd_mul_left _ _)
    have hsum_erase : q ^ (v + 1) ∣ ∑ x ∈ s.erase x₀, id x :=
      Finset.dvd_sum h_others
    have hdecomp : x₀ + ∑ x ∈ s.erase x₀, id x = s.sum id :=
      Finset.add_sum_erase s id hx₀
    have hx₀_dvd_succ : q ^ (v + 1) ∣ x₀ := by
      have hsub := Nat.dvd_sub hdvd hsum_erase
      rw [← hdecomp, Nat.add_sub_cancel_right] at hsub
      exact hsub
    exact hnot hx₀_dvd_succ

lemma antichain_div_q_pow {p q v k : ℕ} (hp : 1 < p) (hq : 1 < q) (hcop : Nat.Coprime p q)
    {s : Finset ℕ} (hs : (s : Set ℕ) ⊆ Gamma p q) (hant : IsAntichain (· ∣ ·) (s : Set ℕ))
    (hdvd_all : ∀ x ∈ s, q ^ v ∣ x)
    (hbound : ∀ x ∈ s, ∀ i l : ℕ, x = p ^ i * q ^ l → i ≤ k) :
    ∃ s' : Finset ℕ,
      (s' : Set ℕ) ⊆ Gamma p q ∧
      IsAntichain (· ∣ ·) (s' : Set ℕ) ∧
      (∀ y ∈ s', ∀ i l : ℕ, y = p ^ i * q ^ l → i ≤ k) ∧
      s'.sum id * q ^ v = s.sum id := by
  let s' := s.image (fun x => x / q ^ v)
  have hqv_pos : 0 < q ^ v := pow_pos (by omega) v
  refine ⟨s', ?_, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
    obtain ⟨i, l, hx_eq⟩ := hs hx
    have hxdvd : p ^ 0 * q ^ v ∣ p ^ i * q ^ l := by
      simpa [hx_eq] using hdvd_all x hx
    have hv_le : v ≤ l := ((pow_mul_pow_dvd_iff hp hq hcop 0 v i l).1 hxdvd).2
    refine ⟨i, l - v, ?_⟩
    rw [hx_eq]
    calc p ^ i * q ^ l / q ^ v
        = (p ^ i * q ^ (l - v) * q ^ v) / q ^ v := by
          congr 1
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hv_le]
      _ = p ^ i * q ^ (l - v) := Nat.mul_div_cancel _ hqv_pos
  · intro y₁ hy₁ y₂ hy₂ hne hdvd
    rcases Finset.mem_image.1 hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.1 hy₂ with ⟨x₂, hx₂, rfl⟩
    have hx_ne : x₁ ≠ x₂ := fun h => hne (by rw [h])
    have hx_dvd : x₁ ∣ x₂ := by
      have hmul := Nat.mul_dvd_mul_right hdvd (q ^ v)
      rwa [Nat.div_mul_cancel (hdvd_all x₁ hx₁), Nat.div_mul_cancel (hdvd_all x₂ hx₂)] at hmul
    exact hant hx₁ hx₂ hx_ne hx_dvd
  · intro y hy i l hy_eq
    rcases Finset.mem_image.1 hy with ⟨x, hx, hxy⟩
    obtain ⟨i₀, l₀, hx_eq⟩ := hs hx
    have hxdvd : p ^ 0 * q ^ v ∣ p ^ i₀ * q ^ l₀ := by
      simpa [hx_eq] using hdvd_all x hx
    have hv_le : v ≤ l₀ := ((pow_mul_pow_dvd_iff hp hq hcop 0 v i₀ l₀).1 hxdvd).2
    have hy_eq' : y = p ^ i₀ * q ^ (l₀ - v) := by
      rw [← hxy, hx_eq]
      calc p ^ i₀ * q ^ l₀ / q ^ v
          = (p ^ i₀ * q ^ (l₀ - v) * q ^ v) / q ^ v := by
            congr 1
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hv_le]
        _ = p ^ i₀ * q ^ (l₀ - v) := Nat.mul_div_cancel _ hqv_pos
    have hi_eq := ((pow_mul_pow_eq_iff hp hq hcop i l i₀ (l₀ - v)).1 (hy_eq.symm.trans hy_eq')).1
    rw [hi_eq]
    exact hbound x hx i₀ l₀ hx_eq
  · have hinj : Set.InjOn (fun x => x / q ^ v) (s : Set ℕ) := by
      intro x₁ hx₁ x₂ hx₂ hdiv
      dsimp only at hdiv
      have h1 := Nat.div_mul_cancel (hdvd_all x₁ hx₁)
      have h2 := Nat.div_mul_cancel (hdvd_all x₂ hx₂)
      rw [← h1, ← h2, hdiv]
    calc s'.sum id * q ^ v
        = ∑ y ∈ s', id y * q ^ v := Finset.sum_mul s' id (q ^ v)
      _ = ∑ x ∈ s, (x / q ^ v) * q ^ v := Finset.sum_image hinj
      _ = ∑ x ∈ s, id x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          exact Nat.div_mul_cancel (hdvd_all x hx)

lemma no_antichain_bounded_p_exp_of_descent {p q : ℕ} (hp : 2 ≤ p) (hq_prime : Nat.Prime q)
    (hcop : Nat.Coprime p q) :
    ∀ k C B' : ℕ, ¬(q ∣ C) → p ∣ C → 0 < C →
      p * C * p ^ k < (p - 1) * q ^ B' →
      ∀ s : Finset ℕ, (s : Set ℕ) ⊆ Gamma p q → IsAntichain (· ∣ ·) (s : Set ℕ) →
        (∀ x ∈ s, ∀ i l : ℕ, x = p ^ i * q ^ l → i ≤ k) →
        s.sum id ≠ C * p ^ k + q ^ B' := by
  have hp1 : 1 < p := by omega
  have hq : 2 ≤ q := hq_prime.two_le
  have hq1 : 1 < q := by omega
  intro k
  induction k with
  | zero =>
    intro C B' hqC hpC hCpos hlt s hs hant hbound hsum
    have hp_le_C : p ≤ C := Nat.le_of_dvd hCpos hpC
    have hC_lt_qB : C < q ^ B' := by
      have : p * C < p * q ^ B' := by
        calc p * C = p * C * p ^ 0 := by simp
          _ < (p - 1) * q ^ B' := hlt
          _ ≤ p * q ^ B' := Nat.mul_le_mul_right _ (by omega)
      exact Nat.lt_of_mul_lt_mul_left this
    have hqB_ge3 : 3 ≤ q ^ B' := by omega
    have hB_pos : 1 ≤ B' := by
      by_contra h0
      have hB0 : B' = 0 := by omega
      rw [hB0, pow_zero] at hqB_ge3
      omega
    have hq_dvd_qB : q ∣ q ^ B' := by
      rw [← Nat.sub_add_cancel hB_pos, pow_succ']
      exact dvd_mul_right q _
    have hnot_q_sum : ¬(q ∣ C + q ^ B') := by
      intro hd
      exact hqC ((Nat.dvd_add_left hq_dvd_qB).1 hd)
    have hcard : s.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x₁ hx₁ x₂ hx₂
      obtain ⟨i₁, l₁, hx₁_eq⟩ := hs hx₁
      obtain ⟨i₂, l₂, hx₂_eq⟩ := hs hx₂
      have hi₁ := hbound x₁ hx₁ i₁ l₁ hx₁_eq
      have hi₂ := hbound x₂ hx₂ i₂ l₂ hx₂_eq
      have hi₁0 : i₁ = 0 := by omega
      have hi₂0 : i₂ = 0 := by omega
      exact antichain_eq_of_eq_p_exp hp1 hq1 hcop hant hx₁ hx₂
        (by rw [hx₁_eq, hi₁0]) (by rw [hx₂_eq, hi₂0])
    rcases s.eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
    · rw [hemp, Finset.sum_empty] at hsum
      simp only [pow_zero, mul_one] at hsum
      omega
    · have hs_eq : s = {x₀} := finset_eq_singleton_of_card_le_one hcard hx₀
      obtain ⟨i₀, l₀, hx₀_eq⟩ := hs hx₀
      have hi₀ : i₀ = 0 := by have := hbound x₀ hx₀ i₀ l₀ hx₀_eq; omega
      rw [hs_eq, Finset.sum_singleton, id, hx₀_eq, hi₀, pow_zero, one_mul] at hsum
      simp only [mul_one] at hsum
      rcases Nat.eq_zero_or_pos l₀ with rfl | hl₀_pos
      · rw [pow_zero] at hsum
        omega
      · have hq_dvd_ql : q ∣ q ^ l₀ := by
          rw [← Nat.sub_add_cancel hl₀_pos, pow_succ']
          exact dvd_mul_right q _
        rw [hsum] at hq_dvd_ql
        exact hnot_q_sum hq_dvd_ql
  | succ k ih =>
    intro C B' hqC hpC hCpos hlt s hs hant hbound hsum
    by_cases hex : ∃ x₀ ∈ s, p ^ (k + 1) ∣ x₀
    · obtain ⟨x₀, hx₀, hx₀_dvd⟩ := hex
      obtain ⟨i₀, j, hx₀_eq⟩ := hs hx₀
      have hi₀_le : i₀ ≤ k + 1 := hbound x₀ hx₀ i₀ j hx₀_eq
      have hi₀_ge : k + 1 ≤ i₀ := by
        have hx₀_dvd' : p ^ (k + 1) * q ^ 0 ∣ p ^ i₀ * q ^ j := by
          simpa [hx₀_eq] using hx₀_dvd
        exact ((pow_mul_pow_dvd_iff hp1 hq1 hcop (k + 1) 0 i₀ j).1 hx₀_dvd').1
      have hi₀_eq : i₀ = k + 1 := by omega
      have hj_lt_B : j < B' := by
        by_contra hj_ge
        have hj_ge' : B' ≤ j := by omega
        have h1 : p ^ (k + 1) * q ^ B' ≤ x₀ := by
          rw [hx₀_eq, hi₀_eq]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hj_ge')
        have h2 : x₀ ≤ s.sum id := Finset.single_le_sum (f := id) (fun y _ => Nat.zero_le y) hx₀
        have hle_sum : p ^ (k + 1) * q ^ B' ≤ C * p ^ (k + 1) + q ^ B' := h1.trans (h2.trans hsum.le)
        have hpk_ge_p : p ≤ p ^ (k + 1) := by
          have : p ^ 1 ≤ p ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          simpa using this
        have hqB_pos : 0 < q ^ B' := pow_pos (by omega) B'
        have hp_lt_rhs : p * (C * p ^ (k + 1) + q ^ B') < p * (p ^ (k + 1) * q ^ B') := by
          calc p * (C * p ^ (k + 1) + q ^ B')
              = p * C * p ^ (k + 1) + p * q ^ B' := by ring
            _ < (p - 1) * q ^ B' + p * q ^ B' := by
                have := Nat.add_lt_add_right hlt (p * q ^ B')
                exact this
            _ ≤ (p - 1) * q ^ B' + p ^ (k + 1) * q ^ B' := by
                exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hpk_ge_p) _
            _ ≤ (p - 1) * q ^ B' * p ^ (k + 1) + p ^ (k + 1) * q ^ B' := by
                have hp_k1 : 1 ≤ p ^ (k + 1) := Nat.one_le_pow _ p (by omega)
                exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hp_k1) _
            _ = p * (p ^ (k + 1) * q ^ B') := by
                have hpm : (p - 1) + 1 = p := by omega
                calc (p - 1) * q ^ B' * p ^ (k + 1) + p ^ (k + 1) * q ^ B'
                    = ((p - 1) + 1) * (p ^ (k + 1) * q ^ B') := by ring
                  _ = p * (p ^ (k + 1) * q ^ B') := by rw [hpm]
        have hcontra := Nat.mul_le_mul_left p hle_sum
        omega
      have h_others : ∀ y ∈ s.erase x₀, q ^ (j + 1) ∣ id y := by
        intro y hy
        rcases Finset.mem_erase.1 hy with ⟨hy_ne, hy_s⟩
        obtain ⟨iy, ly, hy_eq⟩ := hs hy_s
        have hiy_le : iy ≤ k + 1 := hbound y hy_s iy ly hy_eq
        have hiy_ne : iy ≠ k + 1 := by
          intro hiy_eq
          apply hy_ne
          exact (antichain_eq_of_eq_p_exp hp1 hq1 hcop hant hx₀ hy_s
            (by simpa [hi₀_eq] using hx₀_eq) (by simpa [hiy_eq] using hy_eq)).symm
        have hiy_lt : iy < i₀ := by omega
        have hly_ge : j + 1 ≤ ly := by
          by_contra hly_not
          have hly_le : ly ≤ j := by omega
          have hd := (pow_mul_pow_dvd_iff hp1 hq1 hcop iy ly i₀ j).2 ⟨hiy_lt.le, hly_le⟩
          rw [← hy_eq, ← hx₀_eq] at hd
          exact hant hy_s hx₀ hy_ne hd
        change q ^ (j + 1) ∣ y
        rw [hy_eq]
        exact (Nat.pow_dvd_pow q hly_ge).trans (dvd_mul_left _ _)
      have hsum_er_dvd : q ^ (j + 1) ∣ (s.erase x₀).sum id := Finset.dvd_sum h_others
      have hdecomp : x₀ + (s.erase x₀).sum id = s.sum id := Finset.add_sum_erase s id hx₀
      have hz_er : (((s.erase x₀).sum id : ℕ) : ℤ) =
          ((C : ℤ) - (q : ℤ) ^ j) * (p : ℤ) ^ (k + 1) + (q : ℤ) ^ B' := by
        have hx₀_nat : x₀ = p ^ (k + 1) * q ^ j := by rw [hx₀_eq, hi₀_eq]
        have hnat : p ^ (k + 1) * q ^ j + (s.erase x₀).sum id = C * p ^ (k + 1) + q ^ B' := by
          rw [← hx₀_nat, hdecomp, hsum]
        have hz : ((p ^ (k + 1) * q ^ j + (s.erase x₀).sum id : ℕ) : ℤ) =
            ((C * p ^ (k + 1) + q ^ B' : ℕ) : ℤ) := congrArg Nat.cast hnat
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_pow, Nat.cast_pow] at hz
        linarith
      have hqB_dvd : (q : ℤ) ^ (j + 1) ∣ (q : ℤ) ^ B' := by
        exact_mod_cast Nat.pow_dvd_pow q hj_lt_B
      have hq_er_z : (q : ℤ) ^ (j + 1) ∣ (((s.erase x₀).sum id : ℕ) : ℤ) := by
        exact_mod_cast hsum_er_dvd
      have hq_dvd_prod : (q : ℤ) ^ (j + 1) ∣ ((C : ℤ) - (q : ℤ) ^ j) * (p : ℤ) ^ (k + 1) := by
        have h1 : (q : ℤ) ^ (j + 1) ∣ (((s.erase x₀).sum id : ℕ) : ℤ) - (q : ℤ) ^ B' :=
          Int.dvd_sub hq_er_z hqB_dvd
        have h2 : (((s.erase x₀).sum id : ℕ) : ℤ) - (q : ℤ) ^ B' =
            ((C : ℤ) - (q : ℤ) ^ j) * (p : ℤ) ^ (k + 1) := by linarith
        rwa [h2] at h1
      have hcop_z : IsCoprime ((q : ℤ) ^ (j + 1)) ((p : ℤ) ^ (k + 1)) := by
        exact_mod_cast (hcop.symm.pow (j + 1) (k + 1)).isCoprime
      have hq_dvd_diff : (q : ℤ) ^ (j + 1) ∣ (C : ℤ) - (q : ℤ) ^ j :=
        hcop_z.dvd_of_dvd_mul_right hq_dvd_prod
      have hj0 : j = 0 := by
        by_contra hj_ne
        have hj_pos : 1 ≤ j := by omega
        have hq_dvd_q1 : (q : ℤ) ∣ (q : ℤ) ^ (j + 1) := by
          rw [pow_succ']
          exact dvd_mul_right _ _
        have hq_dvd_qj : (q : ℤ) ∣ (q : ℤ) ^ j := by
          rw [← Nat.sub_add_cancel hj_pos, pow_succ']
          exact dvd_mul_right _ _
        have hq_dvd_C_z : (q : ℤ) ∣ (C : ℤ) := by
          have hsum_dvd := Int.dvd_add (hq_dvd_q1.trans hq_dvd_diff) hq_dvd_qj
          simpa [sub_add_cancel] using hsum_dvd
        have : q ∣ C := by exact_mod_cast hq_dvd_C_z
        exact hqC this
      have hC_ge1 : 1 ≤ C := hCpos
      have hC_ne1 : C ≠ 1 := by
        intro hC1
        rw [hC1] at hpC
        have : p ≤ 1 := Nat.le_of_dvd (by norm_num) hpC
        omega
      have hC_sub_pos : 0 < C - 1 := by omega
      obtain ⟨v, d, hd_pos, hnd, hC_sub_eq⟩ := factor_out_prime_pow hq (C - 1) hC_sub_pos
      have hC_lt_qB : C < q ^ B' := by
        have h1 : p * C ≤ p * C * p ^ (k + 1) :=
          Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
        have h2 : p * C < p * q ^ B' := by
          calc p * C ≤ p * C * p ^ (k + 1) := h1
            _ < (p - 1) * q ^ B' := hlt
            _ ≤ p * q ^ B' := Nat.mul_le_mul_right _ (by omega)
        exact Nat.lt_of_mul_lt_mul_left h2
      have hqv_lt_qB : q ^ v < q ^ B' := by
        have hle : q ^ v ≤ C - 1 := by
          calc q ^ v = q ^ v * 1 := (mul_one _).symm
            _ ≤ q ^ v * d := Nat.mul_le_mul_left _ hd_pos
            _ = C - 1 := hC_sub_eq.symm
        omega
      have hv_lt_B : v < B' := (Nat.pow_lt_pow_iff_right hq1).1 hqv_lt_qB
      have hqv_pos : 0 < q ^ v := pow_pos (by omega) v
      have hsum_er_eq : (s.erase x₀).sum id = (C - 1) * p ^ (k + 1) + q ^ B' := by
        have hx₀_nat : x₀ = p ^ (k + 1) := by rw [hx₀_eq, hi₀_eq, hj0, pow_zero, mul_one]
        have hnat : p ^ (k + 1) + (s.erase x₀).sum id = C * p ^ (k + 1) + q ^ B' := by
          calc p ^ (k + 1) + (s.erase x₀).sum id
              = x₀ + (s.erase x₀).sum id := by rw [hx₀_nat]
            _ = s.sum id := hdecomp
            _ = C * p ^ (k + 1) + q ^ B' := hsum
        have hC_mul : C * p ^ (k + 1) = p ^ (k + 1) + (C - 1) * p ^ (k + 1) := by
          calc C * p ^ (k + 1) = (1 + (C - 1)) * p ^ (k + 1) := by congr 1; omega
            _ = p ^ (k + 1) + (C - 1) * p ^ (k + 1) := by ring
        omega
      have hser_sub_gamma : ((s.erase x₀ : Finset ℕ) : Set ℕ) ⊆ Gamma p q := fun y hy =>
        hs (Finset.mem_erase.1 hy).2
      have hser_ant : IsAntichain (· ∣ ·) ((s.erase x₀ : Finset ℕ) : Set ℕ) :=
        hant.subset (Finset.erase_subset x₀ s)
      have hser_bound : ∀ y ∈ s.erase x₀, ∀ i l : ℕ, y = p ^ i * q ^ l → i ≤ k := by
        intro y hy i l hy_eq
        rcases Finset.mem_erase.1 hy with ⟨hy_ne, hy_s⟩
        have hi_le : i ≤ k + 1 := hbound y hy_s i l hy_eq
        have hi_ne : i ≠ k + 1 := by
          intro hi_eq
          apply hy_ne
          exact (antichain_eq_of_eq_p_exp hp1 hq1 hcop hant hx₀ hy_s
            (by simpa [hi₀_eq] using hx₀_eq) (by simpa [hi_eq] using hy_eq)).symm
        omega
      have hqv_dvd_ser : q ^ v ∣ (s.erase x₀).sum id := by
        rw [hsum_er_eq, hC_sub_eq]
        have hdvd1 : q ^ v ∣ q ^ v * d * p ^ (k + 1) := by
          rw [mul_assoc]; exact dvd_mul_right _ _
        have hdvd2 : q ^ v ∣ q ^ B' := Nat.pow_dvd_pow q hv_lt_B.le
        exact Nat.dvd_add hdvd1 hdvd2
      have hqv_all : ∀ y ∈ s.erase x₀, q ^ v ∣ y :=
        antichain_dvd_sum_q hp1 hq1 hcop hser_sub_gamma hser_ant v hqv_dvd_ser
      obtain ⟨s'', hs''_gam, hs''_ant, hs''_bnd, hs''_sum⟩ :=
        antichain_div_q_pow hp1 hq1 hcop hser_sub_gamma hser_ant hqv_all hser_bound
      have hs''_sum_eq : s''.sum id = (p * d) * p ^ k + q ^ (B' - v) := by
        have hmul : s''.sum id * q ^ v = ((p * d) * p ^ k + q ^ (B' - v)) * q ^ v := by
          calc s''.sum id * q ^ v
              = (s.erase x₀).sum id := hs''_sum
            _ = (q ^ v * d) * p ^ (k + 1) + q ^ B' := by rw [hsum_er_eq, hC_sub_eq]
            _ = (p * d) * p ^ k * q ^ v + q ^ (B' - v) * q ^ v := by
                rw [pow_succ', ← pow_add q (B' - v) v, Nat.sub_add_cancel hv_lt_B.le]
                ring
            _ = ((p * d) * p ^ k + q ^ (B' - v)) * q ^ v := by ring
        exact Nat.eq_of_mul_eq_mul_right hqv_pos hmul
      have hq_n_pd : ¬(q ∣ p * d) := by
        intro hd
        rcases hq_prime.dvd_mul.1 hd with hqp' | hqd
        · have : q ≤ 1 := Nat.le_of_dvd (by norm_num) (Nat.dvd_gcd hqp' dvd_rfl |> fun h => by
            rwa [hcop.gcd_eq_one] at h)
          omega
        · exact hnd hqd
      have hpd_lt : p * (p * d) * p ^ k < (p - 1) * q ^ (B' - v) := by
        have hmul : p * (p * d) * p ^ k * q ^ v < (p - 1) * q ^ (B' - v) * q ^ v := by
          calc p * (p * d) * p ^ k * q ^ v
              = p * (C - 1) * p ^ (k + 1) := by
                rw [hC_sub_eq, pow_succ']
                ring
            _ < p * C * p ^ (k + 1) := by
                have hpk1_pos : 0 < p ^ (k + 1) := pow_pos (by omega) _
                have h1 : p * (C - 1) < p * C := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
                exact Nat.mul_lt_mul_of_pos_right h1 hpk1_pos
            _ < (p - 1) * q ^ B' := hlt
            _ = (p - 1) * q ^ (B' - v) * q ^ v := by
                rw [mul_assoc, ← pow_add q (B' - v) v, Nat.sub_add_cancel hv_lt_B.le]
        exact Nat.lt_of_mul_lt_mul_right hmul
      exact ih (p * d) (B' - v) hq_n_pd (dvd_mul_right p d) (by nlinarith) hpd_lt
        s'' hs''_gam hs''_ant hs''_bnd hs''_sum_eq
    · have hbound_k : ∀ x ∈ s, ∀ i l : ℕ, x = p ^ i * q ^ l → i ≤ k := by
        intro x hx i l hx_eq
        have hi_le : i ≤ k + 1 := hbound x hx i l hx_eq
        have hi_ne : i ≠ k + 1 := by
          intro hi_eq
          apply hex
          refine ⟨x, hx, ?_⟩
          rw [hx_eq, hi_eq]
          exact dvd_mul_right _ _
        omega
      have hsum_k : s.sum id = (p * C) * p ^ k + q ^ B' := by
        calc s.sum id = C * p ^ (k + 1) + q ^ B' := hsum
          _ = (p * C) * p ^ k + q ^ B' := by rw [pow_succ']; ring
      have hq_n_pC : ¬(q ∣ p * C) := by
        intro hd
        rcases hq_prime.dvd_mul.1 hd with hqp' | hqC'
        · have : q ∣ Nat.gcd p q := Nat.dvd_gcd hqp' dvd_rfl
          rw [hcop.gcd_eq_one] at this
          have := Nat.le_of_dvd (by norm_num) this
          omega
        · exact hqC hqC'
      have hpC_lt : p * (p * C) * p ^ k < (p - 1) * q ^ B' := by
        calc p * (p * C) * p ^ k = p * C * p ^ (k + 1) := by rw [pow_succ']; ring
          _ < (p - 1) * q ^ B' := hlt
      exact ih (p * C) B' hq_n_pC (dvd_mul_right p C) (by nlinarith) hpC_lt
        s hs hant hbound_k hsum_k

lemma not_representable_top_two_levels {p q a B u₁ : ℕ}
    (hp : 2 ≤ p) (hq_prime : Nat.Prime q) (hcop : Nat.Coprime p q)
    (ha : 1 ≤ a) (hu₁ : 0 < u₁) (hnd_u₁ : ¬(q ∣ u₁))
    (hlow : p * u₁ * p ^ a < (p - 1) * q ^ B)
    (hhigh : u₁ * p ^ a + q ^ B < p ^ (a + 2))
    (hB_ge : ∀ l : ℕ, q ^ l < p ^ 2 → l + 1 ≤ B)
    (htop : ∀ M L₀ : ℕ, 0 < M → M < p ^ 2 → q ^ L₀ ≤ M →
      (M = q ^ L₀ ∨ M = p * q ^ L₀ ∨ ∃ l₁ < L₀, M = p * q ^ l₁ + q ^ L₀) →
      (q : ℤ) ^ (L₀ + 1) ∣ (u₁ : ℤ) - (M : ℤ) → M < u₁) :
    ¬ Representable p q (u₁ * p ^ a + q ^ B) := by
  have hp1 : 1 < p := by omega
  have hq : 2 ≤ q := hq_prime.two_le
  have hq1 : 1 < q := by omega
  rintro ⟨s, hs, hant, hsum⟩
  have hbound_all : ∀ x ∈ s, ∀ i l : ℕ, x = p ^ i * q ^ l → i ≤ a + 1 := by
    intro x hx i l hx_eq
    by_contra hi_gt
    have hi_ge : a + 2 ≤ i := by omega
    have h1 : p ^ (a + 2) ≤ x := by
      rw [hx_eq]
      calc p ^ (a + 2) ≤ p ^ i := Nat.pow_le_pow_right (by omega) hi_ge
        _ = p ^ i * 1 := (mul_one _).symm
        _ ≤ p ^ i * q ^ l := Nat.mul_le_mul_left _ (Nat.one_le_pow l q (by omega))
    have h2 : x ≤ s.sum id := Finset.single_le_sum (f := id) (fun y _ => Nat.zero_le y) hx
    omega
  let s_hi := s.filter (fun x => p ^ a ∣ x)
  let s_lo := s.filter (fun x => ¬(p ^ a ∣ x))
  have hs_split : s_hi.sum id + s_lo.sum id = s.sum id :=
    Finset.sum_filter_add_sum_filter_not s (fun x => p ^ a ∣ x) id
  have hlo_bound : ∀ x ∈ s_lo, ∀ i l : ℕ, x = p ^ i * q ^ l → i ≤ a - 1 := by
    intro x hx i l hx_eq
    have hx_mem := Finset.mem_filter.1 hx
    have hi_not : ¬(a ≤ i) := by
      intro hle
      apply hx_mem.2
      rw [hx_eq]
      exact (Nat.pow_dvd_pow p hle).trans (dvd_mul_right _ _)
    omega
  have hlo_gam : (s_lo : Set ℕ) ⊆ Gamma p q := fun x hx => hs (Finset.mem_filter.1 hx).1
  have hlo_ant : IsAntichain (· ∣ ·) (s_lo : Set ℕ) :=
    hant.subset (Finset.filter_subset _ _)
  have hq_n_pu₁ : ¬(q ∣ p * u₁) := by
    intro hd
    rcases hq_prime.dvd_mul.1 hd with hqp' | hqu
    · have : q ∣ Nat.gcd p q := Nat.dvd_gcd hqp' dvd_rfl
      rw [hcop.gcd_eq_one] at this
      have := Nat.le_of_dvd (by norm_num) this
      omega
    · exact hnd_u₁ hqu
  rcases s_hi.eq_empty_or_nonempty with hemp | hne_hi
  · rw [hemp, Finset.sum_empty, zero_add] at hs_split
    have hlo_sum : s_lo.sum id = (p * u₁) * p ^ (a - 1) + q ^ B := by
      rw [hs_split, hsum]
      have hpa : p ^ a = p * p ^ (a - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel ha]
      rw [hpa]
      ring
    have hlt_lo : p * (p * u₁) * p ^ (a - 1) < (p - 1) * q ^ B := by
      have hpa : p ^ a = p * p ^ (a - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel ha]
      calc p * (p * u₁) * p ^ (a - 1) = p * u₁ * (p * p ^ (a - 1)) := by ring
        _ = p * u₁ * p ^ a := by rw [← hpa]
        _ < (p - 1) * q ^ B := hlow
    exact no_antichain_bounded_p_exp_of_descent hp hq_prime hcop (a - 1) (p * u₁) B
      hq_n_pu₁ (dvd_mul_right p u₁) (by nlinarith) hlt_lo s_lo hlo_gam hlo_ant hlo_bound hlo_sum
  · have hhi_dvd : ∀ x ∈ s_hi, p ^ a ∣ x := fun x hx => (Finset.mem_filter.1 hx).2
    have hhi_exp : ∀ x ∈ s_hi, ∃ d l : ℕ, d ≤ 1 ∧ x = p ^ (a + d) * q ^ l := by
      intro x hx
      have hx_mem := Finset.mem_filter.1 hx
      obtain ⟨i, l, hx_eq⟩ := hs hx_mem.1
      have hi_le : i ≤ a + 1 := hbound_all x hx_mem.1 i l hx_eq
      have hi_ge : a ≤ i := by
        have hx_dvd : p ^ a * q ^ 0 ∣ p ^ i * q ^ l := by
          simpa [hx_eq] using hx_mem.2
        exact ((pow_mul_pow_dvd_iff hp1 hq1 hcop a 0 i l).1 hx_dvd).1
      refine ⟨i - a, l, by omega, ?_⟩
      rw [hx_eq, Nat.add_sub_cancel' hi_ge]
    -- Factor `p^a` out of `s_hi`: split `s_hi` into `i = a` and `i = a + 1`, each at most 1 element
    let s_a := s_hi.filter (fun x => ¬(p ^ (a + 1) ∣ x))
    let s_a1 := s_hi.filter (fun x => p ^ (a + 1) ∣ x)
    have hcard_a : s_a.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x₁ hx₁ x₂ hx₂
      have hx₁_m := Finset.mem_filter.1 hx₁
      have hx₂_m := Finset.mem_filter.1 hx₂
      obtain ⟨d₁, l₁, hd₁, hx₁_eq⟩ := hhi_exp x₁ hx₁_m.1
      obtain ⟨d₂, l₂, hd₂, hx₂_eq⟩ := hhi_exp x₂ hx₂_m.1
      have hd₁0 : d₁ = 0 := by
        by_contra hd1
        have hd1' : d₁ = 1 := by omega
        apply hx₁_m.2
        rw [hx₁_eq, hd1']
        exact dvd_mul_right _ _
      have hd₂0 : d₂ = 0 := by
        by_contra hd2
        have hd2' : d₂ = 1 := by omega
        apply hx₂_m.2
        rw [hx₂_eq, hd2']
        exact dvd_mul_right _ _
      exact antichain_eq_of_eq_p_exp hp1 hq1 hcop hant
        (Finset.mem_filter.1 hx₁_m.1).1 (Finset.mem_filter.1 hx₂_m.1).1
        (by simpa [hd₁0] using hx₁_eq) (by simpa [hd₂0] using hx₂_eq)
    have hcard_a1 : s_a1.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro x₁ hx₁ x₂ hx₂
      have hx₁_m := Finset.mem_filter.1 hx₁
      have hx₂_m := Finset.mem_filter.1 hx₂
      obtain ⟨d₁, l₁, hd₁, hx₁_eq⟩ := hhi_exp x₁ hx₁_m.1
      obtain ⟨d₂, l₂, hd₂, hx₂_eq⟩ := hhi_exp x₂ hx₂_m.1
      have hd₁1 : d₁ = 1 := by
        by_contra hd0
        have hd0' : d₁ = 0 := by omega
        have hx₁_dvd : p ^ (a + 1) * q ^ 0 ∣ p ^ (a + 0) * q ^ l₁ := by
          simpa [hx₁_eq, hd0'] using hx₁_m.2
        have := ((pow_mul_pow_dvd_iff hp1 hq1 hcop (a + 1) 0 a l₁).1 hx₁_dvd).1
        omega
      have hd₂1 : d₂ = 1 := by
        by_contra hd0
        have hd0' : d₂ = 0 := by omega
        have hx₂_dvd : p ^ (a + 1) * q ^ 0 ∣ p ^ (a + 0) * q ^ l₂ := by
          simpa [hx₂_eq, hd0'] using hx₂_m.2
        have := ((pow_mul_pow_dvd_iff hp1 hq1 hcop (a + 1) 0 a l₂).1 hx₂_dvd).1
        omega
      exact antichain_eq_of_eq_p_exp hp1 hq1 hcop hant
        (Finset.mem_filter.1 hx₁_m.1).1 (Finset.mem_filter.1 hx₂_m.1).1
        (by simpa [hd₁1] using hx₁_eq) (by simpa [hd₂1] using hx₂_eq)
    have hhi_split : s_a1.sum id + s_a.sum id = s_hi.sum id :=
      Finset.sum_filter_add_sum_filter_not s_hi (fun x => p ^ (a + 1) ∣ x) id
    -- Extract M and L₀ (max q-exponent in s_hi) such that s_hi.sum id = M * p^a and every x in s_hi has l ≤ L₀
    have h_hi_repr : ∃ M L₀ : ℕ, 0 < M ∧ s_hi.sum id = M * p ^ a ∧ q ^ L₀ ≤ M ∧
        (M = q ^ L₀ ∨ M = p * q ^ L₀ ∨ ∃ l₁ < L₀, M = p * q ^ l₁ + q ^ L₀) ∧
        (∃ x_max ∈ s_hi, ∃ i_max : ℕ, x_max = p ^ i_max * q ^ L₀) := by
      rcases s_a.eq_empty_or_nonempty with ha_emp | ⟨xa, hxa⟩
      · rcases s_a1.eq_empty_or_nonempty with ha1_emp | ⟨xa1, hxa1⟩
        · obtain ⟨z, hz⟩ := hne_hi
          by_cases hzd : p ^ (a + 1) ∣ z
          · have : z ∈ s_a1 := Finset.mem_filter.2 ⟨hz, hzd⟩
            rw [ha1_emp] at this; exact absurd this (Finset.notMem_empty _)
          · have : z ∈ s_a := Finset.mem_filter.2 ⟨hz, hzd⟩
            rw [ha_emp] at this; exact absurd this (Finset.notMem_empty _)
        · have hs_a1_eq : s_a1 = {xa1} := finset_eq_singleton_of_card_le_one hcard_a1 hxa1
          have hxa1_hi := (Finset.mem_filter.1 hxa1).1
          obtain ⟨d, l, hd, hxa1_eq⟩ := hhi_exp xa1 hxa1_hi
          have hd1 : d = 1 := by
            by_contra hd0
            have hd0' : d = 0 := by omega
            have hdvd : p ^ (a + 1) * q ^ 0 ∣ p ^ (a + 0) * q ^ l := by
              simpa [hxa1_eq, hd0'] using (Finset.mem_filter.1 hxa1).2
            have := ((pow_mul_pow_dvd_iff hp1 hq1 hcop (a + 1) 0 a l).1 hdvd).1
            omega
          refine ⟨p * q ^ l, l, by positivity, ?_, Nat.le_mul_of_pos_left _ (by omega),
            Or.inr (Or.inl rfl), ⟨xa1, hxa1_hi, a + 1, by simpa [hd1] using hxa1_eq⟩⟩
          rw [← hhi_split, ha_emp, Finset.sum_empty, add_zero, hs_a1_eq, Finset.sum_singleton,
            id, hxa1_eq, hd1, pow_succ']
          ring
      · have hs_a_eq : s_a = {xa} := finset_eq_singleton_of_card_le_one hcard_a hxa
        have hxa_hi := (Finset.mem_filter.1 hxa).1
        obtain ⟨da, la, hda, hxa_eq⟩ := hhi_exp xa hxa_hi
        have hda0 : da = 0 := by
          by_contra hd1
          have hd1' : da = 1 := by omega
          apply (Finset.mem_filter.1 hxa).2
          rw [hxa_eq, hd1']; exact dvd_mul_right _ _
        rcases s_a1.eq_empty_or_nonempty with ha1_emp | ⟨xa1, hxa1⟩
        · refine ⟨q ^ la, la, pow_pos (by omega) _, ?_, le_rfl,
            Or.inl rfl, ⟨xa, hxa_hi, a, by simpa [hda0] using hxa_eq⟩⟩
          rw [← hhi_split, ha1_emp, Finset.sum_empty, zero_add, hs_a_eq, Finset.sum_singleton,
            id, hxa_eq, hda0, add_zero]
          ring
        · have hs_a1_eq : s_a1 = {xa1} := finset_eq_singleton_of_card_le_one hcard_a1 hxa1
          have hxa1_hi := (Finset.mem_filter.1 hxa1).1
          obtain ⟨da1, la1, hda1, hxa1_eq⟩ := hhi_exp xa1 hxa1_hi
          have hda1_eq : da1 = 1 := by
            by_contra hd0
            have hd0' : da1 = 0 := by omega
            have hdvd : p ^ (a + 1) * q ^ 0 ∣ p ^ (a + 0) * q ^ la1 := by
              simpa [hxa1_eq, hd0'] using (Finset.mem_filter.1 hxa1).2
            have := ((pow_mul_pow_dvd_iff hp1 hq1 hcop (a + 1) 0 a la1).1 hdvd).1
            omega
          have hla_gt : la1 < la := by
            by_contra hle
            have hle' : la ≤ la1 := by omega
            have hne : xa ≠ xa1 := fun heq => by
              apply (Finset.mem_filter.1 hxa).2
              rw [heq]; exact (Finset.mem_filter.1 hxa1).2
            have hdvd := (pow_mul_pow_dvd_iff hp1 hq1 hcop a la (a + 1) la1).2 ⟨by omega, hle'⟩
            have hxa' : xa = p ^ a * q ^ la := by simpa [hda0] using hxa_eq
            have hxa1' : xa1 = p ^ (a + 1) * q ^ la1 := by simpa [hda1_eq] using hxa1_eq
            rw [← hxa', ← hxa1'] at hdvd
            exact hant (Finset.mem_filter.1 hxa_hi).1 (Finset.mem_filter.1 hxa1_hi).1 hne hdvd
          refine ⟨p * q ^ la1 + q ^ la, la, by positivity, ?_, Nat.le_add_left _ _,
            Or.inr (Or.inr ⟨la1, hla_gt, rfl⟩), ⟨xa, hxa_hi, a, by simpa [hda0] using hxa_eq⟩⟩
          rw [← hhi_split, hs_a1_eq, hs_a_eq, Finset.sum_singleton, Finset.sum_singleton,
            id, id, hxa1_eq, hda1_eq, hxa_eq, hda0, add_zero, pow_succ']
          ring
    obtain ⟨M, L₀, hM_pos, hhi_sum, hqL_le_M, hM_form, ⟨x_max, hx_max_hi, i_max, hx_max_eq⟩⟩ := h_hi_repr
    have hM_lt_p2 : M < p ^ 2 := by
      have h1 : M * p ^ a = s_hi.sum id := hhi_sum.symm
      have h2 : s_hi.sum id ≤ s.sum id := by omega
      have h3 : M * p ^ a < p ^ 2 * p ^ a := by
        rw [h1]
        calc s_hi.sum id ≤ s.sum id := h2
          _ = u₁ * p ^ a + q ^ B := hsum
          _ < p ^ (a + 2) := hhigh
          _ = p ^ 2 * p ^ a := by rw [pow_add]; ring
      exact Nat.lt_of_mul_lt_mul_right h3
    have hqL_lt_p2 : q ^ L₀ < p ^ 2 := lt_of_le_of_lt hqL_le_M hM_lt_p2
    have hL₀_succ_le_B : L₀ + 1 ≤ B := hB_ge L₀ hqL_lt_p2
    have hi_max_ge : a ≤ i_max := by
      have hdvd : p ^ a * q ^ 0 ∣ p ^ i_max * q ^ L₀ := by
        simpa [hx_max_eq] using hhi_dvd x_max hx_max_hi
      exact ((pow_mul_pow_dvd_iff hp1 hq1 hcop a 0 i_max L₀).1 hdvd).1
    have hlo_q_dvd : ∀ y ∈ s_lo, q ^ (L₀ + 1) ∣ id y := by
      intro y hy
      have hy_m := Finset.mem_filter.1 hy
      obtain ⟨iy, ly, hy_eq⟩ := hs hy_m.1
      have hiy_lt : iy < a := by
        have := hlo_bound y hy iy ly hy_eq
        omega
      have hne : y ≠ x_max := by
        intro heq
        apply hy_m.2
        rw [heq]
        exact hhi_dvd x_max hx_max_hi
      have hly_ge : L₀ + 1 ≤ ly := by
        by_contra hly_not
        have hly_le : ly ≤ L₀ := by omega
        have hdvd := (pow_mul_pow_dvd_iff hp1 hq1 hcop iy ly i_max L₀).2 ⟨by omega, hly_le⟩
        rw [← hy_eq, ← hx_max_eq] at hdvd
        exact hant hy_m.1 (Finset.mem_filter.1 hx_max_hi).1 hne hdvd
      change q ^ (L₀ + 1) ∣ y
      rw [hy_eq]
      exact (Nat.pow_dvd_pow q hly_ge).trans (dvd_mul_left _ _)
    have hqL_dvd_lo : q ^ (L₀ + 1) ∣ s_lo.sum id := Finset.dvd_sum hlo_q_dvd
    have hz_lo : ((s_lo.sum id : ℕ) : ℤ) = ((u₁ : ℤ) - (M : ℤ)) * (p : ℤ) ^ a + (q : ℤ) ^ B := by
      have hnat : M * p ^ a + s_lo.sum id = u₁ * p ^ a + q ^ B := by
        rw [← hhi_sum, hs_split, hsum]
      have hz : ((M * p ^ a + s_lo.sum id : ℕ) : ℤ) = ((u₁ * p ^ a + q ^ B : ℕ) : ℤ) :=
        congrArg Nat.cast hnat
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow] at hz
      linarith
    have hqL_dvd_B : (q : ℤ) ^ (L₀ + 1) ∣ (q : ℤ) ^ B := by
      exact_mod_cast Nat.pow_dvd_pow q hL₀_succ_le_B
    have hqL_dvd_lo_z : (q : ℤ) ^ (L₀ + 1) ∣ ((s_lo.sum id : ℕ) : ℤ) := by exact_mod_cast hqL_dvd_lo
    have hqL_dvd_prod : (q : ℤ) ^ (L₀ + 1) ∣ ((u₁ : ℤ) - (M : ℤ)) * (p : ℤ) ^ a := by
      have h1 := Int.dvd_sub hqL_dvd_lo_z hqL_dvd_B
      have h2 : ((s_lo.sum id : ℕ) : ℤ) - (q : ℤ) ^ B = ((u₁ : ℤ) - (M : ℤ)) * (p : ℤ) ^ a := by
        linarith
      rwa [h2] at h1
    have hcop_z : IsCoprime ((q : ℤ) ^ (L₀ + 1)) ((p : ℤ) ^ a) := by
      exact_mod_cast (hcop.symm.pow (L₀ + 1) a).isCoprime
    have hqL_dvd_diff : (q : ℤ) ^ (L₀ + 1) ∣ (u₁ : ℤ) - (M : ℤ) :=
      hcop_z.dvd_of_dvd_mul_right hqL_dvd_prod
    have hM_lt_u₁ : M < u₁ := htop M L₀ hM_pos hM_lt_p2 hqL_le_M hM_form hqL_dvd_diff
    have hdiff_pos : 0 < u₁ - M := by omega
    obtain ⟨v, d, hd_pos, hnd_d, hdiff_eq⟩ := factor_out_prime_pow hq (u₁ - M) hdiff_pos
    have hu₁_lt_qB : u₁ < q ^ B := by
      have h1 : p * u₁ ≤ p * u₁ * p ^ a := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
      have h2 : p * u₁ < p * q ^ B := by
        calc p * u₁ ≤ p * u₁ * p ^ a := h1
          _ < (p - 1) * q ^ B := hlow
          _ ≤ p * q ^ B := Nat.mul_le_mul_right _ (by omega)
      exact Nat.lt_of_mul_lt_mul_left h2
    have hqv_lt_qB : q ^ v < q ^ B := by
      have hle : q ^ v ≤ u₁ - M := by
        calc q ^ v = q ^ v * 1 := (mul_one _).symm
          _ ≤ q ^ v * d := Nat.mul_le_mul_left _ hd_pos
          _ = u₁ - M := hdiff_eq.symm
      omega
    have hv_lt_B : v < B := (Nat.pow_lt_pow_iff_right hq1).1 hqv_lt_qB
    have hqv_pos : 0 < q ^ v := pow_pos (by omega) v
    have hlo_sum_eq : s_lo.sum id = (u₁ - M) * p ^ a + q ^ B := by
      have hnat : M * p ^ a + s_lo.sum id = u₁ * p ^ a + q ^ B := by
        rw [← hhi_sum, hs_split, hsum]
      have huM : u₁ * p ^ a = M * p ^ a + (u₁ - M) * p ^ a := by
        calc u₁ * p ^ a = (M + (u₁ - M)) * p ^ a := by congr 1; omega
          _ = M * p ^ a + (u₁ - M) * p ^ a := by ring
      omega
    have hqv_dvd_lo : q ^ v ∣ s_lo.sum id := by
      rw [hlo_sum_eq, hdiff_eq]
      have hdvd1 : q ^ v ∣ q ^ v * d * p ^ a := by rw [mul_assoc]; exact dvd_mul_right _ _
      have hdvd2 : q ^ v ∣ q ^ B := Nat.pow_dvd_pow q hv_lt_B.le
      exact Nat.dvd_add hdvd1 hdvd2
    have hqv_all : ∀ y ∈ s_lo, q ^ v ∣ y :=
      antichain_dvd_sum_q hp1 hq1 hcop hlo_gam hlo_ant v hqv_dvd_lo
    obtain ⟨s', hs'_gam, hs'_ant, hs'_bnd, hs'_sum⟩ :=
      antichain_div_q_pow hp1 hq1 hcop hlo_gam hlo_ant hqv_all hlo_bound
    have hs'_sum_eq : s'.sum id = (p * d) * p ^ (a - 1) + q ^ (B - v) := by
      have hpa : p ^ a = p * p ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
      have hmul : s'.sum id * q ^ v = ((p * d) * p ^ (a - 1) + q ^ (B - v)) * q ^ v := by
        calc s'.sum id * q ^ v
            = s_lo.sum id := hs'_sum
          _ = (q ^ v * d) * p ^ a + q ^ B := by rw [hlo_sum_eq, hdiff_eq]
          _ = (p * d) * p ^ (a - 1) * q ^ v + q ^ (B - v) * q ^ v := by
              rw [hpa, ← pow_add q (B - v) v, Nat.sub_add_cancel hv_lt_B.le]
              ring
          _ = ((p * d) * p ^ (a - 1) + q ^ (B - v)) * q ^ v := by ring
      exact Nat.eq_of_mul_eq_mul_right hqv_pos hmul
    have hq_n_pd : ¬(q ∣ p * d) := by
      intro hd
      rcases hq_prime.dvd_mul.1 hd with hqp' | hqd
      · have : q ∣ Nat.gcd p q := Nat.dvd_gcd hqp' dvd_rfl
        rw [hcop.gcd_eq_one] at this
        have := Nat.le_of_dvd (by norm_num) this
        omega
      · exact hnd_d hqd
    have hpd_lt : p * (p * d) * p ^ (a - 1) < (p - 1) * q ^ (B - v) := by
      have hpa : p ^ a = p * p ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
      have hmul : p * (p * d) * p ^ (a - 1) * q ^ v < (p - 1) * q ^ (B - v) * q ^ v := by
        calc p * (p * d) * p ^ (a - 1) * q ^ v
            = p * (u₁ - M) * p ^ a := by rw [hdiff_eq, hpa]; ring
          _ < p * u₁ * p ^ a := by
              have hpa_pos : 0 < p ^ a := pow_pos (by omega) a
              have h1 : p * (u₁ - M) < p * u₁ := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
              exact Nat.mul_lt_mul_of_pos_right h1 hpa_pos
          _ < (p - 1) * q ^ B := hlow
          _ = (p - 1) * q ^ (B - v) * q ^ v := by
              rw [mul_assoc, ← pow_add q (B - v) v, Nat.sub_add_cancel hv_lt_B.le]
      exact Nat.lt_of_mul_lt_mul_right hmul
    exact no_antichain_bounded_p_exp_of_descent hp hq_prime hcop (a - 1) (p * d) (B - v)
      hq_n_pd (dvd_mul_right p d) (by nlinarith) hpd_lt s' hs'_gam hs'_ant hs'_bnd hs'_sum_eq

theorem not_representable_5_2_family {a B : ℕ} (ha : 1 ≤ a)
    (h1 : 55 * 5 ^ a < 4 * 2 ^ B) (h2 : 4 * 2 ^ B < 56 * 5 ^ a) :
    ¬ Representable 5 2 (11 * 5 ^ a + 2 ^ B) := by
  have hlow : 5 * 11 * 5 ^ a < (5 - 1) * 2 ^ B := by simpa using h1
  have hhigh : 11 * 5 ^ a + 2 ^ B < 5 ^ (a + 2) := by
    have h4 : 4 * (11 * 5 ^ a + 2 ^ B) < 4 * 5 ^ (a + 2) := by
      calc 4 * (11 * 5 ^ a + 2 ^ B) = 44 * 5 ^ a + 4 * 2 ^ B := by ring
        _ < 44 * 5 ^ a + 56 * 5 ^ a := Nat.add_lt_add_left h2 _
        _ = 4 * (25 * 5 ^ a) := by ring
        _ = 4 * 5 ^ (a + 2) := by rw [pow_add]; ring
    exact Nat.lt_of_mul_lt_mul_left h4
  have hB_ge : ∀ l : ℕ, 2 ^ l < 5 ^ 2 → l + 1 ≤ B := by
    intro l hl
    have hl_le : l ≤ 4 := by
      by_contra h
      have hl5 : 5 ≤ l := by omega
      have : 2 ^ 5 ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl5
      omega
    have hpow5 : 1 ≤ 5 ^ a := Nat.one_le_pow a 5 (by norm_num)
    have hB_lt : 13 < 2 ^ B := by nlinarith
    have hB4 : 4 ≤ B := by
      by_contra h
      have hB3 : B ≤ 3 := by omega
      have : 2 ^ B ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hB3
      omega
    by_cases ha1 : a = 1
    · subst ha1
      have hB_2 : 275 < 4 * 2 ^ B := by omega
      have hB7 : 7 ≤ B := by
        by_contra h
        have hB6 : B ≤ 6 := by omega
        have : 2 ^ B ≤ 2 ^ 6 := Nat.pow_le_pow_right (by norm_num) hB6
        omega
      omega
    · have ha2 : 2 ≤ a := by omega
      have h52 : 25 ≤ 5 ^ a := by
        calc 25 = 5 ^ 2 := by norm_num
          _ ≤ 5 ^ a := Nat.pow_le_pow_right (by norm_num) ha2
      have hB_big : 1375 < 4 * 2 ^ B := by nlinarith
      have hB9 : 9 ≤ B := by
        by_contra h
        have hB8 : B ≤ 8 := by omega
        have : 2 ^ B ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hB8
        omega
      omega
  refine not_representable_top_two_levels (by norm_num) Nat.prime_two (by decide)
    ha (by norm_num) (by decide) hlow hhigh hB_ge ?_
  intro M L₀ hM_pos hM_lt hqL_le hM_form hdvd
  have hL₀_le : L₀ ≤ 4 := by
    by_contra h
    have hL5 : 5 ≤ L₀ := by omega
    have : 2 ^ 5 ≤ 2 ^ L₀ := Nat.pow_le_pow_right (by norm_num) hL5
    omega
  by_contra hM_ge
  have hM_ge' : 11 ≤ M := by omega
  have hdvd' : (2 ^ (L₀ + 1) : ℤ) ∣ (11 : ℤ) - (M : ℤ) := hdvd
  rcases hM_form with rfl | rfl | ⟨l₁, hl₁, rfl⟩
  · interval_cases L₀; all_goals omega
  · interval_cases L₀; all_goals omega
  · interval_cases L₀
    all_goals first | omega | (interval_cases l₁ <;> omega)

theorem not_representable_9_2_family {a B : ℕ} (ha : 1 ≤ a)
    (h1 : 279 * 9 ^ a < 8 * 2 ^ B) (h2 : 8 * 2 ^ B < 400 * 9 ^ a) :
    ¬ Representable 9 2 (31 * 9 ^ a + 2 ^ B) := by
  have hlow : 9 * 31 * 9 ^ a < (9 - 1) * 2 ^ B := by simpa using h1
  have hhigh : 31 * 9 ^ a + 2 ^ B < 9 ^ (a + 2) := by
    have h8 : 8 * (31 * 9 ^ a + 2 ^ B) < 8 * 9 ^ (a + 2) := by
      calc 8 * (31 * 9 ^ a + 2 ^ B) = 248 * 9 ^ a + 8 * 2 ^ B := by ring
        _ < 248 * 9 ^ a + 400 * 9 ^ a := Nat.add_lt_add_left h2 _
        _ = 8 * (81 * 9 ^ a) := by ring
        _ = 8 * 9 ^ (a + 2) := by rw [pow_add]; ring
    exact Nat.lt_of_mul_lt_mul_left h8
  have hB_ge : ∀ l : ℕ, 2 ^ l < 9 ^ 2 → l + 1 ≤ B := by
    intro l hl
    have hl_le : l ≤ 6 := by
      by_contra h
      have hl7 : 7 ≤ l := by omega
      have : 2 ^ 7 ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl7
      omega
    have hpow9 : 9 ≤ 9 ^ a := by
      calc 9 = 9 ^ 1 := by norm_num
        _ ≤ 9 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    have hB_big : 2511 < 8 * 2 ^ B := by nlinarith
    have hB9 : 9 ≤ B := by
      by_contra h
      have hB8 : B ≤ 8 := by omega
      have : 2 ^ B ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hB8
      omega
    omega
  refine not_representable_top_two_levels (by norm_num) Nat.prime_two (by decide)
    ha (by norm_num) (by decide) hlow hhigh hB_ge ?_
  intro M L₀ hM_pos hM_lt hqL_le hM_form hdvd
  have hL₀_le : L₀ ≤ 6 := by
    by_contra h
    have hL7 : 7 ≤ L₀ := by omega
    have : 2 ^ 7 ≤ 2 ^ L₀ := Nat.pow_le_pow_right (by norm_num) hL7
    omega
  by_contra hM_ge
  have hM_ge' : 31 ≤ M := by omega
  have hdvd' : (2 ^ (L₀ + 1) : ℤ) ∣ (31 : ℤ) - (M : ℤ) := hdvd
  rcases hM_form with rfl | rfl | ⟨l₁, hl₁, rfl⟩
  · interval_cases L₀; all_goals omega
  · interval_cases L₀; all_goals omega
  · interval_cases L₀
    all_goals first | omega | (interval_cases l₁ <;> omega)

theorem not_representable_5_3_family {a B : ℕ} (ha : 1 ≤ a)
    (h1 : 5 * 5 ^ a < 3 ^ B) (h2 : 3 ^ B < 21 * 5 ^ a) :
    ¬ Representable 5 3 (4 * 5 ^ a + 3 ^ B) := by
  have hlow : 5 * 4 * 5 ^ a < (5 - 1) * 3 ^ B := by nlinarith
  have hhigh : 4 * 5 ^ a + 3 ^ B < 5 ^ (a + 2) := by
    calc 4 * 5 ^ a + 3 ^ B < 4 * 5 ^ a + 21 * 5 ^ a := Nat.add_lt_add_left h2 _
      _ = 25 * 5 ^ a := by ring
      _ = 5 ^ (a + 2) := by rw [pow_add]; ring
  have hB_ge : ∀ l : ℕ, 3 ^ l < 5 ^ 2 → l + 1 ≤ B := by
    intro l hl
    have hl_le : l ≤ 2 := by
      by_contra h
      have hl3 : 3 ≤ l := by omega
      have : 3 ^ 3 ≤ 3 ^ l := Nat.pow_le_pow_right (by norm_num) hl3
      omega
    have hpow5 : 5 ≤ 5 ^ a := by
      calc 5 = 5 ^ 1 := by norm_num
        _ ≤ 5 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    have hB_big : 25 < 3 ^ B := by nlinarith
    have hB3 : 3 ≤ B := by
      by_contra h
      have hB2 : B ≤ 2 := by omega
      have : 3 ^ B ≤ 3 ^ 2 := Nat.pow_le_pow_right (by norm_num) hB2
      omega
    omega
  refine not_representable_top_two_levels (by norm_num) (by decide) (by decide)
    ha (by norm_num) (by decide) hlow hhigh hB_ge ?_
  intro M L₀ hM_pos hM_lt hqL_le hM_form hdvd
  have hL₀_le : L₀ ≤ 2 := by
    by_contra h
    have hL3 : 3 ≤ L₀ := by omega
    have : 3 ^ 3 ≤ 3 ^ L₀ := Nat.pow_le_pow_right (by norm_num) hL3
    omega
  by_contra hM_ge
  have hM_ge' : 4 ≤ M := by omega
  have hdvd' : (3 ^ (L₀ + 1) : ℤ) ∣ (4 : ℤ) - (M : ℤ) := hdvd
  rcases hM_form with rfl | rfl | ⟨l₁, hl₁, rfl⟩
  · interval_cases L₀; all_goals omega
  · interval_cases L₀; all_goals omega
  · interval_cases L₀
    all_goals first | omega | (interval_cases l₁; omega)

lemma exists_pow_ratio_modEq (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (c₁ c₂ c₃ : ℕ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₁₃ : c₁ < c₃)
    (T r s a_min : ℕ) (hT : 1 ≤ T) :
    ∃ a B : ℕ, a_min ≤ a ∧ 1 ≤ B ∧ a ≡ r [MOD T] ∧ B ≡ s [MOD T] ∧
      c₁ * p ^ a < c₂ * q ^ B ∧ c₂ * q ^ B < c₃ * p ^ a := by
  let P_T : ℕ := p ^ T
  let Q_T : ℕ := q ^ T
  have hPT_ge : 2 ≤ P_T := by
    calc 2 ≤ p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ T := Nat.pow_le_pow_right (by omega) hT
  have hQT_ge : 2 ≤ Q_T := by
    calc 2 ≤ q := hq
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ T := Nat.pow_le_pow_right (by omega) hT
  have hcop_T : Nat.Coprime P_T Q_T := hcop.pow T T
  let lP : ℝ := Real.log (P_T : ℝ)
  let lQ : ℝ := Real.log (Q_T : ℝ)
  have hlP_pos : 0 < lP := Real.log_pos (by exact_mod_cast (by omega : 1 < P_T))
  have hlQ_pos : 0 < lQ := Real.log_pos (by exact_mod_cast (by omega : 1 < Q_T))
  let α : ℝ := lP / lQ
  have hα_pos : 0 < α := div_pos hlP_pos hlQ_pos
  have hα_irr : ∀ d m : ℕ, 0 < d → (d : ℝ) * α ≠ (m : ℝ) := by
    intro d m hd heq
    have hmul : (d : ℝ) * lP = (m : ℝ) * lQ := by
      dsimp [α] at heq
      field_simp [hlQ_pos.ne'] at heq ⊢
      linarith
    have hlog_eq : Real.log ((P_T : ℝ) ^ d) = Real.log ((Q_T : ℝ) ^ m) := by
      rw [Real.log_pow, Real.log_pow]
      exact hmul
    have hpow_real : (P_T : ℝ) ^ d = (Q_T : ℝ) ^ m := by
      have h1 : (0 : ℝ) < (P_T : ℝ) ^ d := by positivity
      have h2 : (0 : ℝ) < (Q_T : ℝ) ^ m := by positivity
      exact Real.log_injOn_pos h1 h2 hlog_eq
    have hpow_nat : P_T ^ d = Q_T ^ m := by exact_mod_cast hpow_real
    have hcop_pow : Nat.Coprime (P_T ^ d) (Q_T ^ m) := hcop_T.pow d m
    rw [hpow_nat, Nat.coprime_self] at hcop_pow
    have hPT_d_gt1 : 1 < P_T ^ d := by
      calc 1 < P_T := by omega
        _ = P_T ^ 1 := (pow_one P_T).symm
        _ ≤ P_T ^ d := Nat.pow_le_pow_right (by omega) hd
    rw [← hpow_nat] at hcop_pow
    omega
  have hc₃ : 0 < c₃ := lt_trans hc₁ hc₁₃
  have hp_real : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hq_real : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  let c_num1 : ℝ := (c₁ : ℝ) * (p : ℝ) ^ r
  let c_num3 : ℝ := (c₃ : ℝ) * (p : ℝ) ^ r
  let c_den : ℝ := (c₂ : ℝ) * (q : ℝ) ^ s
  have hc_den_pos : 0 < c_den := by positivity
  have hc_num1_pos : 0 < c_num1 := by positivity
  have hc_num3_pos : 0 < c_num3 := by positivity
  have hratio_lt : c_num1 / c_den < c_num3 / c_den := by
    apply div_lt_div_of_pos_right _ hc_den_pos
    apply mul_lt_mul_of_pos_right (by exact_mod_cast hc₁₃) (pow_pos hp_real r)
  let L : ℝ := Real.log (c_num1 / c_den) / lQ
  let R : ℝ := Real.log (c_num3 / c_den) / lQ
  have hLR : L < R := div_lt_div_of_pos_right
    (Real.log_lt_log (div_pos hc_num1_pos hc_den_pos) hratio_lt) hlQ_pos
  obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt (sub_pos.mpr hLR)
  let N : ℕ := n₀ + 1
  have hN_pos : 0 < N := by omega
  have hN_inv : (1 : ℝ) / (N : ℝ) < R - L := by
    simpa [N, Nat.cast_add, Nat.cast_one] using hn₀
  let bucket : Fin (N + 1) → Fin N := fun k =>
    ⟨Int.toNat ⌊(N : ℝ) * Int.fract ((k : ℝ) * α)⌋, by
      have h0 : 0 ≤ (N : ℝ) * Int.fract ((k : ℝ) * α) :=
        mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _)
      have hlt : (N : ℝ) * Int.fract ((k : ℝ) * α) < (N : ℝ) := by
        calc (N : ℝ) * Int.fract ((k : ℝ) * α) < (N : ℝ) * 1 :=
              mul_lt_mul_of_pos_left (Int.fract_lt_one _) (by exact_mod_cast hN_pos)
          _ = (N : ℝ) := mul_one _
      have hfl_lt : ⌊(N : ℝ) * Int.fract ((k : ℝ) * α)⌋ < (N : ℤ) :=
        Int.floor_lt.mpr (by exact_mod_cast hlt)
      have hfl_nn : 0 ≤ ⌊(N : ℝ) * Int.fract ((k : ℝ) * α)⌋ :=
        Int.floor_nonneg.mpr h0
      omega⟩
  obtain ⟨i, j, hij, hbuck⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt bucket (by simp)
  have h_pair : ∃ k₁ k₂ : ℕ, k₁ < k₂ ∧
      ⌊(N : ℝ) * Int.fract ((k₁ : ℝ) * α)⌋ = ⌊(N : ℝ) * Int.fract ((k₂ : ℝ) * α)⌋ := by
    have hfl_eq : ∀ u v : Fin (N + 1), bucket u = bucket v →
        ⌊(N : ℝ) * Int.fract ((u : ℝ) * α)⌋ = ⌊(N : ℝ) * Int.fract ((v : ℝ) * α)⌋ := by
      intro u v huv
      have h0u : 0 ≤ ⌊(N : ℝ) * Int.fract ((u : ℝ) * α)⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))
      have h0v : 0 ≤ ⌊(N : ℝ) * Int.fract ((v : ℝ) * α)⌋ :=
        Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg N) (Int.fract_nonneg _))
      have hval := congrArg Fin.val huv
      dsimp [bucket] at hval
      omega
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨i.val, j.val, hlt, hfl_eq i j hbuck⟩
    · exact ⟨j.val, i.val, hgt, hfl_eq j i hbuck.symm⟩
  obtain ⟨k₁, k₂, hk12, hfl_eq⟩ := h_pair
  let d : ℕ := k₂ - k₁
  have hd_pos : 0 < d := by omega
  have hfl_mono : ⌊(k₁ : ℝ) * α⌋ ≤ ⌊(k₂ : ℝ) * α⌋ := by
    apply Int.floor_mono
    apply mul_lt_mul_of_pos_right (by exact_mod_cast hk12) hα_pos |>.le
  let m : ℕ := Int.toNat (⌊(k₂ : ℝ) * α⌋ - ⌊(k₁ : ℝ) * α⌋)
  have hm_real : (m : ℝ) = (⌊(k₂ : ℝ) * α⌋ : ℝ) - (⌊(k₁ : ℝ) * α⌋ : ℝ) := by
    have hnn : 0 ≤ ⌊(k₂ : ℝ) * α⌋ - ⌊(k₁ : ℝ) * α⌋ := by omega
    have hm_int : (m : ℤ) = ⌊(k₂ : ℝ) * α⌋ - ⌊(k₁ : ℝ) * α⌋ := by omega
    exact_mod_cast hm_int
  have hd_real : (d : ℝ) = (k₂ : ℝ) - (k₁ : ℝ) := by
    have : k₁ + d = k₂ := Nat.add_sub_cancel' hk12.le
    have : (k₁ : ℝ) + (d : ℝ) = (k₂ : ℝ) := by exact_mod_cast this
    linarith
  let δ : ℝ := (d : ℝ) * α - (m : ℝ)
  have hδ_ne : δ ≠ 0 := by
    intro h0
    apply hα_irr d m hd_pos
    linarith
  have hδ_fract : δ = Int.fract ((k₂ : ℝ) * α) - Int.fract ((k₁ : ℝ) * α) := by
    dsimp [δ]
    rw [Int.fract, Int.fract, hd_real, hm_real]
    ring
  have hδ_abs : |δ| < 1 / (N : ℝ) := by
    have hN_real : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    have h1 : ((⌊(N : ℝ) * Int.fract ((k₁ : ℝ) * α)⌋ : ℤ) : ℝ) ≤
        (N : ℝ) * Int.fract ((k₁ : ℝ) * α) := Int.floor_le _
    have h2 : (N : ℝ) * Int.fract ((k₁ : ℝ) * α) <
        ((⌊(N : ℝ) * Int.fract ((k₁ : ℝ) * α)⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    have h3 : ((⌊(N : ℝ) * Int.fract ((k₂ : ℝ) * α)⌋ : ℤ) : ℝ) ≤
        (N : ℝ) * Int.fract ((k₂ : ℝ) * α) := Int.floor_le _
    have h4 : (N : ℝ) * Int.fract ((k₂ : ℝ) * α) <
        ((⌊(N : ℝ) * Int.fract ((k₂ : ℝ) * α)⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
    have hfl_r : ((⌊(N : ℝ) * Int.fract ((k₁ : ℝ) * α)⌋ : ℤ) : ℝ) =
        ((⌊(N : ℝ) * Int.fract ((k₂ : ℝ) * α)⌋ : ℤ) : ℝ) := by exact_mod_cast hfl_eq
    have hNδ_lt : (N : ℝ) * δ < 1 := by
      calc (N : ℝ) * δ = (N : ℝ) * Int.fract ((k₂ : ℝ) * α) - (N : ℝ) * Int.fract ((k₁ : ℝ) * α) := by
            rw [hδ_fract]; ring
        _ < 1 := by linarith
    have hNδ_gt : -1 < (N : ℝ) * δ := by
      calc -1 < (N : ℝ) * Int.fract ((k₂ : ℝ) * α) - (N : ℝ) * Int.fract ((k₁ : ℝ) * α) := by linarith
        _ = (N : ℝ) * δ := by rw [hδ_fract]; ring
    have habsN : |(N : ℝ) * δ| < 1 := abs_lt.mpr ⟨hNδ_gt, hNδ_lt⟩
    rw [abs_mul, abs_of_pos hN_real] at habsN
    exact (lt_div_iff₀' hN_real).mpr habsN
  have hδ_lt_RL : |δ| < R - L := lt_trans hδ_abs hN_inv
  have h_uv : ∃ u v : ℕ, a_min ≤ u ∧ 1 ≤ v ∧ L < (v : ℝ) - (u : ℝ) * α ∧ (v : ℝ) - (u : ℝ) * α < R := by
    rcases lt_or_gt_of_ne hδ_ne with hδ_neg | hδ_pos
    · let δ' : ℝ := -δ
      have hδ'_pos : 0 < δ' := by linarith
      have hδ'_lt : δ' < R - L := by
        have := abs_of_neg hδ_neg
        linarith
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt ((1 - L) / α)
      let u₀ : ℕ := max a_min n₁
      have hu₀_ge : a_min ≤ u₀ := le_max_left _ _
      have hu₀_gt : (1 - L) / α < (u₀ : ℝ) :=
        lt_of_lt_of_le hn₁ (by exact_mod_cast le_max_right a_min n₁)
      have hy0_lt : 1 - (u₀ : ℝ) * α < L := by
        have hmul : 1 - L < (u₀ : ℝ) * α := (div_lt_iff₀ hα_pos).mp hu₀_gt
        linarith
      let y : ℕ → ℝ := fun t => (1 : ℝ) + (t : ℝ) * (m : ℝ) - ((u₀ : ℝ) + (t : ℝ) * (d : ℝ)) * α
      have hy_step : ∀ t : ℕ, y t = (1 - (u₀ : ℝ) * α) + (t : ℝ) * δ' := by
        intro t
        dsimp [y, δ', δ]
        ring
      have h_ex : ∃ t : ℕ, L < y t := by
        obtain ⟨t, ht⟩ := exists_nat_gt ((L - (1 - (u₀ : ℝ) * α)) / δ')
        refine ⟨t, ?_⟩
        rw [hy_step]
        have hmul : L - (1 - (u₀ : ℝ) * α) < (t : ℝ) * δ' := (div_lt_iff₀ hδ'_pos).mp ht
        linarith
      classical
      let t₀ : ℕ := Nat.find h_ex
      have ht₀_spec : L < y t₀ := Nat.find_spec h_ex
      have ht₀_pos : 0 < t₀ := by
        by_contra h0
        have ht0 : t₀ = 0 := by omega
        have hy0_spec : L < y 0 := ht0 ▸ ht₀_spec
        rw [hy_step, Nat.cast_zero, zero_mul, add_zero] at hy0_spec
        linarith
      have hprev_le : y (t₀ - 1) ≤ L := by
        have hnot := Nat.find_min h_ex (by omega : t₀ - 1 < t₀)
        exact not_lt.mp hnot
      have ht₀_lt_R : y t₀ < R := by
        have hstep : y t₀ = y (t₀ - 1) + δ' := by
          rw [hy_step, hy_step]
          have : ((t₀ - 1 : ℕ) : ℝ) + 1 = (t₀ : ℝ) := by exact_mod_cast Nat.sub_add_cancel ht₀_pos
          rw [← this]
          ring
        linarith
      refine ⟨u₀ + t₀ * d, 1 + t₀ * m, by omega, by omega, ?_, ?_⟩
      · simpa [y, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using ht₀_spec
      · simpa [y, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using ht₀_lt_R
    · have hδ_lt : δ < R - L := by
        have := abs_of_pos hδ_pos
        linarith
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt ((1 - L) / α)
      let u₀ : ℕ := max a_min n₁
      have hu₀_ge : a_min ≤ u₀ := le_max_left _ _
      have hu₀_gt : (1 - L) / α < (u₀ : ℝ) :=
        lt_of_lt_of_le hn₁ (by exact_mod_cast le_max_right a_min n₁)
      have hu₀_L : 1 < (u₀ : ℝ) * α + L := by
        have hmul : 1 - L < (u₀ : ℝ) * α := (div_lt_iff₀ hα_pos).mp hu₀_gt
        linarith
      obtain ⟨v₀, hv₀⟩ := exists_nat_gt ((u₀ : ℝ) * α + R)
      have hv₀_ge1 : 1 ≤ v₀ := by
        have h1 : (1 : ℝ) < (v₀ : ℝ) := by linarith
        have : 1 < v₀ := by exact_mod_cast h1
        omega
      let y : ℕ → ℝ := fun t => ((v₀ : ℝ) + (t : ℝ) * (m : ℝ)) - ((u₀ : ℝ) + (t : ℝ) * (d : ℝ)) * α
      have hy_step : ∀ t : ℕ, y t = ((v₀ : ℝ) - (u₀ : ℝ) * α) - (t : ℝ) * δ := by
        intro t
        dsimp [y, δ]
        ring
      have h_ex : ∃ t : ℕ, y t < R := by
        obtain ⟨t, ht⟩ := exists_nat_gt (((v₀ : ℝ) - (u₀ : ℝ) * α - R) / δ)
        refine ⟨t, ?_⟩
        rw [hy_step]
        have hmul : (v₀ : ℝ) - (u₀ : ℝ) * α - R < (t : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp ht
        linarith
      classical
      let t₀ : ℕ := Nat.find h_ex
      have ht₀_spec : y t₀ < R := Nat.find_spec h_ex
      have ht₀_pos : 0 < t₀ := by
        by_contra h0
        have ht0 : t₀ = 0 := by omega
        have hy0_spec : y 0 < R := ht0 ▸ ht₀_spec
        rw [hy_step, Nat.cast_zero, zero_mul, sub_zero] at hy0_spec
        linarith
      have hprev_ge : R ≤ y (t₀ - 1) := by
        have hnot := Nat.find_min h_ex (by omega : t₀ - 1 < t₀)
        exact not_lt.mp hnot
      have ht₀_gt_L : L < y t₀ := by
        have hstep : y t₀ = y (t₀ - 1) - δ := by
          rw [hy_step, hy_step]
          have : ((t₀ - 1 : ℕ) : ℝ) + 1 = (t₀ : ℝ) := by exact_mod_cast Nat.sub_add_cancel ht₀_pos
          rw [← this]
          ring
        linarith
      refine ⟨u₀ + t₀ * d, v₀ + t₀ * m, by omega, by omega, ?_, ?_⟩
      · simpa [y, Nat.cast_add, Nat.cast_mul] using ht₀_gt_L
      · simpa [y, Nat.cast_add, Nat.cast_mul] using ht₀_spec
  obtain ⟨u, v, hu_ge, hv_ge, hL_lt, h_lt_R⟩ := h_uv
  refine ⟨T * u + r, T * v + s, by nlinarith, by nlinarith, ?_, ?_, ?_, ?_⟩
  · simp [Nat.ModEq]
  · simp [Nat.ModEq]
  · have hmul : Real.log (c_num1 / c_den) < (v : ℝ) * lQ - (u : ℝ) * lP := by
      have h1 : L * lQ < ((v : ℝ) - (u : ℝ) * α) * lQ := mul_lt_mul_of_pos_right hL_lt hlQ_pos
      dsimp [L, α] at h1
      field_simp [hlQ_pos.ne'] at h1 ⊢
      linarith
    have hlog_eq : (v : ℝ) * lQ - (u : ℝ) * lP = Real.log (((Q_T : ℝ) ^ v) / ((P_T : ℝ) ^ u)) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    rw [hlog_eq] at hmul
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_log (div_pos hc_num1_pos hc_den_pos), Real.exp_log (by positivity)] at hexp
    have hdiv : c_num1 * (P_T : ℝ) ^ u < c_den * (Q_T : ℝ) ^ v := by
      have hp_pos : (0 : ℝ) < (P_T : ℝ) ^ u := by positivity
      calc c_num1 * (P_T : ℝ) ^ u = (c_num1 / c_den) * (c_den * (P_T : ℝ) ^ u) := by
            field_simp [hc_den_pos.ne']
        _ < (((Q_T : ℝ) ^ v) / ((P_T : ℝ) ^ u)) * (c_den * (P_T : ℝ) ^ u) := by
            exact mul_lt_mul_of_pos_right hexp (mul_pos hc_den_pos hp_pos)
        _ = c_den * (Q_T : ℝ) ^ v := by field_simp [hp_pos.ne']
    have hreal : (c₁ : ℝ) * (p : ℝ) ^ (T * u + r) < (c₂ : ℝ) * (q : ℝ) ^ (T * v + s) := by
      calc (c₁ : ℝ) * (p : ℝ) ^ (T * u + r)
          = c_num1 * (P_T : ℝ) ^ u := by
            dsimp [c_num1, P_T]
            push_cast [pow_add, pow_mul]
            ring
        _ < c_den * (Q_T : ℝ) ^ v := hdiv
        _ = (c₂ : ℝ) * (q : ℝ) ^ (T * v + s) := by
            dsimp [c_den, Q_T]
            push_cast [pow_add, pow_mul]
            ring
    exact_mod_cast hreal
  · have hmul : (v : ℝ) * lQ - (u : ℝ) * lP < Real.log (c_num3 / c_den) := by
      have h1 : ((v : ℝ) - (u : ℝ) * α) * lQ < R * lQ := mul_lt_mul_of_pos_right h_lt_R hlQ_pos
      dsimp [R, α] at h1
      field_simp [hlQ_pos.ne'] at h1 ⊢
      linarith
    have hlog_eq : (v : ℝ) * lQ - (u : ℝ) * lP = Real.log (((Q_T : ℝ) ^ v) / ((P_T : ℝ) ^ u)) := by
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    rw [hlog_eq] at hmul
    have hexp := Real.exp_lt_exp.mpr hmul
    rw [Real.exp_log (div_pos hc_num3_pos hc_den_pos), Real.exp_log (by positivity)] at hexp
    have hdiv : c_den * (Q_T : ℝ) ^ v < c_num3 * (P_T : ℝ) ^ u := by
      have hp_pos : (0 : ℝ) < (P_T : ℝ) ^ u := by positivity
      calc c_den * (Q_T : ℝ) ^ v = (((Q_T : ℝ) ^ v) / ((P_T : ℝ) ^ u)) * (c_den * (P_T : ℝ) ^ u) := by
            field_simp [hp_pos.ne']
        _ < (c_num3 / c_den) * (c_den * (P_T : ℝ) ^ u) := by
            exact mul_lt_mul_of_pos_right hexp (mul_pos hc_den_pos hp_pos)
        _ = c_num3 * (P_T : ℝ) ^ u := by field_simp [hc_den_pos.ne']
    have hreal : (c₂ : ℝ) * (q : ℝ) ^ (T * v + s) < (c₃ : ℝ) * (p : ℝ) ^ (T * u + r) := by
      calc (c₂ : ℝ) * (q : ℝ) ^ (T * v + s)
          = c_den * (Q_T : ℝ) ^ v := by
            dsimp [c_den, Q_T]
            push_cast [pow_add, pow_mul]
            ring
        _ < c_num3 * (P_T : ℝ) ^ u := hdiv
        _ = (c₃ : ℝ) * (p : ℝ) ^ (T * u + r) := by
            dsimp [c_num3, P_T]
            push_cast [pow_add, pow_mul]
            ring
    exact_mod_cast hreal

lemma erdos_1110_of_euler_family (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hcop : Nat.Coprime p q)
    (u₁ : ℕ) (hu₁ : 0 < u₁) (hcop_u₁_q : Nat.Coprime u₁ q)
    (c₁ c₂ c₃ : ℕ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₁₃ : c₁ < c₃)
    (shift_a e_p e_q : ℕ) (hshift : shift_a ≤ 1)
    (hsmooth : u₁ + p ^ shift_a = p ^ e_p * q ^ e_q)
    (hnrep : ∀ a B : ℕ, 1 ≤ a → 1 ≤ B → c₁ * p ^ a < c₂ * q ^ B → c₂ * q ^ B < c₃ * p ^ a →
      ¬ Representable p q (u₁ * p ^ a + q ^ B)) :
    ∃ A : Set ℕ, A.Infinite ∧ A.Pairwise Nat.Coprime ∧ ∀ n ∈ A, ¬ Representable p q n := by
  have hstep : ∀ prev_val P : ℕ, 0 < P → Nat.Coprime P (p * q) →
      ∃ n : ℕ, prev_val < n ∧ Nat.Coprime n (p * q) ∧ Nat.Coprime P n ∧
        ¬ Representable p q n := by
    intro prev_val P hP_pos hP_cop
    have hpP : Nat.Coprime p P := (hP_cop.coprime_dvd_right (dvd_mul_right p q)).symm
    have hqP : Nat.Coprime q P := (hP_cop.coprime_dvd_right (dvd_mul_left q p)).symm
    let T : ℕ := Nat.totient P
    have hT_pos : 1 ≤ T := Nat.totient_pos.mpr hP_pos
    let r : ℕ := if shift_a = 1 then T - 1 else 0
    obtain ⟨a, B, ha_ge, hB_ge, ha_mod, hB_mod, h1, h2⟩ :=
      exists_pow_ratio_modEq p q hp hq hcop c₁ c₂ c₃ hc₁ hc₂ hc₁₃ T r 0 (prev_val + 1) hT_pos
    have ha_ge1 : 1 ≤ a := by omega
    refine ⟨u₁ * p ^ a + q ^ B, ?_, ?_, ?_, hnrep a B ha_ge1 hB_ge h1 h2⟩
    · have hpa_gt : a < p ^ a := lt_pow_self_of_one_lt (by omega) a
      have h1' : a ≤ u₁ * p ^ a := le_trans hpa_gt.le (Nat.le_mul_of_pos_left _ hu₁)
      have hqB_pos : 0 < q ^ B := pow_pos (by omega) B
      omega
    · have hcop_p : Nat.Coprime (u₁ * p ^ a + q ^ B) p := by
        have hp_dvd : p ∣ u₁ * p ^ a := by
          rw [← Nat.sub_add_cancel ha_ge1, pow_succ']
          exact dvd_mul_of_dvd_right (dvd_mul_right p _) u₁
        have hqB_cop_p : Nat.Coprime (q ^ B) p := hcop.symm.pow_left B
        have hmod : u₁ * p ^ a + q ^ B ≡ q ^ B [MOD p] := by
          obtain ⟨t, ht⟩ := hp_dvd
          rw [ht]
          change (p * t + q ^ B) % p = q ^ B % p
          rw [Nat.add_comm, Nat.add_mul_mod_self_left]
        have hgcd : Nat.gcd p (u₁ * p ^ a + q ^ B) = Nat.gcd p (q ^ B) := by
          rw [Nat.gcd_rec p (u₁ * p ^ a + q ^ B), Nat.gcd_rec p (q ^ B), hmod]
        exact (Nat.coprime_iff_gcd_eq_one.2 (hgcd.trans hqB_cop_p.symm.gcd_eq_one)).symm
      have hcop_q : Nat.Coprime (u₁ * p ^ a + q ^ B) q := by
        have hq_dvd : q ∣ q ^ B := by
          rw [← Nat.sub_add_cancel hB_ge, pow_succ']
          exact dvd_mul_right q _
        have hpa_cop_q : Nat.Coprime (u₁ * p ^ a) q := hcop_u₁_q.mul_left (hcop.pow_left a)
        have hmod : u₁ * p ^ a + q ^ B ≡ u₁ * p ^ a [MOD q] := by
          obtain ⟨t, ht⟩ := hq_dvd
          rw [ht]
          change (u₁ * p ^ a + q * t) % q = (u₁ * p ^ a) % q
          rw [Nat.add_mul_mod_self_left]
        have hgcd : Nat.gcd q (u₁ * p ^ a + q ^ B) = Nat.gcd q (u₁ * p ^ a) := by
          rw [Nat.gcd_rec q (u₁ * p ^ a + q ^ B), Nat.gcd_rec q (u₁ * p ^ a), hmod]
        exact (Nat.coprime_iff_gcd_eq_one.2 (hgcd.trans hpa_cop_q.symm.gcd_eq_one)).symm
      exact hcop_p.mul_right hcop_q
    · have hT_dvd_a : T ∣ a + shift_a := by
        have hsum_mod : a + shift_a ≡ r + shift_a [MOD T] := ha_mod.add_right shift_a
        have hr_eq : r + shift_a = T ∨ r + shift_a = 0 := by
          dsimp [r]
          split_ifs with hs1
          · left; omega
          · right; omega
        have h0mod : r + shift_a ≡ 0 [MOD T] := by
          rcases hr_eq with hT_eq | h0_eq
          · rw [hT_eq]; exact Nat.modEq_zero_iff_dvd.2 dvd_rfl
          · rw [h0_eq]
        exact Nat.modEq_zero_iff_dvd.1 (hsum_mod.trans h0mod)
      have hT_dvd_B : T ∣ B := Nat.modEq_zero_iff_dvd.1 hB_mod
      obtain ⟨ka, hka⟩ := hT_dvd_a
      obtain ⟨kB, hkB⟩ := hT_dvd_B
      have hpa_mod : p ^ (a + shift_a) ≡ 1 [MOD P] := by
        rw [hka, pow_mul]
        have hpt := Nat.ModEq.pow_totient hpP
        simpa [T] using hpt.pow ka
      have hqB_mod : q ^ B ≡ 1 [MOD P] := by
        rw [hkB, pow_mul]
        have hqt := Nat.ModEq.pow_totient hqP
        simpa [T] using hqt.pow kB
      have hmul_mod : p ^ shift_a * (u₁ * p ^ a + q ^ B) ≡ p ^ e_p * q ^ e_q [MOD P] := by
        calc p ^ shift_a * (u₁ * p ^ a + q ^ B)
            = u₁ * p ^ (a + shift_a) + p ^ shift_a * q ^ B := by
              rw [mul_add, pow_add]; ring
          _ ≡ u₁ * 1 + p ^ shift_a * 1 [MOD P] :=
              (hpa_mod.mul_left u₁).add (hqB_mod.mul_left (p ^ shift_a))
          _ = p ^ e_p * q ^ e_q := by simpa using hsmooth
      have hcop_smooth : Nat.Coprime P (p ^ e_p * q ^ e_q) :=
        (hpP.symm.pow_right e_p).mul_right (hqP.symm.pow_right e_q)
      have hcop_mul : Nat.Coprime P (p ^ shift_a * (u₁ * p ^ a + q ^ B)) := by
        have hgcd : Nat.gcd P (p ^ shift_a * (u₁ * p ^ a + q ^ B)) = Nat.gcd P (p ^ e_p * q ^ e_q) := by
          rw [Nat.gcd_rec P _, Nat.gcd_rec P (p ^ e_p * q ^ e_q), hmul_mod]
        exact Nat.coprime_iff_gcd_eq_one.2 (hgcd.trans hcop_smooth.gcd_eq_one)
      exact hcop_mul.coprime_dvd_right (dvd_mul_left _ _)
  let State := { x : ℕ × ℕ // 0 < x.2 ∧ Nat.Coprime x.2 (p * q) ∧ ¬ Representable p q x.1 }
  let stepNext : State → State := fun prev =>
    let n_next := Classical.choose (hstep prev.1.1 prev.1.2 prev.2.1 prev.2.2.1)
    have hn := Classical.choose_spec (hstep prev.1.1 prev.1.2 prev.2.1 prev.2.2.1)
    ⟨(n_next, prev.1.2 * n_next), mul_pos prev.2.1 (by omega),
      prev.2.2.1.mul_left hn.2.1, hn.2.2.2⟩
  let step0 : State :=
    let n0 := Classical.choose (hstep 0 1 (by norm_num) (Nat.coprime_one_left _))
    have hn0 := Classical.choose_spec (hstep 0 1 (by norm_num) (Nat.coprime_one_left _))
    ⟨(n0, n0), by omega, hn0.2.1, hn0.2.2.2⟩
  let stepState : ℕ → State := fun k => Nat.rec step0 (fun _ prev => stepNext prev) k
  let seq : ℕ → ℕ := fun k => (stepState k).1.1
  have hstep_succ : ∀ k : ℕ, stepState (k + 1) = stepNext (stepState k) := fun _ => rfl
  have hlt_succ : ∀ k : ℕ, seq k < seq (k + 1) := by
    intro k
    change (stepState k).1.1 < (stepState (k + 1)).1.1
    rw [hstep_succ]
    exact (Classical.choose_spec (hstep (stepState k).1.1 (stepState k).1.2
      (stepState k).2.1 (stepState k).2.2.1)).1
  have hmono : StrictMono seq := strictMono_nat_of_lt_succ hlt_succ
  have hdvd_self : ∀ k : ℕ, seq k ∣ (stepState k).1.2 := by
    intro k
    cases k with
    | zero => exact dvd_rfl
    | succ k' =>
      change (stepState (k' + 1)).1.1 ∣ (stepState (k' + 1)).1.2
      rw [hstep_succ]
      exact dvd_mul_left _ _
  have hdvd_le : ∀ i j : ℕ, i ≤ j → seq i ∣ (stepState j).1.2 := by
    intro i j hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => simpa using hdvd_self i
    | succ d ih =>
      have h1 : seq i ∣ (stepState (i + d)).1.2 := ih (by omega)
      rw [Nat.add_succ, hstep_succ]
      exact h1.trans (dvd_mul_right _ _)
  have hcop_lt : ∀ i j : ℕ, i < j → Nat.Coprime (seq i) (seq j) := by
    intro i j hij
    cases j with
    | zero => omega
    | succ j' =>
      have hdiv : seq i ∣ (stepState j').1.2 := hdvd_le i j' (by omega)
      have hcop_j : Nat.Coprime (stepState j').1.2 (seq (j' + 1)) := by
        change Nat.Coprime (stepState j').1.2 (stepState (j' + 1)).1.1
        rw [hstep_succ]
        exact (Classical.choose_spec (hstep (stepState j').1.1 (stepState j').1.2
          (stepState j').2.1 (stepState j').2.2.1)).2.2.1
      exact hcop_j.coprime_dvd_left hdiv
  refine ⟨Set.range seq, Set.infinite_range_of_injective hmono.injective, ?_, ?_⟩
  · intro x hx y hy hne
    rcases hx with ⟨i, rfl⟩
    rcases hy with ⟨j, rfl⟩
    rcases lt_or_gt_of_ne (fun heq => hne (congrArg seq heq)) with hij | hji
    · exact hcop_lt i j hij
    · exact (hcop_lt j i hji).symm
  · rintro _ ⟨k, rfl⟩
    exact (stepState k).2.2.2

theorem erdos_1110_5_2 :
    ∃ A : Set ℕ, A.Infinite ∧ A.Pairwise Nat.Coprime ∧
      ∀ n ∈ A, ¬ Representable 5 2 n :=
  erdos_1110_of_euler_family 5 2 (by norm_num) (by norm_num) (by decide)
    11 (by norm_num) (by decide) 55 4 56 (by norm_num) (by norm_num) (by norm_num)
    1 0 4 (by norm_num) (by norm_num) (fun _ _ ha _ h1 h2 => not_representable_5_2_family ha h1 h2)

theorem erdos_1110_9_2 :
    ∃ A : Set ℕ, A.Infinite ∧ A.Pairwise Nat.Coprime ∧
      ∀ n ∈ A, ¬ Representable 9 2 n :=
  erdos_1110_of_euler_family 9 2 (by norm_num) (by norm_num) (by decide)
    31 (by norm_num) (by decide) 279 8 400 (by norm_num) (by norm_num) (by norm_num)
    0 0 5 (by norm_num) (by norm_num) (fun _ _ ha _ h1 h2 => not_representable_9_2_family ha h1 h2)

theorem erdos_1110_5_3 :
    ∃ A : Set ℕ, A.Infinite ∧ A.Pairwise Nat.Coprime ∧
      ∀ n ∈ A, ¬ Representable 5 3 n :=
  erdos_1110_of_euler_family 5 3 (by norm_num) (by norm_num) (by decide)
    4 (by norm_num) (by decide) 5 1 21 (by norm_num) (by norm_num) (by norm_num)
    0 1 0 (by norm_num) (by norm_num)
      (fun _ _ ha _ h1 h2 => not_representable_5_3_family ha (by simpa using h1) (by simpa using h2))

/-- Complete unconditional resolution of Erdős Problem 1110 (`erdos_1110`). -/
theorem erdos_1110 :
    ∀ (p q : ℕ), q < p → 2 ≤ q →
      Nat.Coprime p q → ¬(p = 3 ∧ q = 2) →
      ∃ A : Set ℕ, A.Infinite ∧ A.Pairwise Nat.Coprime ∧
        ∀ n ∈ A, ¬Representable p q n := by
  intro p q hqp hq hcop h32
  by_cases h52 : p = 5 ∧ q = 2
  · rcases h52 with ⟨rfl, rfl⟩
    exact erdos_1110_5_2
  · by_cases h92 : p = 9 ∧ q = 2
    · rcases h92 with ⟨rfl, rfl⟩
      exact erdos_1110_9_2
    · by_cases h53 : p = 5 ∧ q = 3
      · rcases h53 with ⟨rfl, rfl⟩
        exact erdos_1110_5_3
      · exact erdos_1110_except_three_pairs p q hqp hq hcop h32 h52 h92 h53

end Erdos1110Solution

end
