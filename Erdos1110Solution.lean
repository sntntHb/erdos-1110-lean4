import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Order.Antichain
import Mathlib.Tactic

/-!
# Erdős Problem 1110 (`FormalConjectures.ErdosProblems.erdos_1110`)

Unconditional, standalone Mathlib-only Lean 4 formalization (`0 sorry`, 0 warnings, standard
3 axioms `[propext, Classical.choice, Quot.sound]` only).

## Exact Specification Match
The definitions `Gamma` and `Representable` below match `Erdos246.Gamma` and
`Erdos1110.Representable` in `FormalConjectures/ErdosProblems/{246,1110}.lean`:
* `Gamma a b = {x | ∃ k l : ℕ, x = a ^ k * b ^ l}`
* `Representable p q n = ∃ s : Finset ℕ, (s : Set ℕ) ⊆ Gamma p q ∧ IsAntichain (· ∣ ·) (s : Set ℕ) ∧ s.sum id = n`

## Main Results
1. `erdos_1110_except_three_pairs`: For every coprime pair `(p, q)` with `2 ≤ q < p`, except at most
   `(3, 2)` (known false: `{2^k 3^l}` is d-complete) and the three critical high-entropy pairs
   `(5, 2)`, `(9, 2)`, `(5, 3)`, there exists an infinite pairwise coprime set `A : Set ℕ` of
   non-representable integers:
   * `(4, 3)`: proved via mod-`3` obstruction (`n ≡ 2 [MOD 3]`) + elementary Euclid primes `≡ 2 [MOD 3]`.
   * `(7, 2)`: proved via mod-`7` obstruction (`n % 7 ∈ {3, 5, 6}`) + elementary Euclid primes.
   * All `(p, q)` with `q = 2, p ≥ 11`, or `q = 3, p ≥ 7`, or `q ≥ 4, p ≥ 5`: proved unconditionally
     via a Pascal-triangle bound on divisibility antichains in `[0, K) × [0, L)`, pure `ℕ` binomial
     entropy bounds, and Chebyshev's elementary lower bound on `π(2m)`.
2. `erdos_lewin_infinite_nonrep`: For ALL coprime `2 ≤ q < p` with `(p, q) ≠ (3, 2)` (including
   `(5, 2)`, `(9, 2)`, `(5, 3)`), `{n : ℕ | ¬ Representable p q n}.Infinite` via Erdős–Lewin
   scale invariance `Representable p q (p^a * n) ↔ Representable p q n`.
-/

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
  | h s ih =>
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
      rw [dif_pos hx]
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
    _ ≤ ∏ _r ∈ ((2 * m).choose m).primeFactors, (2 * m) := Finset.prod_le_prod' hterm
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

end Erdos1110Solution
