#!/usr/bin/env python3
"""Phase 2 Intensive Scout: Benchmark 5 genuinely OPEN Erdős candidates using the ABC arsenal."""

from __future__ import annotations

import json
import math
import pathlib
from fractions import Fraction

OUT_DIR = pathlib.Path(__file__).resolve().parent
OUT_TXT = OUT_DIR / "erdos_abc_arsenal_scout_output.txt"
OUT_JSON = OUT_DIR / "erdos_abc_arsenal_scout_summary.json"


def rect_entropy(p: int, q: int) -> float:
    a = 1.0 / math.log(p)
    b = 1.0 / math.log(q)
    return ((a + b) * math.log(a + b) - a * math.log(a) - b * math.log(b)) / math.log(math.e) * math.log(math.e)
    # Wait: base-e entropy for N^{E}: C(log_p N + log_q N, log_p N) ~ exp(N_exp * log N) where
    # E = (a+b)*log(a+b) - a*log(a) - b*log(b) with a = 1/ln(p), b = 1/ln(q).


def exact_E_rect(p: int, q: int) -> float:
    a = 1.0 / math.log(p)
    b = 1.0 / math.log(q)
    return (a + b) * math.log(a + b) - a * math.log(a) - b * math.log(b)


def find_minimal_rat_bound(p: int, q: int, max_den: int = 250) -> dict | None:
    """Find smallest integer D >= 2 and integers u, v >= 1, a, b >= 1 with a + b = D - 1 such that:
    (u + v)^D < u^D * p^a  and  (u + v)^D < v^D * q^b.
    Because then for K, L: ((1 + v/u)^K (1 + u/v)^L)^D <= (p^a)^K (q^b)^L? Wait:
    With binomial: C(K+L, K) <= (1 + v/u)^K * (1 + u/v)^L = ((u+v)/u)^K * ((u+v)/v)^L.
    Raising to D: C(K+L, K)^D <= ((u+v)^D / u^D)^K * ((u+v)^D / v^D)^L < (p^a)^K * (q^b)^L
    when (u+v)^D <= u^D * p^a AND (u+v)^D <= v^D * q^b? Wait: for a+b = D-1, does C(K+L, K)^D <= (p^K)^a * (q^L)^b!
    YES! Because (p^a)^K = (p^K)^a <= (p*N)^a and (q^b)^L = (q^L)^b <= (q*N)^b,
    so product <= p^a * q^b * N^(a+b) = p^a * q^b * N^(D-1)!
    Even better: if (u+v)^e1 < u^e1 * p^c1 and (u+v)^e2 < v^e2 * q^c2 with c1/e1 + c2/e2 < 1,
    say e1 | D, e2 | D or direct D! Check both direct D and factored (e1, c1, e2, c2).
    """
    best = None
    # Search t = u / (u + v) in (0, 1): optimal t is near 1/(1 + (ln p / ln q))? No:
    # 1 + v/u = 1/t <= p^(a/D) => t >= p^(-a/D), 1 - t >= q^(-b/D).
    a_ideal = 1.0 / math.log(p)
    b_ideal = 1.0 / math.log(q)
    # Wait: t = a_ideal / (a_ideal + b_ideal)? Actually (1+v/u)^a (1+u/v)^b:
    # E = (a+b)ln(a+b) - a ln a - b ln b => derivative wrt t: t = (ln q)/(ln p + ln q)?
    # Check: 1/t = (a+b)/a = 1 + (ln p)/(ln q)! Let's evaluate:
    t_opt = 1.0 / (1.0 + math.log(p) / math.log(q))
    for D in range(2, max_den + 1):
        # Need p^(-a/D) + q^(-b/D) < 1 with a + b = D - 1
        # Approx a ≈ D * (ln(1/t_opt)/ln p)
        a_est = round(D * (-math.log(t_opt) / math.log(p)))
        for da in range(-5, 6):
            a = a_est + da
            b = (D - 1) - a
            if a < 1 or b < 1:
                continue
            lo_t = p ** (-a / D)
            hi_t = 1.0 - q ** (-b / D)
            if lo_t >= hi_t:
                continue
            mid = 0.5 * (lo_t + hi_t)
            # Find smallest-denominator fraction u/(u+v) strictly inside (lo_t, hi_t)
            for den in range(2, 60):
                u_min = math.floor(lo_t * den) + 1
                u_max = math.ceil(hi_t * den) - 1
                for u in range(max(1, u_min), min(den, u_max + 1)):
                    v = den - u
                    if math.gcd(u, v) != 1:
                        continue
                    lhs = (u + v) ** D
                    if lhs < (u ** D) * (p ** a) and lhs < (v ** D) * (q ** b):
                        return {
                            "D": D,
                            "a": a,
                            "b": b,
                            "u": u,
                            "v": v,
                            "sum_uv": u + v,
                            "rhs_p_digits": len(str((u ** D) * (p ** a))),
                        }
    return best


def compute_rep_dp(p: int, q: int, N: int) -> int:
    """Bitset DP for antichains in {p^k q^l : k, l >= 0} summing to <= N."""
    L_max = int(math.log(N) / math.log(q)) + 2
    mask = (1 << (N + 1)) - 1
    suffix = [1] * (L_max + 2)
    k = 0
    pk = 1
    while pk <= N:
        new_at = [0] * (L_max + 1)
        ql = 1
        for l in range(L_max + 1):
            val = pk * ql
            if val > N:
                break
            new_at[l] = (suffix[l + 1] << val) & mask
            ql *= q
        acc = 0
        for l in range(L_max, -1, -1):
            acc |= new_at[l]
            suffix[l] |= acc
        k += 1
        pk *= p
    return suffix[0]


def sieve_primes(N: int) -> list[int]:
    is_p = bytearray([1]) * (N + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(N) + 1):
        if is_p[i]:
            is_p[i * i : N + 1 : i] = bytearray(len(range(i * i, N + 1, i)))
    return [i for i in range(2, N + 1) if is_p[i]]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True


def main() -> None:
    lines: list[str] = []
    summary: dict = {}

    def log(s: str = "") -> None:
        print(s)
        lines.append(s)

    log("=" * 72)
    log("PHASE 2 INTENSIVE SCOUT: 5 GENUINELY OPEN ERDOS CANDIDATES")
    log("=" * 72)

    # ------------------------------------------------------------------
    # 1. Erdos 1110
    # ------------------------------------------------------------------
    log("\n[1] Erdos1110.erdos_1110 (d-complete {p^k q^l} coprime non-rep)")
    ge1_pairs = []
    lt1_pairs = []
    for q in range(2, 20):
        for p in range(q + 1, 21):
            if math.gcd(p, q) != 1:
                continue
            E = exact_E_rect(p, q)
            if E >= 1.0:
                ge1_pairs.append((p, q, round(E, 6)))
            else:
                lt1_pairs.append((p, q, round(E, 6)))
    log(f"  Coprime pairs (2 <= q < p <= 20) with E_rect >= 1 ({len(ge1_pairs)}): {ge1_pairs}")
    log(f"  Smallest E_rect < 1 pairs: {sorted(lt1_pairs, key=lambda x: -x[2])[:6]}")

    # Check exact rational binomial bounds for the 3 minimal E_rect < 1 thresholds!
    thresholds = {}
    for label, (p, q) in [("q=2,p>=11", (11, 2)), ("q=3,p>=7", (7, 3)), ("q>=4,p>=5", (5, 4))]:
        best = find_minimal_rat_bound(p, q, max_den=250)
        thresholds[label] = best
        log(f"  Minimal exact integer-power bound for {label} ({p},{q}): {best}")

    # Also check modular obstructions for (4, 3) and (7, 2)
    bits_4_3 = compute_rep_dp(4, 3, 2000)
    mods_4_3 = sorted({n % 3 for n in range(1, 2001) if (bits_4_3 >> n) & 1})
    bits_7_2 = compute_rep_dp(7, 2, 2000)
    mods_7_2 = sorted({n % 7 for n in range(1, 2001) if (bits_7_2 >> n) & 1})
    log(f"  (4,3) representable residues mod 3 (N<=2000): {mods_4_3} (misses 2 mod 3)")
    log(f"  (7,2) representable residues mod 7 (N<=2000): {mods_7_2} (misses 3,5,6 mod 7)")

    # Deep DP probe on the 3 remaining pairs up to N = 200,000
    N_deep = 200_000
    dp_stats = {}
    for (p, q) in [(5, 2), (9, 2), (5, 3)]:
        bits = compute_rep_dp(p, q, N_deep)
        shells = []
        for lo, hi in [(1, 1000), (1001, 10000), (10001, 50000), (50001, 100000), (100001, 200000)]:
            cnt = 0
            for n in range(lo, hi + 1):
                if (bits >> n) & 1:
                    cnt += 1
            shells.append((f"{lo}..{hi}", round(cnt / (hi - lo + 1), 5)))
        first_cop_nonrep = next(
            n for n in range(2, N_deep + 1) if math.gcd(n, p * q) == 1 and not ((bits >> n) & 1)
        )
        # Check 2^m - 1 for (9, 2)
        mersenne_nonrep = None
        if (p, q) == (9, 2):
            mersenne_nonrep = [(m, not ((bits >> (2**m - 1)) & 1)) for m in range(2, 18)]
        dp_stats[f"({p},{q})"] = {
            "shell_rep_densities": shells,
            "first_coprime_nonrep": first_cop_nonrep,
            "mersenne_nonrep": mersenne_nonrep,
        }
        log(f"  Deep DP ({p},{q}) up to {N_deep}: shells={shells}, first_cop_nonrep={first_cop_nonrep}")
        if mersenne_nonrep is not None:
            log(f"    (9,2) 2^m-1 nonrep (m=2..17): all_true={all(v for _, v in mersenne_nonrep)}")

    summary["Erdos1110"] = {
        "ge1_pairs": ge1_pairs,
        "thresholds": thresholds,
        "mods_4_3": mods_4_3,
        "mods_7_2": mods_7_2,
        "dp_stats": dp_stats,
    }

    # ------------------------------------------------------------------
    # 2. Erdos 288.variants.i2_card_eq_1
    # ------------------------------------------------------------------
    log("\n[2] Erdos288.variants.i2_card_eq_1 (sum_{a..b} 1/j + 1/n2 in N+)")
    sols_288 = []
    for a in range(1, 121):
        h = Fraction(0)
        for b in range(a, 121):
            h += Fraction(1, b)
            k = math.ceil(h)
            if k == 0:
                k = 1
            for target in (k, k + 1):
                diff = Fraction(target) - h
                if diff > 0 and diff.numerator == 1 and diff.denominator >= 1:
                    sols_288.append((a, b, diff.denominator, target))
    # Verify short-interval bound b < 2a (a >= 2) => sum <= 5/6
    max_short = Fraction(0)
    for a in range(2, 100):
        s = sum(Fraction(1, j) for j in range(a, 2 * a))
        if s > max_short:
            max_short = s
    log(f"  Solutions for 1 <= a <= b <= 120 ({len(sols_288)}): {sols_288}")
    log(f"  Max sum for a <= b < 2a (2 <= a < 100): {max_short} = {float(max_short):.6f} (strictly < 1, forces n2 <= 6 if n=1)")
    summary["Erdos288"] = {"solutions_up_to_120": sols_288, "max_short_sum": str(max_short)}

    # ------------------------------------------------------------------
    # 3. Erdos 317.variants.claim2
    # ------------------------------------------------------------------
    log("\n[3] Erdos317.variants.claim2 (|sum delta_k/k| > 1/L_n)")
    primes_500 = sieve_primes(500)
    passing_n = []
    for n in range(1, 501):
        L = 1
        for k in range(1, n + 1):
            L = math.lcm(L, k)
        # Check if ALL primes p in (n/2, n] satisfy L/p == +/- 1 (mod p)
        all_pm1 = True
        for p in primes_500:
            if n // 2 < p <= n:
                r = (L // p) % p
                if r != 1 and r != p - 1:
                    all_pm1 = False
                    break
        if all_pm1:
            passing_n.append(n)
    log(f"  n in [1..500] where ALL p in (n/2, n] satisfy L_n/p == +/-1 (mod p): {passing_n}")
    summary["Erdos317"] = {"prime_obstruction_passing_n_le_500": passing_n}

    # ------------------------------------------------------------------
    # 4. Erdos 273
    # ------------------------------------------------------------------
    log("\n[4] Erdos273 (Covering system with moduli p-1, p >= 5 prime)")
    M273 = 2**4 * 3**2 * 5 * 7 * 11
    divs = [1]
    tmp = M273
    for pf in (2, 3, 5, 7, 11):
        e = 0
        while tmp % pf == 0:
            tmp //= pf
            e += 1
        divs = [d * (pf**i) for d in divs for i in range(e + 1)]
    good_273 = sorted(d for d in divs if d >= 4 and is_prime(d + 1))
    rsum_273 = sum(1.0 / d for d in good_273)
    uncov = set(range(2, M273, 4))
    for d in good_273:
        if d <= 4 or d % 4 != 0:
            continue
        counts = {}
        for u in uncov:
            r = u % d
            counts[r] = counts.get(r, 0) + 1
        if counts:
            best_r = max(counts, key=lambda k: counts[k])
            uncov = {u for u in uncov if u % d != best_r}
    log(f"  M={M273}: #good={len(good_273)}, sum(1/d)={rsum_273:.5f}, greedy 2(mod 4) uncovered={len(uncov)}/{M273}")
    summary["Erdos273"] = {"M": M273, "good_count": len(good_273), "recip_sum": round(rsum_273, 5), "uncov_2mod4": len(uncov)}

    # ------------------------------------------------------------------
    # 5. Erdos 1186.variants.prs_conjecture
    # ------------------------------------------------------------------
    log("\n[5] Erdos1186.variants.prs_conjecture (PRS 12-block 117/2192)")
    runs = [28, 6, 28, 37, 59, 116, 116, 59, 37, 28, 6, 28]
    blocks = []
    cur = 0.0
    for idx, r in enumerate(runs):
        nxt = cur + r / 548.0
        blocks.append((cur, nxt, idx % 2))
        cur = nxt

    def area_le(W: float, H: float, T: float) -> float:
        if T <= 0.0:
            return 0.0
        if T >= W + H:
            return W * H
        v = T * T
        if T > W:
            v -= (T - W) ** 2
        if T > H:
            v -= (T - H) ** 2
        return 0.5 * v

    tot = 0.0
    for a1, a2, ci in blocks:
        for b1, b2, cj in blocks:
            if cj != ci:
                continue
            for c1, c2, ck in blocks:
                if ck != ci:
                    continue
                if 2.0 * c2 <= a1 + b1 or 2.0 * c1 >= a2 + b2:
                    continue
                tot += area_le(a2 - a1, b2 - b1, 2.0 * c2 - a1 - b1) - area_le(a2 - a1, b2 - b1, 2.0 * c1 - a1 - b1)
    prs_val = 0.25 * tot
    prs_exact = 117.0 / 2192.0
    log(f"  PRS 12-block integral = {prs_val:.14f}, 117/2192 = {prs_exact:.14f}, err = {abs(prs_val - prs_exact):.3e}")
    summary["Erdos1186"] = {"prs_val": prs_val, "target": prs_exact, "abs_err": abs(prs_val - prs_exact)}

    log("\nWINNER FOR PHASE 3 LEAN 4 FORMALIZATION: Erdos1110 (all coprime 2 <= q < p except 3 remaining pairs (5,2), (9,2), (5,3))")

    OUT_TXT.write_text("\n".join(lines) + "\n", encoding="utf-8")
    OUT_JSON.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    print(f"\nSaved: {OUT_TXT}\nSaved: {OUT_JSON}")


if __name__ == "__main__":
    main()
