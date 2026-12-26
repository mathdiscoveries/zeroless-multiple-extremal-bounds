"""Hermetic exact integer/rational verification for zeroless-multiple-extremal-bounds."""

from fractions import Fraction
from ouropen_emit import Emitter


def digits_le(m: int, b: int) -> list[int]:
    """Return least-significant-first base-b digits of m > 0."""
    ds: list[int] = []
    x = m
    while x > 0:
        ds.append(x % b)
        x //= b
    return ds


def is_zeroless(m: int, b: int) -> bool:
    """Return True iff m > 0 has no digit 0 in base b."""
    if m <= 0:
        return False
    x = m
    while x > 0:
        if x % b == 0:
            return False
        x //= b
    return True


def repunit(b: int, j: int) -> int:
    """Exact base-b repunit R_j = sum_{i < j} b^i."""
    return sum(b**i for i in range(j))


def min_zeroless_mult(n: int, b: int) -> int:
    """Return exact Z_b(n) = least k >= 1 with k*n zeroless in base b."""
    k = 1
    while not is_zeroless(k * n, b):
        k += 1
    return k


def is_power_plus_one(n: int, b: int) -> bool:
    """Return True iff n = b^j + 1 for some j >= 1."""
    if n <= b:
        return False
    x = n - 1
    while x > 1 and x % b == 0:
        x //= b
    return x == 1


def order_mod(a: int, n: int) -> int:
    """Multiplicative order of a modulo n (assuming gcd(a, n) = 1, n >= 2)."""
    t = 1
    p = a % n
    while p != 1:
        p = (p * a) % n
        t += 1
    return t


def is_window_admissible(b: int, n: int) -> bool:
    """Return True iff some 1 <= g < L makes Nat.digits b n window-admissible."""
    ds = digits_le(n, b)
    L = len(ds)
    for g in range(1, L):
        ok = True
        for i in range(L - g + 1):
            s = sum(ds[i : i + g])
            if s < 1 or s > b - 1:
                ok = False
                break
        if ok:
            return True
    return False


def min_cantor_above(target: Fraction, b: int) -> tuple[Fraction, list[int]]:
    """Exact infimum {x in K_b : x > target} and its shortest prefix fixing the cylinder."""
    p = 0
    pref: list[int] = []
    for L in range(1, 25):
        for d in range(1, b):
            p_next = p * b + d
            lo = Fraction(p_next, b**L) + Fraction(1, (b - 1) * (b**L))
            hi = Fraction(p_next + 1, b**L)
            if hi > target:
                if lo > target:
                    return lo, pref + [d]
                p = p_next
                pref.append(d)
                break
    raise AssertionError("Failed to bracket target in Cantor set")


def main() -> None:
    e = Emitter()

    # Declared scan horizons (input_param:)
    b2_n_max = 101
    b3_scan_max = 5000
    b_ge4_scan_max = 2000
    b_ge4_max_base = 10
    repunit_j_max = 4
    fig_b4_xmax = 1200
    fig_b3_xmax = 3000

    e.emit("b2_n_max", b2_n_max, note="input_param:upper odd modulus horizon for base-2 scan")
    e.emit("b3_scan_max", b3_scan_max, note="input_param:upper modulus horizon for base-3 scan")
    e.emit("b_ge4_scan_max", b_ge4_scan_max, note="input_param:upper modulus horizon for bases 4..10 scan")
    e.emit("b_ge4_max_base", b_ge4_max_base, note="input_param:maximum base checked in finite b >= 4 scan")
    e.emit("repunit_j_max", repunit_j_max, note="input_param:maximum exponent j in finite repunit-family verification")
    e.emit("fig_b4_xmax", fig_b4_xmax, note="input_param:upper modulus plotted in base-4 ratio figure")
    e.emit("fig_b3_xmax", fig_b3_xmax, note="input_param:upper modulus plotted in base-3 vs base-10 figure")

    # 1. Exact repunit family Z_b(a*b^j + 1) = R_j across 2 <= b <= 10, 1 <= j <= 4, 1 <= a < b
    repunit_pairs = 0
    repunit_ok = True
    for b in range(2, b_ge4_max_base + 1):
        for j in range(1, repunit_j_max + 1):
            rj = repunit(b, j)
            if (b - 1) * rj + 1 != b**j:
                repunit_ok = False
            for a in range(1, b):
                n = a * (b**j) + 1
                if min_zeroless_mult(n, b) != rj:
                    repunit_ok = False
                repunit_pairs += 1
    e.check("repunit_family_all_exact", repunit_ok)
    e.emit("repunit_pairs_checked", repunit_pairs, note="Total (b,j,a) triples verified for Z_b(a*b^j+1)=R_j")

    # 2. Base-2 exact criterion and scan for odd 3 <= n <= b2_n_max
    b2_tested = 0
    b2_failures: list[tuple[int, int, int]] = []
    b2_pass_small: list[tuple[int, int]] = []
    b2_all_ok = True
    for n in range(3, b2_n_max + 1, 2):
        b2_tested += 1
        t = order_mod(2, n)
        pow2_m1 = (1 << t) - 1
        if pow2_m1 % n != 0:
            b2_all_ok = False
        k_ord = pow2_m1 // n
        if n <= 23 and min_zeroless_mult(n, 2) != k_ord:
            b2_all_ok = False
        holds_ineq = k_ord + 2 <= n
        if holds_ineq != ((1 << t) <= (n - 1) ** 2):
            b2_all_ok = False
        if holds_ineq:
            if (k_ord + 2 == n) != is_power_plus_one(n, 2):
                b2_all_ok = False
            if n < 11:
                b2_pass_small.append((n, k_ord))
        else:
            b2_failures.append((n, t, k_ord))

    e.check("b2_criterion_all_exact", b2_all_ok)
    e.check("b2_small_all_pass", [x[0] for x in b2_pass_small] == [3, 5, 7, 9])
    e.check("b2_first_failure_is_11", b2_failures[0] == (11, 10, 93))
    e.emit("b2_tested", b2_tested, note="Count of odd moduli n in [3, 101] checked in base 2")
    e.emit("b2_fail_count", len(b2_failures), note="Count of odd moduli n in [3, 101] failing C(2)")
    e.emit("b2_first_fail", b2_failures[0][0], note="Least base-2 failure modulus")
    e.emit("b2_ord_11", b2_failures[0][1], note="Multiplicative order ord_11(2)")
    e.emit("b2_z_11", b2_failures[0][2], note="Minimal base-2 zeroless multiplier Z_2(11)")
    e.emit("b2_lhs_11", b2_failures[0][2] + 2, note="Z_2(11) + 2")
    e.emit("b2_ex_11", b2_failures[0][2] + 2 - b2_failures[0][0], note="Excess at n = 11")
    e.emit("b2_prod_11", b2_failures[0][0] * b2_failures[0][2], note="Least base-2 zeroless multiple 93*11 = 1023")
    e.emit("b2_fail_n_13", b2_failures[1][0], note="Second base-2 failure modulus n = 13")
    e.emit("b2_ord_13", b2_failures[1][1], note="Multiplicative order ord_13(2)")
    e.emit("b2_z_13", b2_failures[1][2], note="Minimal base-2 zeroless multiplier Z_2(13)")
    e.emit("b2_lhs_13", b2_failures[1][2] + 2, note="Z_2(13) + 2")
    e.emit("b2_ex_13", b2_failures[1][2] + 2 - b2_failures[1][0], note="Excess at n = 13")
    e.emit("b2_fail_n_19", b2_failures[2][0], note="Third base-2 failure modulus n = 19")
    e.emit("b2_ord_19", b2_failures[2][1], note="Multiplicative order ord_19(2)")
    e.emit("b2_z_19", b2_failures[2][2], note="Minimal base-2 zeroless multiplier Z_2(19)")
    e.emit("b2_lhs_19", b2_failures[2][2] + 2, note="Z_2(19) + 2")
    e.emit("b2_ex_19", b2_failures[2][2] + 2 - b2_failures[2][0], note="Excess at n = 19")
    e.emit("b2_fail_n_23", b2_failures[3][0], note="Fourth base-2 failure modulus n = 23")
    e.emit("b2_ord_23", b2_failures[3][1], note="Multiplicative order ord_23(2)")
    e.emit("b2_z_23", b2_failures[3][2], note="Minimal base-2 zeroless multiplier Z_2(23)")
    e.emit("b2_lhs_23", b2_failures[3][2] + 2, note="Z_2(23) + 2")
    e.emit("b2_ex_23", b2_failures[3][2] + 2 - b2_failures[3][0], note="Excess at n = 23")

    # 3. Base-3 exhaustive scan 3 < n <= 5000 (3 not dividing n)
    b3_below_count = 0
    b3_lt27_admissible = 0
    b3_interval_div3 = 0
    b3_interval_eq = 0
    b3_interval_strict = 0
    b3_interval_max_z = 0
    b3_eq_below: list[int] = []
    b3_fails: list[tuple[int, int, int]] = []
    b3_window_below = 0
    b3_all_ok = True
    for n in range(4, b3_scan_max + 1):
        if n % 3 == 0:
            if 27 <= n < 2362:
                b3_interval_div3 += 1
            continue
        k = min_zeroless_mult(n, 3)
        lhs = 2 * k + 2
        if n < 2362:
            b3_below_count += 1
            if n < 27:
                b3_lt27_admissible += 1
            elif lhs == n:
                b3_interval_eq += 1
            else:
                b3_interval_strict += 1
                if k > b3_interval_max_z:
                    b3_interval_max_z = k
            if lhs > n or ((lhs == n) != is_power_plus_one(n, 3)):
                b3_all_ok = False
            if lhs == n:
                b3_eq_below.append(n)
            if is_window_admissible(3, n):
                b3_window_below += 1
        if lhs > n:
            b3_fails.append((n, k, lhs - n))
        elif lhs == n and not is_power_plus_one(n, 3):
            b3_all_ok = False

    b3_interval_slots = b3_interval_div3 + b3_interval_eq + b3_interval_strict
    e.check(
        "b3_interval_partition_exact",
        b3_interval_slots == b3_fails[0][0] - (3**3)
        and b3_lt27_admissible + b3_interval_eq + b3_interval_strict == b3_below_count,
    )
    e.check("b3_scan_all_exact", b3_all_ok)
    e.check("b3_eq_list", b3_eq_below == [4, 10, 28, 82, 244, 730, 2188])
    e.check("b3_fails_list", [x[0] for x in b3_fails] == [2362, 2644, 2812])
    e.check("b3_2362_z", b3_fails[0] == (2362, 1324, 288))
    e.check("b3_2644_z", b3_fails[1] == (2644, 2716, 2790))
    e.check("b3_2812_z", b3_fails[2] == (2812, 2575, 2340))

    b3_f0_n, b3_f0_z, b3_f0_ex = b3_fails[0]
    b3_f1_n, b3_f1_z, b3_f1_ex = b3_fails[1]
    b3_f2_n, b3_f2_z, b3_f2_ex = b3_fails[2]

    e.emit("b3_below_count", b3_below_count, note="Admissible base-3 moduli in (3, 2362)")
    e.emit("b3_lt27_admissible", b3_lt27_admissible, note="Admissible base-3 moduli in (3, 27)")
    e.emit("b3_interval_slots", b3_interval_slots, note="Total integer slots in [27, 2361]")
    e.emit("b3_interval_div3", b3_interval_div3, note="Multiples of 3 in [27, 2361]")
    e.emit("b3_interval_eq", b3_interval_eq, note="Power-plus-one equality moduli 3^j+1 in [27, 2361]")
    e.emit("b3_interval_strict", b3_interval_strict, note="Strict-witness moduli in [27, 2361]")
    e.emit("b3_interval_max_z", b3_interval_max_z, note="Maximum exact Z_3(n) across the 1,551 strict moduli in [27, 2361]")
    e.emit("b3_eq_count", len(b3_eq_below), note="Equality moduli 3^j+1 in (3, 2362)")
    e.emit("b3_window_below", b3_window_below, note="Window-admissible base-3 moduli in (3, 2362)")
    e.emit("b3_first_fail", b3_f0_n, note="Least base-3 failure modulus")
    e.emit("b3_z_2362", b3_f0_z, note="Exact Z_3(2362)")
    e.emit("b3_lhs_2362", 2 * b3_f0_z + 2, note="2*Z_3(2362) + 2")
    e.emit("b3_excess_2362", b3_f0_ex, note="Excess 2*Z_3(2362) + 2 - 2362")
    e.emit("b3_prod_2362", b3_f0_z * b3_f0_n, note="Minimal base-3 zeroless multiple of 2362")
    e.emit("b3_fails_5000", len(b3_fails), note="Total base-3 failures in (3, 5000]")
    e.emit("b3_second_fail", b3_f1_n, note="Second base-3 failure modulus")
    e.emit("b3_z_2644", b3_f1_z, note="Exact Z_3(2644)")
    e.emit("b3_lhs_2644", 2 * b3_f1_z + 2, note="2*Z_3(2644) + 2")
    e.emit("b3_excess_2644", b3_f1_ex, note="Excess at n = 2644")
    e.emit("b3_t0_n", b3_f2_n, note="Base-3 infinite family t=0 modulus (3^9+1)/7")
    e.emit("b3_t0_z", b3_f2_z, note="Exact Z_3(2812)")
    e.emit("b3_lhs_2812", 2 * b3_f2_z + 2, note="2*Z_3(2812) + 2")
    e.emit("b3_t0_excess", b3_f2_ex, note="Excess at n = 2812")
    e.emit("b3_t0_prod", b3_f2_z * b3_f2_n, note="Minimal base-3 zeroless multiple of 2812")
    b3_t0_prod_b3 = "".join(str(d) for d in reversed(digits_le(b3_f2_z * b3_f2_n, 3)))
    e.emit("b3_t0_prod_b3", b3_t0_prod_b3, note="Base-3 digit string of minimal zeroless multiple of 2812")

    # 4. Base-3 infinite family structural checks (t = 0, 1, 2) and Cantor gap at r/7
    b3_fam_ok = True
    fam_entries: list[tuple[int, int]] = []
    for t in range(3):
        j = 6 * t + 9
        num = 3**j + 1
        if num % 7 != 0:
            b3_fam_ok = False
        n_t = num // 7
        cutoff_t = 7 * (3 ** (6 * t + 5))
        if n_t % 729 != 625 or n_t % 3 == 0:
            b3_fam_ok = False
        fam_entries.append((n_t, cutoff_t))
    e.check("b3_infinite_family_congruences", b3_fam_ok)
    e.emit("b3_t0_cutoff", fam_entries[0][1], note="Theorem lower cutoff 7*3^5 for t=0")
    e.emit("b3_t1_n", fam_entries[1][0], note="Base-3 infinite family t=1 modulus (3^15+1)/7")
    e.emit("b3_t1_cutoff", fam_entries[1][1], note="Theorem lower cutoff 7*3^11 for t=1")

    low6_ok = all(0 in [(((625 * r) % 729) // (3**i)) % 3 for i in range(6)] for r in range(1, 7))
    bad_top4 = [11, 12, 23, 24, 34, 35, 46, 47, 57, 58, 69]
    top4_ok = all(0 in [(q // (3**i)) % 3 for i in range(4)] for q in bad_top4)
    q70_ok = 0 not in [(70 // (3**i)) % 3 for i in range(4)]
    e.check("b3_low6_and_top4_obstructions", low6_ok and top4_ok and q70_ok)

    cap_3_7 = Fraction(1, 2 * 49)
    k3_info = [min_cantor_above(Fraction(r, 7), 3) for r in range(1, 7)]
    k3_gaps = [lo - Fraction(r, 7) for r, (lo, _pref) in enumerate(k3_info, start=1)]
    e.check("b3_k3_all_six_gaps_gt_cap", all(g > cap_3_7 for g in k3_gaps))
    e.check("b3_k3_gap_r6_exact", k3_gaps[5] == Fraction(5, 378))
    e.check("b3_k3_r6_next_point_exact", k3_info[5][0] == Fraction(47, 54))
    e.emit("b3_k3_min_gap_num", k3_gaps[5].numerator, note="Numerator of smallest K_3 right-hand gap at 6/7 (5/378)")
    e.emit("b3_k3_min_gap_den", k3_gaps[5].denominator, note="Denominator of smallest K_3 right-hand gap at 6/7 (5/378)")
    e.emit("b3_k3_r6_next_num", k3_info[5][0].numerator, note="Numerator of inf{x in K_3 : x > 6/7} = 47/54")
    e.emit("b3_k3_r6_next_den", k3_info[5][0].denominator, note="Denominator of inf{x in K_3 : x > 6/7} = 47/54")
    e.emit("b3_k3_r1_num", k3_gaps[0].numerator, note="K_3 right-hand gap numerator at 1/7")
    e.emit("b3_k3_r1_den", k3_gaps[0].denominator, note="K_3 right-hand gap denominator at 1/7")
    e.emit("b3_k3_r2_num", k3_gaps[1].numerator, note="K_3 right-hand gap numerator at 2/7")
    e.emit("b3_k3_r2_den", k3_gaps[1].denominator, note="K_3 right-hand gap denominator at 2/7")
    e.emit("b3_k3_r3_num", k3_gaps[2].numerator, note="K_3 right-hand gap numerator at 3/7")
    e.emit("b3_k3_r3_den", k3_gaps[2].denominator, note="K_3 right-hand gap denominator at 3/7")
    e.emit("b3_k3_r4_num", k3_gaps[3].numerator, note="K_3 right-hand gap numerator at 4/7")
    e.emit("b3_k3_r4_den", k3_gaps[3].denominator, note="K_3 right-hand gap denominator at 4/7")
    e.emit("b3_k3_r5_num", k3_gaps[4].numerator, note="K_3 right-hand gap numerator at 5/7")
    e.emit("b3_k3_r5_den", k3_gaps[4].denominator, note="K_3 right-hand gap denominator at 5/7")
    e.emit("b3_k3_cap_den", cap_3_7.denominator, note="Denominator of asymptotic cap 1/98 for b=3, d=7")
    # Outward-safe 5-decimal bounds: ceiling for upper cap 1/98, floor for lower gap 5/378
    cap_hi_5dp_int = (100000 * cap_3_7.numerator + cap_3_7.denominator - 1) // cap_3_7.denominator
    gap6_lo_5dp_int = (100000 * k3_gaps[5].numerator) // k3_gaps[5].denominator
    e.check(
        "b3_k3_outward_decimal_enclosure",
        cap_3_7 < Fraction(cap_hi_5dp_int, 100000) < Fraction(gap6_lo_5dp_int, 100000) < k3_gaps[5],
    )
    e.emit("b3_k3_cap_hi_5dp", f"0.{cap_hi_5dp_int:05d}", note="Outward-safe 5-decimal ceiling bound above 1/98")
    e.emit("b3_k3_min_gap_lo_5dp", f"0.{gap6_lo_5dp_int:05d}", note="Outward-safe 5-decimal floor bound below 5/378")
    gap_margin = k3_gaps[5] - cap_3_7
    t0_finite_corr = Fraction((7 - 1) ** 2, (3 - 1) * (7**2) * (3**9))
    e.check("b3_k3_t0_corr_lt_margin", t0_finite_corr < gap_margin)
    e.emit("b3_k3_margin_num", gap_margin.numerator, note="Numerator of exact gap margin 5/378 - 1/98 = 4/1323")
    e.emit("b3_k3_margin_den", gap_margin.denominator, note="Denominator of exact gap margin 5/378 - 1/98 = 4/1323")
    e.emit("b3_k3_t0_corr_num", t0_finite_corr.numerator, note="Numerator of t=0 finite correction 36/(98*3^9) = 2/107163")
    e.emit("b3_k3_t0_corr_den", t0_finite_corr.denominator, note="Denominator of t=0 finite correction 36/(98*3^9) = 2/107163")

    # 5. Exhaustive b >= 4 scan: 4 <= b <= 10, b < n <= 2000 (covers ALL b < n < b^3 and beyond)
    b_ge4_total_pairs = 0
    b_ge4_cube_pairs = 0
    b_ge4_beyond_cube_pairs = 0
    b_ge4_eq_total = 0
    b_ge4_all_ok = True
    runner_ups: dict[int, tuple[int, int, Fraction]] = {}
    for b in range(4, b_ge4_max_base + 1):
        best_r = Fraction(0)
        best_n = 0
        best_z = 0
        for n in range(b + 1, b_ge4_scan_max + 1):
            if n % b == 0:
                continue
            b_ge4_total_pairs += 1
            if n < b**3:
                b_ge4_cube_pairs += 1
            else:
                b_ge4_beyond_cube_pairs += 1
            k = min_zeroless_mult(n, b)
            lhs = (b - 1) * k + 2
            is_eq = is_power_plus_one(n, b)
            if lhs > n or ((lhs == n) != is_eq):
                b_ge4_all_ok = False
            if is_eq:
                b_ge4_eq_total += 1
            elif n > b * b:
                ratio = Fraction((b - 1) * k, n - 2)
                if ratio > best_r:
                    best_r = ratio
                    best_n = n
                    best_z = k
        runner_ups[b] = (best_n, best_z, best_r)

    e.check("b_ge4_scan_zero_failures_exact_eq", b_ge4_all_ok)
    e.emit("b_ge4_total_pairs", b_ge4_total_pairs, note="Total admissible (b,n) pairs verified for 4<=b<=10, b<n<=2000")
    e.emit("b_ge4_cube_pairs", b_ge4_cube_pairs, note="Subset with b < n < b^3 (covered by Corollary 6)")
    e.emit("b_ge4_beyond_cube_pairs", b_ge4_beyond_cube_pairs, note="Subset with b^3 <= n <= 2000 (beyond Corollary 6)")
    e.emit("b_ge4_eq_total", b_ge4_eq_total, note="Total equality cases n = b^j + 1 across 4<=b<=10, b<n<=2000")

    for b in range(4, b_ge4_max_base + 1):
        rn, rz, rr = runner_ups[b]
        e.emit(f"b{b}_runner_n", rn, note=f"Base-{b} runner-up n > b^2 outside b^j+1")
        e.emit(f"b{b}_runner_z", rz, note=f"Base-{b} runner-up Z_{b}(n)")
        e.emit(f"b{b}_runner_num", rr.numerator, note=f"Base-{b} runner-up exact ratio numerator")
        e.emit(f"b{b}_runner_den", rr.denominator, note=f"Base-{b} runner-up exact ratio denominator")

    # 6. Cantor-set displacement exact rational witnesses (Proposition 13)
    witnesses = [
        ("w4_205", 4, 5, 5, 205, 1, 2, False),
        ("w4_20165", 4, 9, 13, 20165, 45, 8, True),
        ("w5_279018", 5, 9, 7, 279018, 66, 5, True),
    ]
    for tag, b, j, d, n, m, r, check_min in witnesses:
        k = d * m + r
        low = m + r * n
        x = (Fraction(low) + Fraction(1, b - 1)) / (b**j)
        delta = x - Fraction(r, d)
        formula = (Fraction(k, d) + Fraction(1, b - 1)) / (b**j)
        cap = (Fraction(1) + Fraction((d - 1) ** 2, b**j)) / ((b - 1) * (d**2))
        ok = (
            d * n == b**j + 1
            and (b - 1) * k + 2 <= n
            and is_zeroless(k * n, b)
            and low < b**j
            and delta == formula
            and delta > 0
            and delta <= cap
            and (not check_min or min_zeroless_mult(n, b) == k)
        )
        e.check(f"cantor_witness_{tag}", ok)
        e.emit(f"{tag}_n", n, note=f"Cantor-gap witness modulus ({tag})")
        e.emit(f"{tag}_k", k, note=f"Cantor-gap witness multiplier k = d*m + r ({tag})")
        e.emit(f"{tag}_m", m, note=f"Cantor-gap witness quotient m ({tag})")
        e.emit(f"{tag}_gap_num", delta.numerator, note=f"Exact displacement numerator ({tag})")
        e.emit(f"{tag}_gap_den", delta.denominator, note=f"Exact displacement denominator ({tag})")
        e.emit(f"{tag}_cap_num", cap.numerator, note=f"Exact displacement cap numerator ({tag})")
        e.emit(f"{tag}_cap_den", cap.denominator, note=f"Exact displacement cap denominator ({tag})")

    e.save()


if __name__ == "__main__":
    main()
