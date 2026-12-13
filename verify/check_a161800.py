#!/usr/bin/env python3
# Copyright 2026 Lucas Daniel Flowers
# SPDX-License-Identifier: Apache-2.0
"""Standalone exact verification suite for Paul D. Hanna's OEIS A161800-A161804 cluster.

Uses Python standard-library int and fractions.Fraction arithmetic only.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
import sys
from typing import Callable

# ---------------------------------------------------------------------------
# Numerical integer-prefix fixtures transcribed for convention checking from
# The On-Line Encyclopedia of Integer Sequences (https://oeis.org), copyright
# The OEIS Foundation Inc., licensed under The OEIS End-User License Agreement
# (https://oeis.org/wiki/The_OEIS_End-User_License_Agreement, CC BY-SA 4.0).
# Pinned archival snapshot:
#   https://github.com/oeis/oeisdata/tree/a127d46de33c653c365bc87c6eea87620fd4dba7
# Sequence entries and authors:
#   - A161800, A161801, A161802, A161803, A161804 (seq/A161/A161800..804.seq),
#     A162552 (seq/A162/A162552.seq): Paul D. Hanna (Jul 2009).
#   - A002129 (seq/A002/A002129.seq), A038500 (seq/A038/A038500.seq),
#     A127392 (seq/A127/A127392.seq): N. J. A. Sloane.
#   - A006519 (seq/A006/A006519.seq): N. J. A. Sloane and Simon Plouffe.
#   - A132977, A132978 (seq/A132/A132977..978.seq), A092848 (seq/A092/A092848.seq):
#     Michael Somos.
# Only short integer DATA prefixes are included below; no OEIS prose is copied.
# ---------------------------------------------------------------------------

OEIS_A161800_PREFIX: list[int] = [
    1, 2, 0, 0, -6, -16, 0, 0, -8, 18, 0, 0, 112, 176, 0, 0,
    -86, -544, 0, 0, -752, -160, 0, 0, 1360, 2834, 0, 0, 1216, -5104, 0, 0,
    -5384, 3232, 0, 0, 10762, 18032, 0, 0, -8176, -68992, 0, 0, -59888, 48400, 0, 0,
    130160, 143074, 0, 0, 47696, -343088, 0, 0,
]

OEIS_A161801_PREFIX: list[int] = [
    1, -6, -8, 112, -86, -752, 1360, 1216, -5384, 10762, -8176, -59888,
    130160, 47696, -306336, 485952, -632982, -1582304, 4638088, 343120,
    -6514672, 8034464, -16636656, -20670528, 82724176, 17877578,
    -114481936, 52539968, -178638656,
]

OEIS_A161802_PREFIX: list[int] = [
    2, -16, 18, 176, -544, -160, 2834, -5104, 3232, 18032, -68992, 48400,
    143074, -343088, 461344, 63888, -2298880, 2963520, 1387424, -5145536,
    10416514, -9297312, -31084704, 42991712, 34760672, -51170800,
    81567168, -94111088,
]

OEIS_A002129_PREFIX: list[int] = [
    1, -1, 4, -5, 6, -4, 8, -13, 13, -6, 12, -20, 14, -8, 24, -29,
    18, -13, 20, -30, 32, -12, 24, -52, 31, -14, 40, -40, 30, -24, 32, -61,
    48, -18, 48, -65, 38, -20, 56, -78, 42, -32, 44, -60, 78, -24, 48, -116,
    57, -31, 72, -70, 54, -40, 72, -104, 80, -30, 60, -120, 62, -32, 104, -125,
]

OEIS_A006519_PREFIX: list[int] = [
    1, 2, 1, 4, 1, 2, 1, 8, 1, 2, 1, 4, 1, 2, 1, 16,
    1, 2, 1, 4, 1, 2, 1, 8, 1, 2, 1, 4, 1, 2, 1, 32,
    1, 2, 1, 4, 1, 2, 1, 8, 1, 2, 1, 4, 1, 2, 1, 16,
    1, 2, 1, 4, 1, 2, 1, 8, 1, 2, 1, 4, 1, 2, 1, 64,
]

OEIS_A127392_PREFIX: list[int] = [
    2, -4, 10, -20, 36, -64, 110, -180, 288, -452, 692, -1044, 1554,
    -2276, 3296, -4724, 6696, -9408, 13108, -18112, 24850, -33864, 45844,
    -61696, 82564, -109892, 145536, -191828, 251684, -328804, 427802, -554408,
    715808, -920896, 1180660, -1508736, 1921896, -2440740, 3090612,
]

OEIS_A162552_PREFIX: list[int] = [
    1, -1, 1, 3, -4, 5, -6, 3, 10, -16, 23, -27, 14, 6, -34, 83,
    -101, 86, -37, -72, 204, -309, 346, -243, -29, 454, -908, 1214,
    -1130, 470, 776, -2413, 3884, -4421, 3244, 162, -5438, 11285,
    -15352, 14688, -6887, -8640, 29241, -48353, 56270, -42850, 1834,
]

OEIS_A161803_PREFIX: list[int] = [
    1, 2, 0, -2, 6, 12, 0, -8, 24, 44, 0, -30, 54, 104, 0, -60,
    238, 466, 0, -402, 924, 1892, 0, -1228, 3264, 6006, 0, -4052,
    6688, 13052, 0, -7452, 16536, 32140, 0, -24828, 39660, 85744, 0,
    -53592, 114336, 212406, 0, -141090, 190754, 386956, 0, -216572, 136078,
]

OEIS_A038500_PREFIX: list[int] = [
    1, 1, 3, 1, 1, 3, 1, 1, 9, 1, 1, 3, 1, 1, 3, 1, 1, 9,
    1, 1, 3, 1, 1, 3, 1, 1, 27, 1, 1, 3, 1, 1, 3, 1, 1, 9,
]

OEIS_A161804_PREFIX: list[int] = [
    1, 3, 3, 12, 30, 27, 66, 141, 111, 255, 513, 378, 903, 1815, 1356,
    2970, 5727, 4131, 8571, 15882, 10881, 23001, 42417, 29106, 59763,
    108165, 73500, 145164, 255831, 167643, 333693, 585258, 382053,
    751059, 1302966, 849339, 1623009, 2762349,
]

OEIS_A132977_PREFIX: list[int] = [
    1, 2, 5, 12, 26, 50, 92, 168, 295, 496, 818, 1332, 2126, 3324,
    5126, 7824, 11793, 17548, 25857, 37788, 54734, 78578, 111968, 158496,
]

OEIS_A132978_PREFIX: list[int] = [
    1, 3, 7, 15, 32, 63, 114, 201, 350, 591, 967, 1554, 2468, 3855,
    5916, 8970, 13471, 20007, 29384, 42771, 61784, 88530, 125838, 177642,
]

OEIS_A092848_PREFIX: list[int] = [
    1, -1, 0, 2, -2, -1, 4, -4, -1, 8, -8, -2, 14, -14, -4,
    24, -23, -6, 40, -38, -10, 63, -60, -16,
]


def vp_and_coprime_part(n: int, p: int) -> tuple[int, int]:
    if n <= 0 or p <= 1:
        raise ValueError("n >= 1 and p >= 2 required")
    a = 0
    m = n
    while m % p == 0:
        m //= p
        a += 1
    return a, m


def v2_and_odd_part(n: int) -> tuple[int, int]:
    return vp_and_coprime_part(n, 2)


def build_sigma1_and_a002129(n_max: int) -> tuple[list[int], list[int], list[int]]:
    sigma1 = [0] * (n_max + 1)
    a002129 = [0] * (n_max + 1)
    a006519 = [0] * (n_max + 1)
    for d in range(1, n_max + 1):
        signed_d = d if (d & 1) == 1 else -d
        for mult in range(d, n_max + 1, d):
            sigma1[mult] += d
            a002129[mult] += signed_d
    for n in range(1, n_max + 1):
        a006519[n] = n & -n
    return sigma1, a002129, a006519


def series_mul_int(f: list[int], g: list[int], deg: int) -> list[int]:
    out = [0] * (deg + 1)
    f_lim = min(len(f) - 1, deg)
    g_len = len(g)
    for i in range(f_lim + 1):
        fi = f[i]
        if fi == 0:
            continue
        j_lim = min(g_len - 1, deg - i)
        for j in range(j_lim + 1):
            out[i + j] += fi * g[j]
    return out


def series_pow_int(f: list[int], exp: int, deg: int) -> list[int]:
    res = [1] + [0] * deg
    base = f[: deg + 1]
    k = exp
    while k > 0:
        if k & 1:
            res = series_mul_int(res, base, deg)
        base = series_mul_int(base, base, deg)
        k >>= 1
    return res


def series_inv_unit_int(f: list[int], deg: int) -> list[int]:
    if not f or f[0] not in (1, -1):
        raise ValueError("Unit constant term in Z[[q]] must be 1 or -1")
    u0 = f[0]
    inv = [0] * (deg + 1)
    inv[0] = u0
    f_len = len(f)
    for n in range(1, deg + 1):
        acc = 0
        k_lim = min(n, f_len - 1)
        for k in range(1, k_lim + 1):
            acc += f[k] * inv[n - k]
        inv[n] = -u0 * acc
    return inv


def series_log_deriv_coeffs_int(f: list[int], deg: int) -> list[int]:
    """Returns c_f[0..deg] where q * f'(q) = (sum_{n>=1} c_f[n] q^n) * f(q)."""
    inv_f = series_inv_unit_int(f, deg)
    theta_f = [n * f[n] for n in range(deg + 1)]
    return series_mul_int(theta_f, inv_f, deg)


def build_theta3_and_theta2_norm(deg_theta3: int, deg_theta2: int) -> tuple[list[int], list[int]]:
    theta3 = [0] * (deg_theta3 + 1)
    m = 0
    while m * m <= deg_theta3:
        theta3[m * m] += 1 if m == 0 else 2
        m += 1

    theta2_norm = [0] * (deg_theta2 + 1)
    k = 0
    while k * (k + 1) <= deg_theta2:
        theta2_norm[k * (k + 1)] += 2
        k += 1
    return theta3, theta2_norm


def build_squares_and_triangular(deg: int) -> tuple[list[int], list[int], list[int]]:
    """Builds S_sq(q) = sum_{n>=0} q^(n^2), psi_obl(q) = sum_{n>=0} q^(n(n+1)), psi(q) = sum_{n>=0} q^(n(n+1)/2)."""
    s_sq = [0] * (deg + 1)
    n = 0
    while n * n <= deg:
        s_sq[n * n] += 1
        n += 1

    psi_obl = [0] * (deg + 1)
    k = 0
    while k * (k + 1) <= deg:
        psi_obl[k * (k + 1)] += 1
        k += 1

    psi = [0] * (deg + 1)
    m = 0
    while (m * (m + 1)) // 2 <= deg:
        psi[(m * (m + 1)) // 2] += 1
        m += 1
    return s_sq, psi_obl, psi


def rational_exp_from_log(log_series: list[Fraction], n_max: int) -> list[Fraction]:
    """Exact exp(L(q)) in Q[[q]] via q * E'(q) = (q * L'(q)) * E(q), E(0) = 1."""
    if log_series[0] != 0:
        raise ValueError("Constant term of L(q) must be 0")
    exp_coeffs = [Fraction(0)] * (n_max + 1)
    exp_coeffs[0] = Fraction(1)
    scaled = [Fraction(k) * log_series[k] for k in range(n_max + 1)]
    for n in range(1, n_max + 1):
        acc = Fraction(0)
        for k in range(1, n + 1):
            acc += scaled[k] * exp_coeffs[n - k]
        exp_coeffs[n] = acc / n
    return exp_coeffs


def literal_taylor_exp_from_log(log_series: list[Fraction], deg: int) -> list[Fraction]:
    """Direct truncated sum_{m=0}^deg (1 / m!) * L(q)^m in Q[[q]] mod q^(deg+1)."""
    if log_series[0] != 0:
        raise ValueError("Constant term of L(q) must be 0")
    total = [Fraction(0)] * (deg + 1)
    total[0] = Fraction(1)
    term = [Fraction(0)] * (deg + 1)
    term[0] = Fraction(1)
    for m in range(1, deg + 1):
        nxt = [Fraction(0)] * (deg + 1)
        inv_m = Fraction(1, m)
        for i in range(m - 1, deg):
            ti = term[i]
            if ti == 0:
                continue
            for j in range(1, deg - i + 1):
                lj = log_series[j]
                if lj != 0:
                    nxt[i + j] += ti * lj
        for d in range(m, deg + 1):
            nxt[d] *= inv_m
            total[d] += nxt[d]
        term = nxt
    return total


def euler_product_series(exponents: Callable[[int], int], deg: int) -> list[int]:
    """Computes prod_{k=1}^deg (1 - q^k)^(-exponents(k)) in Z[[q]] mod q^(deg+1)."""
    res = [1] + [0] * deg
    for k in range(1, deg + 1):
        ek = exponents(k)
        if ek == 0:
            continue
        if ek < 0:
            for _ in range(-ek):
                for d in range(deg, k - 1, -1):
                    res[d] -= res[d - k]
        else:
            for _ in range(ek):
                for d in range(k, deg + 1):
                    res[d] += res[d - k]
    return res


def eta_quotient_series(factors: list[tuple[int, int]], deg: int) -> list[int]:
    """Computes prod_{(step, power)} (q^step; q^step)_oo^power in Z[[q]] mod q^(deg+1)."""
    res = [1] + [0] * deg
    for step, power in factors:
        for k in range(step, deg + 1, step):
            if power > 0:
                for _ in range(power):
                    for d in range(deg, k - 1, -1):
                        res[d] -= res[d - k]
            elif power < 0:
                for _ in range(-power):
                    for d in range(k, deg + 1):
                        res[d] += res[d - k]
    return res


def extract_euler_exponents_from_unit_series(f: list[int], deg: int) -> list[int]:
    """Extracts b[1..deg] in Z such that f(q) = prod_{k>=1} (1 - q^k)^(-b[k]) mod q^(deg+1)."""
    rem = f[: deg + 1]
    b = [0] * (deg + 1)
    for k in range(1, deg + 1):
        bk = rem[k]
        b[k] = bk
        if bk > 0:
            for _ in range(bk):
                for d in range(deg, k - 1, -1):
                    rem[d] -= rem[d - k]
        elif bk < 0:
            for _ in range(-bk):
                for d in range(k, deg + 1):
                    rem[d] += rem[d - k]
    return b


def hanna_euler_exponent(k: int) -> int:
    a, _ = v2_and_odd_part(k)
    return 2 if a == 0 else 3 * (1 - (1 << a))


def common_factor_F_exponent(k: int) -> int:
    b, _ = v2_and_odd_part(k)
    return 4 * (1 - 3 * (1 << b))


def common_factor_M3_exponent(k: int) -> int:
    b, _ = vp_and_coprime_part(k, 3)
    mag = 4 * (3 ** (b + 1) - 1)
    return mag if (k & 1) == 1 else -mag


def check_rational_exponential_consistency(
    a_rat: list[Fraction], a_taylor: list[Fraction]
) -> tuple[bool, dict[str, object]]:
    deg = len(a_taylor) - 1
    mismatches = [n for n in range(deg + 1) if a_rat[n] != a_taylor[n]]
    return len(mismatches) == 0, {
        "taylor_degree_checked": deg,
        "mismatches": mismatches,
    }


def check_integrality(a_rat: list[Fraction]) -> tuple[bool, dict[str, object]]:
    non_int = [n for n, val in enumerate(a_rat) if val.denominator != 1]
    return len(non_int) == 0, {
        "degrees_checked": len(a_rat) - 1,
        "non_integer_indices": non_int,
    }


def check_oeis_prefixes(
    a_int: list[int],
    q0: list[int],
    q1: list[int],
    a002129: list[int],
    a006519: list[int],
    ratio_q1_over_q0: list[int],
) -> tuple[bool, dict[str, object]]:
    n_a = min(len(a_int), len(OEIS_A161800_PREFIX))
    n_q0 = min(len(q0), len(OEIS_A161801_PREFIX))
    n_q1 = min(len(q1), len(OEIS_A161802_PREFIX))
    n_2129 = min(len(a002129) - 1, len(OEIS_A002129_PREFIX))
    n_6519 = min(len(a006519) - 1, len(OEIS_A006519_PREFIX))
    n_127392 = min(len(ratio_q1_over_q0), len(OEIS_A127392_PREFIX))

    mis_a = [i for i in range(n_a) if a_int[i] != OEIS_A161800_PREFIX[i]]
    mis_q0 = [i for i in range(n_q0) if q0[i] != OEIS_A161801_PREFIX[i]]
    mis_q1 = [i for i in range(n_q1) if q1[i] != OEIS_A161802_PREFIX[i]]
    mis_2129 = [i + 1 for i in range(n_2129) if a002129[i + 1] != OEIS_A002129_PREFIX[i]]
    mis_6519 = [i + 1 for i in range(n_6519) if a006519[i + 1] != OEIS_A006519_PREFIX[i]]
    mis_127392 = [i for i in range(n_127392) if ratio_q1_over_q0[i] != OEIS_A127392_PREFIX[i]]

    ok = not (mis_a or mis_q0 or mis_q1 or mis_2129 or mis_6519 or mis_127392)
    return ok, {
        "A161800_terms_checked": n_a,
        "A161801_terms_checked": n_q0,
        "A161802_terms_checked": n_q1,
        "A002129_terms_checked": n_2129,
        "A006519_terms_checked": n_6519,
        "A127392_terms_checked": n_127392,
        "mismatches": {
            "A161800": mis_a,
            "A161801": mis_q0,
            "A161802": mis_q1,
            "A002129": mis_2129,
            "A006519": mis_6519,
            "A127392": mis_127392,
        },
    }


def check_two_adic_divisor_formula(
    sigma1: list[int], a002129: list[int], c_a: list[int]
) -> tuple[bool, dict[str, object]]:
    n_max = len(c_a) - 1
    mis_a002129: list[int] = []
    mis_c_a: list[int] = []
    for n in range(1, n_max + 1):
        a, m = v2_and_odd_part(n)
        pred_2129 = (3 - (1 << (a + 1))) * sigma1[m]
        pred_ca = (1 << (a + 1)) * pred_2129
        if a002129[n] != pred_2129:
            mis_a002129.append(n)
        if c_a[n] != pred_ca:
            mis_c_a.append(n)
    ok = (len(mis_a002129) == 0) and (len(mis_c_a) == 0)
    return ok, {
        "n_max": n_max,
        "a002129_mismatches": mis_a002129,
        "c_A_mismatches": mis_c_a,
    }


def check_euler_product_A(
    a_int: list[int], c_a: list[int], exp_fn: Callable[[int], int]
) -> tuple[bool, dict[str, object]]:
    n_max = len(a_int) - 1
    divisor_sum = [0] * (n_max + 1)
    for d in range(1, n_max + 1):
        val = d * exp_fn(d)
        for mult in range(d, n_max + 1, d):
            divisor_sum[mult] += val
    mis_div = [n for n in range(1, n_max + 1) if divisor_sum[n] != c_a[n]]
    prod_coeffs = euler_product_series(exp_fn, n_max)
    mis_series = [n for n in range(n_max + 1) if prod_coeffs[n] != a_int[n]]
    ok = (len(mis_div) == 0) and (len(mis_series) == 0)
    return ok, {
        "n_max": n_max,
        "divisor_log_mismatches": mis_div,
        "series_coeff_mismatches": mis_series,
    }


def check_theta3_log_deriv_cancellation(
    c_a: list[int], sigma1: list[int], theta3: list[int]
) -> tuple[bool, dict[str, object]]:
    n_max = len(c_a) - 1
    c_theta3_series = series_log_deriv_coeffs_int(theta3, n_max)

    mis_formula: list[int] = []
    mis_non_mult4: list[int] = []
    mis_mult4_closed: list[int] = []
    for n in range(1, n_max + 1):
        pred_t3 = 2 * sigma1[n]
        if (n & 1) == 0:
            pred_t3 -= 10 * sigma1[n // 2]
        if (n & 3) == 0:
            pred_t3 += 8 * sigma1[n // 4]
        if c_theta3_series[n] != pred_t3:
            mis_formula.append(n)
        diff = c_a[n] - c_theta3_series[n]
        if (n & 3) != 0:
            if diff != 0:
                mis_non_mult4.append(n)
        else:
            k = n // 4
            b, m = v2_and_odd_part(k)
            pred_diff = -32 * (1 << b) * ((1 << (b + 1)) - 1) * sigma1[m]
            if diff != pred_diff:
                mis_mult4_closed.append(n)
    ok = not (mis_formula or mis_non_mult4 or mis_mult4_closed)
    return ok, {
        "n_max": n_max,
        "c_theta3_formula_mismatches": mis_formula,
        "non_mult4_cancellation_mismatches": mis_non_mult4,
        "mult4_closed_form_mismatches": mis_mult4_closed,
    }


def check_mod4_vanishing(a_int: list[int]) -> tuple[bool, dict[str, object]]:
    n_max = len(a_int) - 1
    mis = [n for n in range(n_max + 1) if (n & 3) in (2, 3) and a_int[n] != 0]
    return len(mis) == 0, {
        "n_max": n_max,
        "residue_2_or_3_indices_checked": sum(1 for n in range(n_max + 1) if (n & 3) in (2, 3)),
        "mismatches": mis,
    }


def check_quadrasection_cross_product(
    q0: list[int], q1: list[int], theta3_x: list[int], theta2_norm_x: list[int]
) -> tuple[bool, dict[str, object]]:
    m1 = len(q1) - 1
    lhs = series_mul_int(q1, theta3_x, m1)
    rhs = series_mul_int(q0, theta2_norm_x, m1)
    mis = [d for d in range(m1 + 1) if lhs[d] != rhs[d]]
    return len(mis) == 0, {
        "quadrasection_degree_checked": m1,
        "mismatches": mis,
    }


def check_quadrasection_unit_quotient(
    q0: list[int], q1: list[int], theta3_x: list[int], theta2_norm_x: list[int]
) -> tuple[bool, dict[str, object]]:
    if not q0 or not theta3_x or q0[0] != 1 or theta3_x[0] != 1:
        return False, {"unit_constant_terms_ok": False, "mismatches": [0]}
    m1 = len(q1) - 1
    inv_q0 = series_inv_unit_int(q0, m1)
    inv_t3 = series_inv_unit_int(theta3_x, m1)
    ratio_lhs = series_mul_int(q1, inv_q0, m1)
    ratio_rhs = series_mul_int(theta2_norm_x, inv_t3, m1)
    mis = [d for d in range(m1 + 1) if ratio_lhs[d] != ratio_rhs[d]]
    return len(mis) == 0, {
        "unit_constant_terms_ok": True,
        "quadrasection_degree_checked": m1,
        "mismatches": mis,
        "ratio_prefix": ratio_lhs[: min(len(ratio_lhs), 16)],
    }


def check_common_factor_F_euler_product(
    a_int: list[int],
    q0: list[int],
    q1: list[int],
    theta3_q: list[int],
    theta3_x: list[int],
    theta2_norm_x: list[int],
    exp_f_fn: Callable[[int], int],
) -> tuple[bool, dict[str, object]]:
    n_max = len(a_int) - 1
    m0 = len(q0) - 1
    m1 = len(q1) - 1
    f_series = euler_product_series(exp_f_fn, m0)
    pred_q0 = series_mul_int(f_series, theta3_x, m0)
    pred_q1 = series_mul_int(f_series, theta2_norm_x, m1)

    f_expand_4 = [0] * (n_max + 1)
    for k in range(m0 + 1):
        if 4 * k <= n_max:
            f_expand_4[4 * k] = f_series[k]
    pred_a = series_mul_int(f_expand_4, theta3_q, n_max)

    mis_q0 = [d for d in range(m0 + 1) if pred_q0[d] != q0[d]]
    mis_q1 = [d for d in range(m1 + 1) if pred_q1[d] != q1[d]]
    mis_a = [n for n in range(n_max + 1) if pred_a[n] != a_int[n]]
    ok = not (mis_q0 or mis_q1 or mis_a)
    return ok, {
        "m0_checked": m0,
        "m1_checked": m1,
        "F_prefix": f_series[: min(len(f_series), 12)],
        "q0_mismatches": mis_q0,
        "q1_mismatches": mis_q1,
        "a_series_mismatches": mis_a,
    }


def finite_bilateral_jacobi_product(
    p_step: int, s_shift: int, m_trunc: int, deg: int, odd_sign: int = 1
) -> list[int]:
    """Computes prod_{j=1}^M (1 - q^(p*j))(1 + odd_sign*q^(p*j - s))(1 + odd_sign*q^(p*j - (p - s)))."""
    poly = [1] + [0] * deg
    for j in range(1, m_trunc + 1):
        e_step = p_step * j
        if e_step <= deg:
            for d in range(deg, e_step - 1, -1):
                poly[d] -= poly[d - e_step]
        for sh in (p_step * j - s_shift, p_step * j - (p_step - s_shift)):
            if sh == 0:
                for d in range(deg + 1):
                    poly[d] *= 1 + odd_sign
            elif sh <= deg:
                for d in range(deg, sh - 1, -1):
                    poly[d] += odd_sign * poly[d - sh]
    return poly


def check_rothe_theta3_specialization(
    theta3_q: list[int], odd_sign: int = 1
) -> tuple[bool, dict[str, object]]:
    """Verifies z = 1 Rothe stabilization to theta_3(q) and unified (p, s) bilateral Rothe identities."""
    n_max = len(theta3_q) - 1
    m_full = (n_max + 1) // 2
    stabilized = finite_bilateral_jacobi_product(2, 1, m_full, n_max, odd_sign=odd_sign)
    mis_stab = [d for d in range(n_max + 1) if stabilized[d] != theta3_q[d]]

    m_qbin = min(10, max(1, m_full))
    d_qbin = min(n_max, 50)
    rothe_failures: list[str] = []
    for label, p_step, s_shift in (("two_psi", 1, 0), ("theta3", 2, 1), ("A0_pentagonal", 3, 2)):
        qbin_rows = [[0] * (d_qbin + 1) for _ in range(2 * m_qbin + 1)]
        qbin_rows[0][0] = 1
        for m in range(1, 2 * m_qbin + 1):
            nxt_rows = [[0] * (d_qbin + 1) for _ in range(2 * m_qbin + 1)]
            nxt_rows[0][0] = 1
            for j in range(1, m + 1):
                shift = p_step * j
                row = qbin_rows[j - 1][:]
                upper = qbin_rows[j]
                for d in range(shift, d_qbin + 1):
                    row[d] += upper[d - shift]
                nxt_rows[j] = row
            qbin_rows = nxt_rows

        qfact_p = [1] + [0] * d_qbin
        for j in range(1, m_qbin + 1):
            step = p_step * j
            if step <= d_qbin:
                for d in range(d_qbin, step - 1, -1):
                    qfact_p[d] -= qfact_p[d - step]

        rothe_sum = [0] * (d_qbin + 1)
        for k in range(2 * m_qbin + 1):
            m_idx = k - m_qbin
            exp_m = (p_step * m_idx * (m_idx + 1)) // 2 - s_shift * m_idx
            if exp_m > d_qbin:
                continue
            term = series_mul_int(qfact_p, qbin_rows[k], d_qbin - exp_m)
            for d, val in enumerate(term):
                rothe_sum[exp_m + d] += val

        fin_lhs = finite_bilateral_jacobi_product(
            p_step, s_shift, m_qbin, d_qbin, odd_sign=(odd_sign if label == "theta3" else 1)
        )
        if fin_lhs != rothe_sum:
            rothe_failures.append(label)

    mis_sub: list[tuple[int, int]] = []
    for m_sub in range(1, min(8, m_full) + 1):
        poly_sub = finite_bilateral_jacobi_product(
            2, 1, m_sub, min(n_max, 2 * m_sub), odd_sign=odd_sign
        )
        for d, val in enumerate(poly_sub):
            if val != theta3_q[d]:
                mis_sub.append((m_sub, d))

    ok = not (mis_stab or rothe_failures or mis_sub)
    return ok, {
        "n_max": n_max,
        "m_full": m_full,
        "m_qbin_checked": m_qbin,
        "d_qbin_checked": d_qbin,
        "stabilization_mismatches": mis_stab,
        "rothe_qbinom_failures": rothe_failures,
        "intermediate_truncation_mismatches": mis_sub,
    }


def check_parametric_c_characterization(
    n_bound: int,
    extra_case: tuple[list[Fraction], bool] | None = None,
) -> tuple[bool, dict[str, object]]:
    """Checks the P5 theorem characterizing all sequences c(a) for exp(sum A002129(n)*c(v_2(n))*q^n/n)."""
    deg = min(n_bound, 64)
    _, a002129, _ = build_sigma1_and_a002129(deg)
    theta3_q, _ = build_theta3_and_theta2_norm(deg, deg // 4)
    theta3_x, theta2_norm_x = build_theta3_and_theta2_norm(deg // 4, deg // 4)
    c_t3 = series_log_deriv_coeffs_int(theta3_q, deg)

    cases: list[tuple[str, list[Fraction], bool]] = [
        ("hanna_2_pow_a_plus_1", [Fraction(1 << (a + 1)) for a in range(7)], True),
        ("zero_tail_from_a2", [Fraction(2), Fraction(4)] + [Fraction(0)] * 5, True),
        ("integer_congruent_tail", [Fraction(x) for x in [2, 4, -4, 12, -20, 28, -36]], True),
        (
            "non_integer_rational_tail",
            [Fraction(2), Fraction(4), Fraction(3, 5), Fraction(-7, 3), Fraction(1, 2), Fraction(0), Fraction(4)],
            True,
        ),
        ("violate_c0", [Fraction(4), Fraction(4), Fraction(8), Fraction(16), Fraction(32), Fraction(64), Fraction(128)], False),
        ("violate_c1", [Fraction(2), Fraction(6), Fraction(8), Fraction(16), Fraction(32), Fraction(64), Fraction(128)], False),
    ]
    if extra_case is not None:
        cases.append(("extra_control", extra_case[0], extra_case[1]))

    failures: list[str] = []
    integrality_checks = 0
    for label, c_seq, expected_valid in cases:
        log_s = [Fraction(0)] * (deg + 1)
        c_num = [Fraction(0)] * (deg + 1)
        for n in range(1, deg + 1):
            va, _ = v2_and_odd_part(n)
            c_num[n] = Fraction(a002129[n]) * c_seq[va]
            log_s[n] = c_num[n] / n
        a_c = rational_exp_from_log(log_s, deg)

        cancel_non_mult4 = all(
            c_num[n] == Fraction(c_t3[n]) for n in range(1, deg + 1) if (n & 3) != 0
        )
        expected_at_deg = (c_seq[0] == 2) if deg == 1 else expected_valid
        if cancel_non_mult4 != expected_at_deg:
            failures.append(f"{label}:cancel_non_mult4")

        vanish_23 = all(a_c[n] == 0 for n in range(deg + 1) if (n & 3) in (2, 3))
        m1 = (deg - 1) // 4
        q0_c = [a_c[4 * k] for k in range(deg // 4 + 1)]
        q1_c = [a_c[4 * k + 1] for k in range(m1 + 1)]
        ratio_ok = all(
            sum(q1_c[i] * theta3_x[d - i] for i in range(d + 1))
            == sum(q0_c[i] * theta2_norm_x[d - i] for i in range(d + 1))
            for d in range(m1 + 1)
        )
        if (vanish_23 and ratio_ok) != expected_at_deg:
            failures.append(f"{label}:quadrasection_iff")

        if all(v.denominator == 1 for v in c_seq):
            max_a = 0
            while (1 << (max_a + 1)) <= deg:
                max_a += 1
            f_vals = [(3 - (1 << (va + 1))) * int(c_seq[va]) for va in range(max_a + 1)]
            cong_ok = all(
                (f_vals[va] - f_vals[va - 1]) % (1 << va) == 0 for va in range(1, max_a + 1)
            )
            coeff_int_ok = all(val.denominator == 1 for val in a_c)
            integrality_checks += 1
            if coeff_int_ok != cong_ok:
                failures.append(f"{label}:two_adic_integrality_iff")

    return len(failures) == 0, {
        "degree_checked": deg,
        "cases_checked": len(cases),
        "integrality_congruence_cases": integrality_checks,
        "failures": failures,
    }


def check_sister_a161803_quadrasection(
    n_max: int, perturb_r3: int = 0
) -> tuple[bool, dict[str, object]]:
    """Verifies sister 2-adic sequence OEIS A161803: a(4n+2) = 0 and exact quadrasection ratios."""
    s_sq, psi_obl, _ = build_squares_and_triangular(n_max)
    a162552 = series_log_deriv_coeffs_int(s_sq, n_max)
    log_161803 = [Fraction(0)] + [
        Fraction(a162552[n] * 2 * (n & -n), n) for n in range(1, n_max + 1)
    ]
    a_rat = rational_exp_from_log(log_161803, n_max)
    non_int = [n for n, v in enumerate(a_rat) if v.denominator != 1]
    if non_int:
        return False, {"non_integer_indices": non_int}
    a_161803 = [int(v) for v in a_rat]
    if perturb_r3 != 0 and len(a_161803) > 3:
        a_161803[3] += perturb_r3

    n_162552 = min(n_max, len(OEIS_A162552_PREFIX))
    n_161803 = min(n_max + 1, len(OEIS_A161803_PREFIX))
    mis_162552 = [i + 1 for i in range(n_162552) if a162552[i + 1] != OEIS_A162552_PREFIX[i]]
    mis_161803 = [i for i in range(n_161803) if a_161803[i] != OEIS_A161803_PREFIX[i]]
    mis_mod4_2 = [n for n in range(n_max + 1) if (n & 3) == 2 and a_161803[n] != 0]

    # Universal 2-adic dissection check: A_161803(x) * (S_sq(x)^3 * S_sq(-x))^(-1) in Z[[x^4]]
    s_sq_neg = [s_sq[n] * (-1 if (n & 1) else 1) for n in range(n_max + 1)]
    base_4 = series_mul_int(series_pow_int(s_sq, 3, n_max), s_sq_neg, n_max)
    quot_4 = series_mul_int(a_161803, series_inv_unit_int(base_4, n_max), n_max)
    mis_g4_support = [n for n in range(n_max + 1) if (n & 3) != 0 and quot_4[n] != 0]

    mis_r3_r1: list[int] = []
    mis_r1_r0: list[int] = []
    mis_r3_r0: list[int] = []
    m4 = (n_max - 3) // 4 if n_max >= 3 else -1
    if m4 >= 0:
        r0 = [a_161803[4 * k] for k in range(m4 + 1)]
        r1 = [a_161803[4 * k + 1] for k in range(m4 + 1)]
        r3 = [a_161803[4 * k + 3] for k in range(m4 + 1)]
        u0 = s_sq[: m4 + 1]
        u1 = psi_obl[: m4 + 1]
        u0_2 = series_mul_int(u0, u0, m4)
        u1_2 = series_mul_int(u1, u1, m4)
        u0_3 = series_mul_int(u0_2, u0, m4)
        u1_3 = series_mul_int(u1_2, u1, m4)
        u0_4 = series_mul_int(u0_2, u0_2, m4)
        u1_4 = series_mul_int(u1_2, u1_2, m4)
        denom = [u0_4[d] - (u1_4[d - 1] if d >= 1 else 0) for d in range(m4 + 1)]

        lhs_31 = series_mul_int(r3, u0_2, m4)
        rhs_31 = [-v for v in series_mul_int(r1, u1_2, m4)]
        mis_r3_r1 = [d for d in range(m4 + 1) if lhs_31[d] != rhs_31[d]]

        lhs_10 = series_mul_int(r1, denom, m4)
        rhs_10 = [2 * v for v in series_mul_int(series_mul_int(u0_3, u1, m4), r0, m4)]
        mis_r1_r0 = [d for d in range(m4 + 1) if lhs_10[d] != rhs_10[d]]

        lhs_30 = series_mul_int(r3, denom, m4)
        rhs_30 = [-2 * v for v in series_mul_int(series_mul_int(u0, u1_3, m4), r0, m4)]
        mis_r3_r0 = [d for d in range(m4 + 1) if lhs_30[d] != rhs_30[d]]

    ok = not (
        mis_162552
        or mis_161803
        or mis_mod4_2
        or mis_g4_support
        or mis_r3_r1
        or mis_r1_r0
        or mis_r3_r0
    )
    return ok, {
        "n_max": n_max,
        "quadrasection_m4": m4,
        "A162552_terms_checked": n_162552,
        "A161803_terms_checked": n_161803,
        "A161803_prefix_12": a_161803[: min(len(a_161803), 12)],
        "mod4_2_mismatches": mis_mod4_2,
        "g4_support_mismatches": mis_g4_support,
        "ratio_mismatches": {
            "R3_over_R1": mis_r3_r1,
            "R1_over_R0": mis_r1_r0,
            "R3_over_R0": mis_r3_r0,
        },
    }


def check_sister_a161804_trisection(
    n_max: int, perturb_t2: int = 0
) -> tuple[bool, dict[str, object]]:
    """Verifies 3-adic analogue OEIS A161804: psi-tower, Euler factor M(X), and all 3 trisection conjectures."""
    _, a002129, _ = build_sigma1_and_a002129(n_max)
    _, _, psi_q = build_squares_and_triangular(n_max)
    a038500 = [0] + [3 ** vp_and_coprime_part(n, 3)[0] for n in range(1, n_max + 1)]
    log_161804 = [Fraction(0)] + [
        Fraction(a002129[n] * 3 * a038500[n], n) for n in range(1, n_max + 1)
    ]
    a_rat = rational_exp_from_log(log_161804, n_max)
    non_int = [n for n, v in enumerate(a_rat) if v.denominator != 1]
    if non_int:
        return False, {"non_integer_indices": non_int}
    a_161804 = [int(v) for v in a_rat]
    if perturb_t2 != 0 and len(a_161804) > 2:
        a_161804[2] += perturb_t2

    n_38500 = min(n_max, len(OEIS_A038500_PREFIX))
    n_161804 = min(n_max + 1, len(OEIS_A161804_PREFIX))
    mis_38500 = [i + 1 for i in range(n_38500) if a038500[i + 1] != OEIS_A038500_PREFIX[i]]
    mis_161804 = [i for i in range(n_161804) if a_161804[i] != OEIS_A161804_PREFIX[i]]

    # Check A_161804(q) == M(q^3) * psi(q)^3 and psi-tower psi(q)^3 * prod_{j>=1} psi(q^(3^j))^(8*3^(j-1))
    m0_3 = n_max // 3
    m_series = euler_product_series(common_factor_M3_exponent, m0_3)
    m_expand_3 = [0] * (n_max + 1)
    for k in range(m0_3 + 1):
        if 3 * k <= n_max:
            m_expand_3[3 * k] = m_series[k]
    psi_q_3 = series_pow_int(psi_q, 3, n_max)
    pred_from_m = series_mul_int(m_expand_3, psi_q_3, n_max)
    mis_m_factor = [n for n in range(n_max + 1) if pred_from_m[n] != a_161804[n]]

    tower = psi_q_3[:]
    j = 1
    while 3 ** j <= n_max:
        step_3j = 3 ** j
        psi_3j = [0] * (n_max + 1)
        for k in range(n_max // step_3j + 1):
            psi_3j[step_3j * k] = psi_q[k]
        tower = series_mul_int(tower, series_pow_int(psi_3j, 8 * (3 ** (j - 1)), n_max), n_max)
        j += 1
    mis_tower = [n for n in range(n_max + 1) if tower[n] != a_161804[n]]

    mis_c1_132977: list[int] = []
    mis_c2_132978: list[int] = []
    mis_c3_092848: list[int] = []
    mis_oeis_ratios: list[str] = []
    m3 = (n_max - 2) // 3 if n_max >= 2 else -1
    if m3 >= 0:
        t0 = [a_161804[3 * k] for k in range(m3 + 1)]
        t1 = [a_161804[3 * k + 1] for k in range(m3 + 1)]
        t2 = [a_161804[3 * k + 2] for k in range(m3 + 1)]
        t0_neg = [t0[d] * (-1 if (d & 1) else 1) for d in range(m3 + 1)]
        t1_neg = [t1[d] * (-1 if (d & 1) else 1) for d in range(m3 + 1)]
        t2_neg = [t2[d] * (-1 if (d & 1) else 1) for d in range(m3 + 1)]

        g_132977 = eta_quotient_series(
            [(6, 8), (1, -2), (3, -2), (4, -2), (12, -2)], m3
        )
        g_132978 = eta_quotient_series(
            [(2, 2), (6, 2), (3, 1), (12, 1), (1, -3), (4, -3)], m3
        )
        g_092848 = eta_quotient_series([(1, 1), (6, 3), (2, -1), (3, -3)], m3)

        if g_132977[: min(m3 + 1, len(OEIS_A132977_PREFIX))] != OEIS_A132977_PREFIX[: min(m3 + 1, len(OEIS_A132977_PREFIX))]:
            mis_oeis_ratios.append("A132977")
        if g_132978[: min(m3 + 1, len(OEIS_A132978_PREFIX))] != OEIS_A132978_PREFIX[: min(m3 + 1, len(OEIS_A132978_PREFIX))]:
            mis_oeis_ratios.append("A132978")
        if g_092848[: min(m3 + 1, len(OEIS_A092848_PREFIX))] != OEIS_A092848_PREFIX[: min(m3 + 1, len(OEIS_A092848_PREFIX))]:
            mis_oeis_ratios.append("A092848")

        pred_t1_neg = [3 * v for v in series_mul_int(t0_neg, g_132977, m3)]
        pred_t2_neg = [3 * v for v in series_mul_int(t0_neg, g_132978, m3)]
        pred_t2 = series_mul_int(t1, g_092848, m3)
        mis_c1_132977 = [d for d in range(m3 + 1) if t1_neg[d] != pred_t1_neg[d]]
        mis_c2_132978 = [d for d in range(m3 + 1) if t2_neg[d] != pred_t2_neg[d]]
        mis_c3_092848 = [d for d in range(m3 + 1) if t2[d] != pred_t2[d]]

    ok = not (
        mis_38500
        or mis_161804
        or mis_m_factor
        or mis_tower
        or mis_oeis_ratios
        or mis_c1_132977
        or mis_c2_132978
        or mis_c3_092848
    )
    return ok, {
        "n_max": n_max,
        "trisection_m3": m3,
        "A161804_terms_checked": n_161804,
        "A161804_prefix_12": a_161804[: min(len(a_161804), 12)],
        "M3_prefix_10": m_series[: min(len(m_series), 10)],
        "m_factor_mismatches": mis_m_factor,
        "psi_tower_mismatches": mis_tower,
        "oeis_ratio_prefix_mismatches": mis_oeis_ratios,
        "trisection_conjecture_mismatches": {
            "T1_neg_over_T0_neg_A132977": mis_c1_132977,
            "T2_neg_over_T0_neg_A132978": mis_c2_132978,
            "T2_over_T1_A092848": mis_c3_092848,
        },
    }


def check_universal_p_adic_dissection_and_integrality(
    n_bound: int, perturb_prime_formula: bool = False
) -> tuple[bool, dict[str, object]]:
    """Verifies universal p-adic integrality, Euler-exponent transform, and mod-p dissection."""
    deg = min(n_bound, 48)
    s_sq, _, psi = build_squares_and_triangular(deg)
    arb = [1] + [(((-1) ** k) * (k * k + 1)) for k in range(1, deg + 1)]

    failures: list[str] = []
    for p in (2, 3, 5):
        for label, f_ser in (("psi", psi), ("squares", s_sq), ("arbitrary_unit", arb)):
            c_f = series_log_deriv_coeffs_int(f_ser, deg)
            log_hp = [Fraction(0)] + [
                Fraction(c_f[n] * (p ** (vp_and_coprime_part(n, p)[0] + 1)), n)
                for n in range(1, deg + 1)
            ]
            hp_rat = rational_exp_from_log(log_hp, deg)
            if any(v.denominator != 1 for v in hp_rat):
                failures.append(f"p={p}:{label}:non_int")
                continue
            hp_int = [int(v) for v in hp_rat]

            # Check Euler-exponent transform E_p(b, p^a v) = p^(a+1)*b(p^a v) + (p-1)*sum_{j<a} p^j*b(p^j v)
            b_exps = extract_euler_exponents_from_unit_series(f_ser, deg)

            def ep_fn(k: int, p_val: int = p, b_arr: list[int] = b_exps) -> int:
                a, v = vp_and_coprime_part(k, p_val)
                main_term = (p_val ** (a + 1)) * b_arr[k]
                tail = (p_val - 1) * sum((p_val ** j) * b_arr[(p_val ** j) * v] for j in range(a))
                return main_term + tail + (1 if (perturb_prime_formula and k == 1) else 0)

            hp_euler = euler_product_series(ep_fn, deg)
            if hp_euler != hp_int:
                failures.append(f"p={p}:{label}:euler_transform")

            # Check H_p[f](q) * f(q)^(-p) lies in Z[[q^p]]
            f_pow_p = series_pow_int(f_ser, p, deg)
            quot = series_mul_int(hp_int, series_inv_unit_int(f_pow_p, deg), deg)
            if any(quot[n] != 0 for n in range(1, deg + 1) if n % p != 0):
                failures.append(f"p={p}:{label}:mod_p_support")

    return len(failures) == 0, {
        "degree_checked": deg,
        "primes_checked": [2, 3, 5],
        "series_families_checked": 3,
        "failures": failures,
    }


def verify_all(n_max: int, taylor_max: int = 80) -> dict[str, object]:
    if n_max < 1:
        raise ValueError("--n-max must be at least 1")
    sigma1, a002129, a006519 = build_sigma1_and_a002129(n_max)
    c_a = [0] + [a002129[n] * 2 * a006519[n] for n in range(1, n_max + 1)]
    log_series = [Fraction(0)] + [Fraction(c_a[n], n) for n in range(1, n_max + 1)]

    a_rat = rational_exp_from_log(log_series, n_max)
    k_taylor = min(n_max, max(1, taylor_max))
    a_taylor = literal_taylor_exp_from_log(log_series, k_taylor)

    ok_exp, info_exp = check_rational_exponential_consistency(a_rat, a_taylor)
    ok_int, info_int = check_integrality(a_rat)
    a_int = [int(val.numerator // val.denominator) for val in a_rat]

    m0 = n_max // 4
    m1 = (n_max - 1) // 4
    q0 = [a_int[4 * k] for k in range(m0 + 1)]
    q1 = [a_int[4 * k + 1] for k in range(m1 + 1)]

    theta3_q, _ = build_theta3_and_theta2_norm(n_max, max(1, m0))
    theta3_x, theta2_norm_x = build_theta3_and_theta2_norm(m0, m0)

    inv_q0 = series_inv_unit_int(q0, m1) if q0[0] in (1, -1) else [0] * (m1 + 1)
    ratio_q1_q0 = series_mul_int(q1, inv_q0, m1)

    ok_oeis, info_oeis = check_oeis_prefixes(a_int, q0, q1, a002129, a006519, ratio_q1_q0)
    ok_2adic, info_2adic = check_two_adic_divisor_formula(sigma1, a002129, c_a)
    ok_euler_a, info_euler_a = check_euler_product_A(a_int, c_a, hanna_euler_exponent)
    ok_cancel, info_cancel = check_theta3_log_deriv_cancellation(c_a, sigma1, theta3_q)
    ok_mod4, info_mod4 = check_mod4_vanishing(a_int)
    ok_cross, info_cross = check_quadrasection_cross_product(q0, q1, theta3_x, theta2_norm_x)
    ok_quot, info_quot = check_quadrasection_unit_quotient(q0, q1, theta3_x, theta2_norm_x)
    ok_f, info_f = check_common_factor_F_euler_product(
        a_int, q0, q1, theta3_q, theta3_x, theta2_norm_x, common_factor_F_exponent
    )
    ok_rothe, info_rothe = check_rothe_theta3_specialization(theta3_q)
    ok_param, info_param = check_parametric_c_characterization(n_max)
    ok_161803, info_161803 = check_sister_a161803_quadrasection(n_max)
    ok_161804, info_161804 = check_sister_a161804_trisection(n_max)
    ok_univ, info_univ = check_universal_p_adic_dissection_and_integrality(n_max)

    checks = {
        "rational_exponential_consistency": {"pass": ok_exp, **info_exp},
        "integrality": {"pass": ok_int, **info_int},
        "oeis_prefixes": {"pass": ok_oeis, **info_oeis},
        "two_adic_divisor_formula": {"pass": ok_2adic, **info_2adic},
        "euler_product_A": {"pass": ok_euler_a, **info_euler_a},
        "theta3_log_deriv_cancellation": {"pass": ok_cancel, **info_cancel},
        "mod4_vanishing": {"pass": ok_mod4, **info_mod4},
        "quadrasection_cross_product": {"pass": ok_cross, **info_cross},
        "quadrasection_unit_quotient": {"pass": ok_quot, **info_quot},
        "common_factor_F_euler_product": {"pass": ok_f, **info_f},
        "rothe_theta3_specialization": {"pass": ok_rothe, **info_rothe},
        "parametric_c_characterization": {"pass": ok_param, **info_param},
        "sister_a161803_quadrasection": {"pass": ok_161803, **info_161803},
        "sister_a161804_trisection": {"pass": ok_161804, **info_161804},
        "universal_p_adic_dissection_and_integrality": {"pass": ok_univ, **info_univ},
    }
    all_pass = all(bool(entry["pass"]) for entry in checks.values())
    return {
        "problem": "oeis:a161800",
        "cluster": ["A161800", "A161801", "A161802", "A161803", "A161804"],
        "author": "Paul D. Hanna (Jul 19-20, 2009)",
        "n_max": n_max,
        "quadrasection_m0": m0,
        "quadrasection_m1": m1,
        "all_pass": all_pass,
        "A161800_prefix_16": a_int[: min(len(a_int), 16)],
        "Q0_A161801_prefix_10": q0[: min(len(q0), 10)],
        "Q1_A161802_prefix_10": q1[: min(len(q1), 10)],
        "A127392_ratio_prefix_10": ratio_q1_q0[: min(len(ratio_q1_q0), 10)],
        "checks": checks,
    }


def run_selftest() -> dict[str, object]:
    """Runs 15 deliberate perturbation failing controls and reduced --n-max smoke tests.

    Every control computes its rejection flag strictly from its own check function.
    """
    n_ctrl = 16
    sigma1, a002129, a006519 = build_sigma1_and_a002129(n_ctrl)
    c_a = [0] + [a002129[n] * 2 * a006519[n] for n in range(1, n_ctrl + 1)]
    log_s = [Fraction(0)] + [Fraction(c_a[n], n) for n in range(1, n_ctrl + 1)]
    a_rat = rational_exp_from_log(log_s, n_ctrl)
    a_taylor = literal_taylor_exp_from_log(log_s, n_ctrl)
    a_int = [int(v) for v in a_rat]
    m0 = n_ctrl // 4
    m1 = (n_ctrl - 1) // 4
    q0 = [a_int[4 * k] for k in range(m0 + 1)]
    q1 = [a_int[4 * k + 1] for k in range(m1 + 1)]
    theta3_q, _ = build_theta3_and_theta2_norm(n_ctrl, m0)
    theta3_x, theta2_norm_x = build_theta3_and_theta2_norm(m0, m0)
    ratio_q1_q0 = series_mul_int(q1, series_inv_unit_int(q0, m1), m1)

    controls: dict[str, bool] = {}

    bad_taylor = a_taylor[:]
    bad_taylor[1] += Fraction(1, 2)
    ok_1, _ = check_rational_exponential_consistency(a_rat, bad_taylor)
    controls["reject_taylor_mismatch"] = not ok_1

    bad_rat = a_rat[:]
    bad_rat[4] += Fraction(1, 3)
    ok_2, _ = check_integrality(bad_rat)
    controls["reject_non_integer_coeff"] = not ok_2

    bad_a_oeis = a_int[:]
    bad_a_oeis[4] += 1
    ok_3, _ = check_oeis_prefixes(bad_a_oeis, q0, q1, a002129, a006519, ratio_q1_q0)
    controls["reject_oeis_prefix_mismatch"] = not ok_3

    bad_ca_div = c_a[:]
    bad_ca_div[6] += 2
    ok_4, _ = check_two_adic_divisor_formula(sigma1, a002129, bad_ca_div)
    controls["reject_two_adic_divisor_perturbation"] = not ok_4

    ok_5, _ = check_euler_product_A(
        a_int, c_a, lambda k: -5 if k == 4 else hanna_euler_exponent(k)
    )
    controls["reject_euler_exponent_A_perturbation"] = not ok_5

    bad_ca_cancel = c_a[:]
    bad_ca_cancel[2] += 4
    ok_6, _ = check_theta3_log_deriv_cancellation(bad_ca_cancel, sigma1, theta3_q)
    controls["reject_non_mult4_cancellation_perturbation"] = not ok_6

    bad_a_mod4 = a_int[:]
    bad_a_mod4[2] = 1
    ok_7, _ = check_mod4_vanishing(bad_a_mod4)
    controls["reject_mod4_vanishing_perturbation"] = not ok_7

    bad_q1 = q1[:]
    bad_q1[1] += 1
    ok_8, _ = check_quadrasection_cross_product(q0, bad_q1, theta3_x, theta2_norm_x)
    controls["reject_quadrasection_cross_product_perturbation"] = not ok_8

    ok_9, _ = check_quadrasection_unit_quotient(q0, bad_q1, theta3_x, theta2_norm_x)
    controls["reject_quadrasection_unit_quotient_perturbation"] = not ok_9

    ok_10, _ = check_common_factor_F_euler_product(
        a_int,
        q0,
        q1,
        theta3_q,
        theta3_x,
        theta2_norm_x,
        lambda k: -6 if k == 1 else common_factor_F_exponent(k),
    )
    controls["reject_common_factor_F_perturbation"] = not ok_10

    ok_11, _ = check_rothe_theta3_specialization(theta3_q, odd_sign=-1)
    controls["reject_rothe_z1_sign_perturbation"] = not ok_11

    ok_12, _ = check_parametric_c_characterization(
        16,
        extra_case=(
            [Fraction(2), Fraction(6), Fraction(8), Fraction(16), Fraction(32), Fraction(64), Fraction(128)],
            True,
        ),
    )
    controls["reject_false_parametric_claim"] = not ok_12

    ok_13, _ = check_sister_a161803_quadrasection(16, perturb_r3=1)
    controls["reject_sister_a161803_perturbation"] = not ok_13

    ok_14, _ = check_sister_a161804_trisection(16, perturb_t2=1)
    controls["reject_sister_a161804_perturbation"] = not ok_14

    ok_15, _ = check_universal_p_adic_dissection_and_integrality(16, perturb_prime_formula=True)
    controls["reject_universal_p_adic_euler_perturbation"] = not ok_15

    small_bounds: dict[str, bool] = {}
    for b in (1, 4, 8):
        res_b = verify_all(b, taylor_max=b)
        small_bounds[f"n_max_{b}"] = bool(res_b["all_pass"])

    all_controls_rejected = all(controls.values())
    all_small_bounds_pass = all(small_bounds.values())
    return {
        "selftest_pass": all_controls_rejected and all_small_bounds_pass,
        "controls_count": len(controls),
        "controls_rejected": sum(1 for v in controls.values() if v),
        "controls": controls,
        "small_n_max_runs": small_bounds,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Standalone exact verifier for Paul D. Hanna's OEIS A161800-A161804 cluster."
    )
    parser.add_argument(
        "--n-max",
        type=int,
        default=400,
        help="Upper power-series degree N >= 1 to verify (default: 400).",
    )
    parser.add_argument(
        "--taylor-max",
        type=int,
        default=80,
        help="Degree bound K >= 1 for direct sum_{m=0}^K L(q)^m / m! cross-check (default: 80).",
    )
    parser.add_argument(
        "--selftest",
        action="store_true",
        help="Run 15 deliberate perturbation failing controls and small --n-max (1, 4, 8) checks.",
    )
    parser.add_argument(
        "--json-out",
        type=str,
        default="",
        help="Optional output path for structured JSON verification report.",
    )
    args = parser.parse_args(argv)

    if args.n_max < 1:
        print("ERROR: --n-max must be >= 1", file=sys.stderr)
        return 2

    report = verify_all(args.n_max, taylor_max=args.taylor_max)
    overall_ok = bool(report["all_pass"])
    if args.selftest:
        st = run_selftest()
        report["selftest"] = st
        overall_ok = overall_ok and bool(st["selftest_pass"])
        report["all_pass"] = overall_ok

    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(report, fh, indent=2)
            fh.write("\n")

    print(
        f"OEIS A161800-A161804 verifier: n_max={args.n_max}, "
        f"Q0_deg={report['quadrasection_m0']}, Q1_deg={report['quadrasection_m1']}, "
        f"checks_passed={sum(1 for c in report['checks'].values() if c['pass'])}/{len(report['checks'])}"
    )
    if args.selftest:
        st_info = report["selftest"]
        print(
            f"Selftest controls rejected: "
            f"{st_info['controls_rejected']}/{st_info['controls_count']}, "
            f"small_n_max={st_info['small_n_max_runs']}"
        )
    print("PASS" if overall_ok else "FAIL")
    return 0 if overall_ok else 1


if __name__ == "__main__":
    sys.exit(main())
