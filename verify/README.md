# Standalone Exact Verification Suite for OEIS A161800-A161804

This folder contains an independent, zero-dependency Python verification script (`check_a161800.py`) and its recorded output (`verification-results.json`) for Paul D. Hanna's 2009 divisor-valuation exponential series cluster (`OEIS A161800`, `A161801`, `A161802`, `A161803`, and `A161804`).

Every computation uses Python's built-in `int` and `fractions.Fraction` types only, with zero floating-point operations and zero third-party packages.

---

## What `check_a161800.py` Verifies

At default degree bound `N = 400` (`--n-max 400` and `--taylor-max 80`, supporting any integer bound `N >= 1`), the script executes 15 exact checks:

1. **Rational Exponential Consistency (`rational_exponential_consistency`):** Computes `L(q) = sum_{n >= 1} A002129(n) * 2 * A006519(n) * q^n / n` over `Q` (`fractions.Fraction`), evaluates `A(q) = exp(L(q))` via the differential-equation recurrence `q * A'(q) = (q * L'(q)) * A(q)` with `A(0) = 1` through degree `N` (`400` at default), and cross-checks `A(q)` against the direct truncated Taylor sum `sum_{m = 0}^K (1 / m!) * L(q)^m` through degree `K = min(N, 80)` (`80` at default `N = 400`).
2. **Coefficient Integrality (`integrality`):** Confirms every rational coefficient `[q^n] A(q)` (`0 <= n <= N`) has denominator `1`.
3. **Published OEIS Prefixes (`oeis_prefixes`):** Matches computed coefficients against the archived OEIS integer prefixes (`oeis/oeisdata@a127d46de33c653c365bc87c6eea87620fd4dba7`) for `A161800` (`56` terms), `A161801` (`29` terms of `Q_0`), `A161802` (`28` terms of `Q_1`), `A002129` (`64` terms), `A006519` (`64` terms), and `A127392` (`39` terms).
4. **2-Adic Divisor Formula (`two_adic_divisor_formula`):** Confirms `A002129(2^a * m) = (3 - 2^(a + 1)) * sigma_1(m)` and `c_A(2^a * m) = 2^(a + 1) * (3 - 2^(a + 1)) * sigma_1(m)` for every `1 <= n <= N` with `n = 2^a * m` and `m` odd.
5. **Infinite Euler Product for `A(q)` (`euler_product_A`):** Confirms `A(q) = prod_{k >= 1} (1 - q^k)^(-e_k)` through `q^N`, where `e_k = 2` when `k` is odd and `e_k = 3 * (1 - 2^(v_2(k)))` when `k` is even, together with `sum_{d | n} d * e_d = c_A(n)`.
6. **Jacobi `theta_3` Logarithmic-Derivative Cancellation (`theta3_log_deriv_cancellation`):** Computes `theta_3(q) = sum_{m in Z} q^(m^2)` and its formal logarithmic derivative `C_{theta_3}(q) = (q * theta_3'(q)) * theta_3(q)^(-1)`, confirming `c_{theta_3}(n) = 2 * sigma_1(n) - 10 * sigma_1(n / 2) * [2 | n] + 8 * sigma_1(n / 4) * [4 | n]`, `c_A(n) - c_{theta_3}(n) = 0` whenever `4` does not divide `n`, and `c_A(4k) - c_{theta_3}(4k) = -32 * 2^b * (2^(b + 1) - 1) * sigma_1(m)` for `k = 2^b * m` (`m` odd) across `1 <= n <= N`.
7. **Modulo-4 Residue Vanishing (`mod4_vanishing`):** Inspects original coefficient indices `0 <= d <= N` with `d mod 4 in {2, 3}` (`200` original indices `2, 3, 6, 7, ..., 398, 399` at `N = 400`, i.e., `4k + 2 <= N` and `4k + 3 <= N`), confirming `a(d) = 0`.
8. **Quadrasection Cross-Product (`quadrasection_cross_product`):** Confirms `Q_1(X) * theta_3(X) = Q_0(X) * Theta_2(X)` through degree `m_1 = (N - 1) // 4` (`99` at `N = 400`), where `Theta_2(X) = X^(-1/4) * theta_2(X) = sum_{m in Z} X^(m * (m + 1))` in conventional nome `X` (related to `A(q) = Q_0(q^4) + q * Q_1(q^4)` by the quadrasection substitution `X = q^4`).
9. **Quadrasection Unit Quotient (`quadrasection_unit_quotient`):** Confirms `Q_0(0) = 1`, `theta_3(0) = 1`, and `Q_1(X) * Q_0(X)^(-1) = Theta_2(X) * theta_3(X)^(-1)` (`OEIS A127392`) in `Z[[X]]` through degree `m_1 = (N - 1) // 4` (`99` at `N = 400`).
10. **Common Factor `F(X)` Euler Product (`common_factor_F_euler_product`):** Confirms `F(X) = prod_{k >= 1} (1 - X^k)^(4 * (3 * 2^(v_2(k)) - 1))` satisfies `Q_0(X) = F(X) * theta_3(X)` (`OEIS A161801`) through degree `m_0 = N // 4` (`100`), `Q_1(X) = F(X) * Theta_2(X)` (`OEIS A161802`) through degree `m_1 = (N - 1) // 4` (`99`), and `A(q) = F(q^4) * theta_3(q)` through degree `N` (`400`).
11. **Bilateral Rothe `q`-Binomial Specialization (`rothe_theta3_specialization`):** Confirms `prod_{j = 1}^M (1 - q^(2j)) * (1 + q^(2j - 1))^2` stabilizes coefficientwise to `theta_3(q)` at `M = (N + 1) // 2` (`200`) for `0 <= d <= N` (and sub-truncations `1 <= M <= min(8, (N + 1) // 2)`), alongside the general `(p, s)` bilateral Rothe `q`-binomial identities at `M = min(10, max(1, (N + 1) // 2))` across `0 <= d <= min(N, 50)` for `(1, 0)` (`2 * psi`), `(2, 1)` (`theta_3`), and `(3, 2)` (`A_0`).
12. **Parametric `c(v_2(n))` Equivalence and 2-Adic Integrality (`parametric_c_characterization`):** Confirms across `6` rational and integer test sequences `c(a)` (including `5` integer congruence cases) over `0 <= d <= min(N, 64)` (`64` at `N = 400`) that `exp(sum_{n >= 1} A002129(n) * c(v_2(n)) * q^n / n)` satisfies modulo-4 vanishing and the `Theta_2 / theta_3` quadrasection ratio if and only if `c(0) = 2` and `c(1) = 4` (with arbitrary `c(a)` for `a >= 2`) for `N >= 2` (at degree `N = 1`, only coefficient index `1` with `v_2(1) = 0` is visible, so the truncated test can distinguish `c(0) = 2` only, as `check_a161800.py` explicitly accounts for), and belongs to `Z[[q]]` for integer `c(a)` if and only if `(3 - 2^(a + 1)) * c(a) === (3 - 2^a) * c(a - 1) (mod 2^a)` for every `a >= 1` tested up to `2^(a + 1) <= min(N, 64)`.
13. **Sister 2-Adic Sequence `OEIS A161803` (`sister_a161803_quadrasection`):** Confirms integrality (`0 <= n <= N`), `OEIS A162552` (`47` terms, where `A162552(n) = [x^n](x * S_sq'(x) / S_sq(x))`) and `A161803` (`49` terms) prefixes, `A_{161803}(x) = G_{S_sq}(x^4) * S_sq(x)^3 * S_sq(-x)` (`0 <= n <= N`), `a_{161803}(d) = 0` across original indices `0 <= d <= N` with `d mod 4 == 2` (`100` indices at `N = 400`), and across `0 <= d <= m_4 = (N - 3) // 4` (`99` at `N = 400`; skipped when `N < 3`) the quadrasection identities `R_3 * S_sq^2 = -R_1 * psi_obl^2`, `R_1 * (S_sq^4 - X * psi_obl^4) = 2 * R_0 * S_sq^3 * psi_obl`, and `R_3 * (S_sq^4 - X * psi_obl^4) = -2 * R_0 * S_sq * psi_obl^3`.
14. **3-Adic Analogue `OEIS A161804` (`sister_a161804_trisection`):** Confirms integrality (`0 <= n <= N`), `OEIS A038500` (`36` terms) and `A161804` (`38` terms) prefixes, both the formalized `M_3(q^3) * psi(q)^3` factorization (`M_3` degree `N // 3 = 133`) and the informal companion iterated `psi`-tower identity `A_{161804}(q) = psi(q)^3 * prod_{j >= 1} psi(q^(3^j))^(8 * 3^(j - 1))` across `0 <= n <= N` (`400`), `24` prefix terms each of `A132977`, `A132978`, and `A092848`, and across `0 <= d <= m_3 = (N - 2) // 3` (`132` at `N = 400`; skipped when `N < 2`) all three trisection eta-quotient conjectures recorded by Hanna (`T_1(-q) / T_0(-q) = 3 * A132977(q)`, `T_2(-q) / T_0(-q) = 3 * A132978(q)`, and `T_2(q) / T_1(q) = A092848(q)`).
15. **Universal `p`-Adic Transform (`universal_p_adic_dissection_and_integrality`):** Confirms across `p in {2, 3, 5}` and `3` unit series families `f(q) in 1 + q * Z[[q]]` over `0 <= d <= min(N, 48)` that `exp(sum_{n >= 1} c_f(n) * p^(v_p(n) + 1) * q^n / n)` has integer coefficients matching `E_p(b, p^a * v) = p^(a + 1) * b(p^a * v) + (p - 1) * sum_{j = 0}^{a - 1} p^j * b(p^j * v)` and factors as `M_{p, f}(q^p) * f(q)^p`.

---

## OEIS Fixture Source and License Attribution

The `13` short numerical integer-prefix arrays (`OEIS_A161800_PREFIX` through `OEIS_A092848_PREFIX`) in `check_a161800.py` are transcribed from [The On-Line Encyclopedia of Integer Sequences](https://oeis.org) (copyright The OEIS Foundation Inc., licensed under [The OEIS End-User License Agreement](https://oeis.org/wiki/The_OEIS_End-User_License_Agreement), CC BY-SA 4.0) at pinned snapshot [`oeis/oeisdata@a127d46de33c653c365bc87c6eea87620fd4dba7`](https://github.com/oeis/oeisdata/tree/a127d46de33c653c365bc87c6eea87620fd4dba7) (`A161800`--`A161804` and `A162552` by Paul D. Hanna; `A002129`, `A038500`, and `A127392` by N. J. A. Sloane; `A006519` by N. J. A. Sloane and Simon Plouffe; `A132977`, `A132978`, and `A092848` by Michael Somos). Only short integer prefixes are included for convention verification; no OEIS prose is redistributed.

---

## Reproducing the Verification

Run the default `N = 400` verification (`K = 80` direct Taylor cross-check) and all 15 deliberate perturbation failing controls (evaluated at control bound `N_ctrl = 16`, alongside reduced smoke runs at `N in {1, 4, 8}`):

```sh
python verify/check_a161800.py --n-max 400 --selftest --json-out verify/verification-results.json
```

Run reduced bounds (`N = 1`, `N = 4`, `N = 8`):

```sh
python verify/check_a161800.py --n-max 1
python verify/check_a161800.py --n-max 4
python verify/check_a161800.py --n-max 8
```
