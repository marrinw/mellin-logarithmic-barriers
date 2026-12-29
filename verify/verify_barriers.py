"""Independent exact-arithmetic sanity checks for Mellin logarithmic barriers.

Verifies using Python's standard library (fractions/math):
1. Partial fractions, sum(e_i) = 0, sum(i*e_i) = Q, and Laurent coefficients.
2. Integrality of lcm(1..k) * lambda(C(X, k)) and minimal-order identity.
3. Corner-zero divisibility Q - p*B_p in p^(floor(a/p)+floor(b/p)) Z_(p)
   and symmetric Sondow family Q = sum d_n * C(2n, n).
4. Total-order divisibility Q - p*B_p in p^max(0, floor(nu/p)-1) Z_(p).
5. Fractional-grid identity Q - h*p*B_p = sum e_i * f(i) under E_h = 0,
   E_a = E_{h-a}, plus forward-difference and derivative p-adic valuations
   including nontrivial cases with m = floor(k/p) >= 2.
6. Shifted Legendre polynomial identities, orthogonality, ODE, and
   coefficient bound.
"""

from fractions import Fraction
import math
import random


def lcm_upto(n: int) -> int:
    res = 1
    for i in range(1, n + 1):
        res = math.lcm(res, i)
    return res


def vp_int(n: int, p: int) -> int:
    if n == 0:
        return 10**9
    n = abs(n)
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def vp_frac(q: Fraction, p: int) -> int:
    if q == 0:
        return 10**9
    return vp_int(q.numerator, p) - vp_int(q.denominator, p)


def primes_in(lo: int, hi: int) -> list[int]:
    out = []
    for n in range(max(2, lo), hi + 1):
        if all(n % d != 0 for d in range(2, math.isqrt(n) + 1)):
            out.append(n)
    return out


def partial_fractions(c: list[list[int]]) -> tuple[list[int], list[Fraction], int]:
    """1-indexed view: c[i-1][j-1] is c_{i,j} for 1 <= i,j <= N."""
    N = len(c)
    d = [c[i][i] for i in range(N)]
    e = []
    for i in range(N):
        s = Fraction(0)
        for j in range(N):
            if j != i:
                s += Fraction(c[i][j] + c[j][i], j - i)
        e.append(s)
    return d, e, sum(d)


def lam_monomial(d: list[int], e: list[Fraction], r: int) -> Fraction:
    N = len(d)
    s = Fraction(0)
    for idx in range(N):
        i = idx + 1
        s += e[idx] * (i ** r)
        if r >= 1:
            s -= d[idx] * r * (i ** (r - 1))
    return s


def poly_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def poly_eval(a: list[Fraction], x: Fraction) -> Fraction:
    s = Fraction(0)
    for coef in reversed(a):
        s = s * x + coef
    return s


def poly_deriv(a: list[Fraction]) -> list[Fraction]:
    return [a[i] * i for i in range(1, len(a))]


def binom_poly(k: int) -> list[Fraction]:
    """C(X, k) as a polynomial over Q."""
    p = [Fraction(1)]
    for t in range(k):
        p = poly_mul(p, [Fraction(-t), Fraction(1)])
    fk = Fraction(math.factorial(k))
    return [c / fk for c in p]


def lam_poly(d: list[int], e: list[Fraction], poly: list[Fraction]) -> Fraction:
    dp = poly_deriv(poly)
    s = Fraction(0)
    for idx in range(len(d)):
        i = Fraction(idx + 1)
        s += e[idx] * poly_eval(poly, i) - d[idx] * poly_eval(dp, i)
    return s


def bp_coeff(e: list[Fraction], h: int, p: int) -> Fraction:
    N = len(e)
    s = Fraction(0)
    for idx in range(N):
        i = idx + 1
        cnt = 0
        for t in range(1, i):
            if t % h == i % h:
                cnt += vp_int(t, p)
        s += e[idx] * cnt
    return s


def rho_h(x: int, h: int) -> int:
    r = x % h
    return h if r == 0 else r


def bp_zero_offset(c: list[list[int]], p: int) -> Fraction:
    """Direct formula for 0-indexed polynomial P(x,y) = sum c[r][s] x^r y^s."""
    N = len(c)
    s = Fraction(0)
    for r in range(N):
        for t in range(N):
            if r != t:
                s -= Fraction(c[r][t] * (r // p - t // p), r - t)
    return s


def poly2_mul(p: dict[tuple[int, int], int], q: dict[tuple[int, int], int]) -> dict[tuple[int, int], int]:
    out: dict[tuple[int, int], int] = {}
    for (a1, b1), v1 in p.items():
        for (a2, b2), v2 in q.items():
            key = (a1 + a2, b1 + b2)
            out[key] = out.get(key, 0) + v1 * v2
    return {k: v for k, v in out.items() if v != 0}


def poly2_to_mat(p: dict[tuple[int, int], int], N: int) -> list[list[int]]:
    mat = [[0] * N for _ in range(N)]
    for (r, s), v in p.items():
        assert 0 <= r < N and 0 <= s < N
        mat[r][s] = v
    return mat


def poly2_pow(p: dict[tuple[int, int], int], e: int) -> dict[tuple[int, int], int]:
    res = {(0, 0): 1}
    for _ in range(e):
        res = poly2_mul(res, p)
    return res


def test_partial_fractions_and_laurent() -> None:
    rng = random.Random(20261229)
    for N in [2, 3, 5, 8, 12]:
        for _ in range(10):
            c = [[rng.randint(-5, 5) for _ in range(N)] for _ in range(N)]
            c[0][0] -= sum(sum(row) for row in c)
            d, e, Q = partial_fractions(c)
            assert sum(e) == 0
            assert sum(e[i] * (i + 1) for i in range(N)) == Q
            assert lam_monomial(d, e, 0) == 0
            assert lam_monomial(d, e, 1) == 0
            # Check R(x) at x = 7/3 directly
            x = Fraction(7, 3)
            lhs = sum(Fraction(c[i][j]) / ((x + i + 1) * (x + j + 1)) for i in range(N) for j in range(N))
            rhs = sum(e[i] / (x + i + 1) + d[i] / ((x + i + 1) ** 2) for i in range(N))
            assert lhs == rhs
            if Q != 0:
                k = 2
                while lam_monomial(d, e, k) == 0:
                    k += 1
                    assert k <= 2 * N - 1
                lk = lcm_upto(k)
                lb = lam_poly(d, e, binom_poly(k))
                assert (lk * lb).denominator == 1
                assert lb == lam_monomial(d, e, k) / math.factorial(k)
                assert abs(lam_monomial(d, e, k)) >= Fraction(math.factorial(k), lk)


def test_corner_zeros_and_sondow() -> None:
    rng = random.Random(42)
    one_minus_x = {(0, 0): 1, (1, 0): -1}
    one_minus_y = {(0, 0): 1, (0, 1): -1}
    cases = 0
    for a in [1, 2, 3, 4, 5, 6]:
        for b in [0, 1, 2, 3, 4, 5]:
            degR = 2
            R = {(r, s): rng.randint(-4, 4) for r in range(degR + 1) for s in range(degR + 1)}
            P = poly2_mul(poly2_mul(poly2_pow(one_minus_x, a), poly2_pow(one_minus_y, b)), R)
            if not P:
                continue
            D = max(max(r, s) for (r, s) in P)
            mat = poly2_to_mat(P, D + 1)
            assert sum(sum(row) for row in mat) == 0
            d, e, Q = partial_fractions(mat)
            for p in primes_in(2, D + 2):
                if p * p > D:
                    Bp = bp_coeff(e, 1, p)
                    assert Bp == bp_zero_offset(mat, p)
                    want = a // p + b // p
                    assert vp_frac(Q - p * Bp, p) >= want
                    cases += 1

    # Symmetric Sondow family P = sum d_n [x(1-x)y(1-y)]^n
    base = poly2_mul({(1, 0): 1, (2, 0): -1}, {(0, 1): 1, (0, 2): -1})
    sondow_cases = 0
    for M in [3, 4, 5, 6]:
        U = M + 2
        ds = [rng.randint(-3, 3) for _ in range(U - M + 1)]
        P: dict[tuple[int, int], int] = {}
        for idx, dn in enumerate(ds):
            term = poly2_pow(base, M + idx)
            for k_xy, v in term.items():
                P[k_xy] = P.get(k_xy, 0) + dn * v
        P = {k_xy: v for k_xy, v in P.items() if v != 0}
        mat = poly2_to_mat(P, 2 * U + 1)
        d, e, Q = partial_fractions(mat)
        assert Q == sum(ds[idx] * math.comb(2 * (M + idx), M + idx) for idx in range(len(ds)))
        for p in primes_in(math.isqrt(2 * U) + 1, M):
            Bp = bp_coeff(e, 1, p)
            assert vp_frac(Q - p * Bp, p) >= 2 * (M // p)
            sondow_cases += 1

    # Total order nu at (1,1)
    total_cases = 0
    for nu in [3, 5, 6, 7]:
        P = {}
        for a in range(nu + 1):
            b = nu - a
            coef = rng.randint(-3, 3)
            if coef:
                term = poly2_mul(poly2_pow(one_minus_x, a), poly2_pow(one_minus_y, b))
                for k_xy, v in term.items():
                    P[k_xy] = P.get(k_xy, 0) + coef * v
        P = {k_xy: v for k_xy, v in P.items() if v != 0}
        D = max(max(r, s) for (r, s) in P)
        mat = poly2_to_mat(P, D + 1)
        d, e, Q = partial_fractions(mat)
        for p in primes_in(2, D + 2):
            if p * p > D:
                Bp = bp_coeff(e, 1, p)
                assert vp_frac(Q - p * Bp, p) >= max(0, nu // p - 1)
                total_cases += 1

    print(f"Corner-zero checks: {cases} passed; Sondow family: {sondow_cases}; total-order: {total_cases}")


def make_complementary_matrix(N: int, h: int, rng: random.Random) -> tuple[list[list[int]], list[int], list[Fraction], int]:
    """Construct integer c_{ij} with sum c_{ij} = 0, E_h = 0, E_a = E_{h-a}."""
    # Start with random matrix; cancel E_c by adjusting pairs (i, j) within residue classes
    # Easiest exact way: choose e_i in Z with sum(e_i)=0, E_h=0, E_a=E_{h-a},
    # then realize them with integer c_{ij} via c_{ij} = (j-i) * ...? Even simpler:
    # For any pair i < j with j-i = 1, putting c_{i,i+1} = t gives e_i += t, e_{i+1} -= t.
    # So choosing arbitrary integer differences on consecutive indices realizes ANY integer e with sum(e)=0!
    assert N >= h + 1
    e_int = [0] * N
    # Group indices 1..N by rho_h
    classes: dict[int, list[int]] = {a: [] for a in range(1, h + 1)}
    for i in range(1, N + 1):
        classes[rho_h(i, h)].append(i - 1)
    # Force E_h = 0
    if len(classes[h]) >= 2:
        vals = [rng.randint(-3, 3) for _ in range(len(classes[h]) - 1)]
        for idx, v in zip(classes[h][:-1], vals):
            e_int[idx] = v
        e_int[classes[h][-1]] = -sum(vals)
    # Force E_a = E_{h-a} for 1 <= a < h
    for a in range(1, h):
        b = h - a
        if a > b:
            continue
        if a == b:
            vals = [rng.randint(-3, 3) for _ in range(len(classes[a]))]
            for idx, v in zip(classes[a], vals):
                e_int[idx] = v
        else:
            if classes[a] and classes[b]:
                target = rng.randint(-4, 4)
                va = [rng.randint(-3, 3) for _ in range(len(classes[a]) - 1)]
                for idx, v in zip(classes[a][:-1], va):
                    e_int[idx] = v
                e_int[classes[a][-1]] = target - sum(va)
                vb = [rng.randint(-3, 3) for _ in range(len(classes[b]) - 1)]
                for idx, v in zip(classes[b][:-1], vb):
                    e_int[idx] = v
                e_int[classes[b][-1]] = target - sum(vb)
    # Ensure sum(e_int) == 0 (for h even, the middle class E_{h/2} must be -sum of others)
    total_e = sum(e_int)
    if h % 2 == 0 and classes[h // 2]:
        e_int[classes[h // 2][0]] -= total_e
    elif total_e != 0:
        # Adjust a paired class symmetrically (changes sum by 2*delta); make total_e even first
        if h >= 3 and classes[1] and classes[h - 1]:
            if total_e % 2 != 0:
                return make_complementary_matrix(N, h, rng)
            e_int[classes[1][0]] -= total_e // 2
            e_int[classes[h - 1][0]] -= total_e // 2
        else:
            return make_complementary_matrix(N, h, rng)
    assert sum(e_int) == 0
    # Realize e_int via consecutive pairs c[i][i+1]
    c = [[0] * N for _ in range(N)]
    running = 0
    for i in range(N - 1):
        running += e_int[i]
        c[i][i + 1] = running
    # Add random diagonal d_i with sum d_i = -sum c_{ij} (so total sum = 0 and Q != 0)
    off_sum = sum(c[i][i + 1] for i in range(N - 1))
    d_vals = [rng.randint(-4, 4) for _ in range(N - 1)]
    for i, v in enumerate(d_vals):
        c[i][i] = v
    c[N - 1][N - 1] = -off_sum - sum(d_vals)
    assert sum(sum(row) for row in c) == 0
    d, e, Q = partial_fractions(c)
    assert e == [Fraction(v) for v in e_int]
    # Check complementary condition
    Ea = {a: sum(e[i] for i in classes[a]) for a in range(1, h + 1)}
    assert Ea[h] == 0
    for a in range(1, h):
        assert Ea[a] == Ea[h - a]
    return c, d, e, Q


def test_fractional_grid_lemma() -> None:
    rng = random.Random(12345)
    checks = 0
    nontrivial_m2 = 0
    # Test standard random matrices on h = 1..6
    for h in range(1, 7):
        N = max(h + 3, 9)
        for _ in range(15):
            c, d, e, Q = make_complementary_matrix(N, h, rng)
            if Q == 0:
                continue
            k = 2
            while lam_monomial(d, e, k) == 0:
                k += 1
            for p in primes_in(math.isqrt(N) + 1, N):
                if p % h == 0 or h % p == 0:
                    continue
                Bp = bp_coeff(e, h, p)
                pinv = pow(p, -1, h)
                def f(i: int) -> int:
                    r = (i - 1) % p + 1
                    return r - p * rho_h(r * pinv, h)
                assert Q - h * p * Bp == sum(e[i] * f(i + 1) for i in range(N))
                m = k // p
                assert vp_frac(Q - h * p * Bp, p) >= max(0, m - 1)
                checks += 1

    # Deliberately construct a high-vanishing example (m = floor(k/p) >= 2!)
    # Use e_i = (-1)^i * C(N-1, i-1) and d_i = 0? No, we need Q != 0:
    # Take R(x) = 1 / prod_{j=1}^M (x+j) ... wait, we need double poles.
    # For h = 1, take N = 12, p = 3 (wait p > sqrt(N) -> p >= 5 for N = 12; use N = 16, p = 5, need k >= 10!).
    # Construct R(x) = (x+a) / prod_{j=1}^N (x+j)^2? Even easier: put c_{i,j} from
    # (1-x)^a (1-y)^b with a=b=6, N=13 -> p=5, p^2=25>12, k >= 12 -> m >= 2!
    for p, h in [(5, 1), (5, 2), (5, 3)]:
        N = 14  # p^2 = 25 > N
        # Build 1-indexed e_i, d_i for R(x) = sum_{i=1}^N ... using finite differences of (x+1)..(x+N)
        # Wait: any polynomial P(x,y) = (1-x)^a (1-y)^b gives lambda(X^r) = 0 for r < a+b!
        # Verify: R(x) = int_{(0,1)^2} (uv)^x (1-u)^a(1-v)^b dudv = a!b! / (prod_{l=0}^a (x+1+l) * prod_{l=0}^b (x+1+l))
        # which decays like x^{-(a+b+2)} at infinity -> k = a+b+1!
        # If h = 1: automatic! If h = 2, 3: pair with complementary residue classes by using
        # P(u,v) = ((1-u^h)(1-v^h))^t -> all nonzero terms have same residue class!
        if h == 1:
            one_mx = {(0, 0): 1, (1, 0): -1}
            one_my = {(0, 0): 1, (0, 1): -1}
            P = poly2_mul(poly2_pow(one_mx, 6), poly2_pow(one_my, 6))
            mat = poly2_to_mat(P, N)
            d, e, Q = partial_fractions(mat)
            assert Q != 0
            k = 2
            while lam_monomial(d, e, k) == 0:
                k += 1
            assert k >= 10
            m = k // p
            assert m >= 2
            # Forward differences of f(i) = r(i) - p*rho_h(r(i)*pinv)
            pinv = pow(p, -1, h)
            def f(i: int) -> int:
                r = (i - 1) % p + 1
                return r - p * rho_h(r * pinv, h)
            seq = [f(i) for i in range(k + 20)]
            a_j = [seq[0]]
            cur = seq
            for j in range(1, k + 10):
                cur = [cur[i + 1] - cur[i] for i in range(len(cur) - 1)]
                a_j.append(cur[0])
                assert vp_int(a_j[j], p) >= (j - 1 + p - 2) // (p - 1)
            # Check polynomial F(X) = sum_{j<k} a_j C(X, j) has F'(i) in p^(m-1) Z_(p)
            Fpoly = [Fraction(0)]
            for j in range(k):
                bp = binom_poly(j)
                if len(bp) > len(Fpoly):
                    Fpoly += [Fraction(0)] * (len(bp) - len(Fpoly))
                for idx, coef in enumerate(bp):
                    Fpoly[idx] += a_j[j] * coef
            dF = poly_deriv(Fpoly)
            for i in range(1, N + 1):
                assert vp_frac(poly_eval(dF, Fraction(i)), p) >= m - 1
            Bp = bp_coeff(e, h, p)
            assert vp_frac(Q - h * p * Bp, p) >= m - 1
            nontrivial_m2 += 1
        else:
            # Test a high-vanishing fractional-grid f(i) directly on forward differences & F'(i)
            pinv = pow(p, -1, h)
            def fh(i: int) -> int:
                r = (i - 1) % p + 1
                return r - p * rho_h(r * pinv, h)
            k = 12
            m = k // p
            assert m == 2
            seq = [fh(i) for i in range(k + 25)]
            a_j = [seq[0]]
            cur = seq
            for j in range(1, k + 15):
                cur = [cur[i + 1] - cur[i] for i in range(len(cur) - 1)]
                a_j.append(cur[0])
                assert vp_int(a_j[j], p) >= (j - 1 + p - 2) // (p - 1)
            Fpoly = [Fraction(0)]
            for j in range(k):
                bp = binom_poly(j)
                if len(bp) > len(Fpoly):
                    Fpoly += [Fraction(0)] * (len(bp) - len(Fpoly))
                for idx, coef in enumerate(bp):
                    Fpoly[idx] += a_j[j] * coef
            dF = poly_deriv(Fpoly)
            for i in range(1, N + 1):
                assert vp_frac(poly_eval(dF, Fraction(i)), p) >= m - 1
            nontrivial_m2 += 1

    print(f"Fractional-grid lemma checks: {checks} random passed; {nontrivial_m2} nontrivial m>=2 checks passed")


def shifted_legendre(j: int) -> list[Fraction]:
    return [
        Fraction((-1) ** (j - l) * math.comb(j, l) * math.comb(j + l, l))
        for l in range(j + 1)
    ]


def poly_integral_01(a: list[Fraction]) -> Fraction:
    return sum(c / (i + 1) for i, c in enumerate(a))


def test_shifted_legendre() -> None:
    max_j = 8
    polys = [shifted_legendre(j) for j in range(max_j + 1)]
    for j in range(max_j + 1):
        Pj = polys[j]
        assert poly_eval(Pj, Fraction(0)) == (-1) ** j
        assert poly_eval(Pj, Fraction(1)) == 1
        # Orthogonality and norm
        for i in range(j + 1):
            val = poly_integral_01(poly_mul(polys[i], Pj))
            assert val == (Fraction(1, 2 * j + 1) if i == j else Fraction(0))
        # Check ODE: (z(1-z)P')' + j(j+1)P = 0
        dP = poly_deriv(Pj)
        z_1mz_dP = poly_mul([Fraction(0), Fraction(1), Fraction(-1)], dP)
        lhs = poly_deriv(z_1mz_dP)
        while len(lhs) < len(Pj):
            lhs.append(Fraction(0))
        for l in range(len(Pj)):
            assert lhs[l] + j * (j + 1) * Pj[l] == 0
        # Sample |P_j(z)| <= 1 on [0, 1]
        for s in range(21):
            assert abs(poly_eval(Pj, Fraction(s, 20))) <= 1
    print(f"Shifted Legendre checks passed for 0 <= j <= {max_j}")


def main() -> None:
    test_partial_fractions_and_laurent()
    print("Partial fraction, Laurent, and Lemma 2 checks passed")
    test_corner_zeros_and_sondow()
    test_fractional_grid_lemma()
    test_shifted_legendre()
    print("ALL VERIFICATION CHECKS PASSED")


if __name__ == "__main__":
    main()
