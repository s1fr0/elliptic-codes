"""SageMath verification and concrete examples for "Elliptic Codes Beyond Johnson".

Run from the repository root with:
    sage -python scripts/verify_theorems.py
"""

from fractions import Fraction
from itertools import combinations, product
from math import ceil, comb

import numpy as np
from sage.all import EllipticCurve, GF, PolynomialRing, matrix, vector

from first_order_interpolation import (
    EllipticCoordRing,
    diff_q_dict,
    interpolate_d1_fast,
    q_dict_from_vec,
)


def finite_counts(n, k, agreement, m, b, jet):
    pole_orders = (
        m * agreement - 1 - k * t - j
        for t in range(jet + 1)
        for j in range(min(b, t) + 1)
    )
    # On an elliptic curve the pole semigroup at O is {0, 2, 3, ...}.
    columns = sum(max(0, pole) + (pole == 0) for pole in pole_orders)
    rank = sum(
        min(m - r, max(0, min(u, r) - max(0, u - b) + 1))
        for u in range(jet + 1)
        if k * u < m * agreement
        for r in range(m)
    )
    return columns, n * rank


def affine_list(p, points, word, threshold):
    """Exhaustive search over L(3O) = span{1, x, y}."""
    x, y = np.array(points, dtype=int).T
    answers = {}
    for b, c in product(range(p), repeat=2):
        intercept = (word - b * x - c * y) % p
        counts = np.bincount(intercept, minlength=p)
        for a in np.flatnonzero(counts >= threshold):
            answers[int(a), b, c] = int(counts[a])
    return answers


def field_values(poly, u, v, p):
    """Evaluate a sparse bivariate polynomial over F_p on an integer grid."""
    values = np.zeros_like(u)
    for (i, j), coefficient in poly.dict().items():
        u_power = np.ones_like(u)
        v_power = np.ones_like(v)
        for _ in range(i):
            u_power = u_power * u % p
        for _ in range(j):
            v_power = v_power * v % p
        values = (values + int(coefficient) * u_power * v_power) % p
    return values


def recover_at_center(curve, equation, center, points, word, threshold):
    """Implicit-derivative jet recovery in the basis 1, x, y at a rational center."""
    F = curve.F
    p = int(F.order())
    ring = PolynomialRing(F, names=("u", "v"))
    u, v = ring.gens()
    x0, y0 = center
    fp = 3 * x0**2 + curve.A_E
    jet = matrix(F, [[1, x0, y0], [0, 2 * y0, fp], [0, 2 * fp, 12 * x0 * y0]])
    inverse = jet.inverse()
    max_pole = max(s for terms in equation.values() for s, _ in terms)
    taylor = curve.taylor_basis_table(center, max_pole, 3)
    answers = {}
    stages = 0
    while equation:
        order = max(j for _, j in equation)
        if not order and max(i for i, _ in equation) == 0:
            break
        stage = []
        for t, factorial in enumerate((1, 1, 2)):
            stage.append(
                ring.sum(
                    sum(c * taylor[s][t] * factorial for s, c in terms) * u**i * v**j
                    for (i, j), terms in equation.items()
                )
            )
        H, Hx, Hxx = stage
        derivative = H.derivative(v if order else u)
        if order:
            us, vs = np.indices((p, p), dtype=int)
        else:
            us = np.arange(p, dtype=int)
            vs = np.zeros_like(us)
        keep = (field_values(H, us, vs, p) == 0) & (field_values(derivative, us, vs, p) != 0)
        for a, b in zip(us[keep], vs[keep]):
            u0, u1 = F(int(a)), F(int(b))
            S = derivative(u0, u1)
            if order:
                u2 = -(Hx(u0, u1) + H.derivative(u)(u0, u1) * u1) / S
            else:
                u1 = -Hx(u0, 0) / S
                u2 = -(
                    Hxx(u0, 0)
                    + 2 * Hx.derivative(u)(u0, 0) * u1
                    + H.derivative(u, 2)(u0, 0) * u1**2
                ) / S
            coeffs = tuple(map(int, inverse * vector(F, [u0, u1, u2])))
            a0, a1, a2 = coeffs
            evaluations = (a0 + a1 * points[:, 0] + a2 * points[:, 1]) % p
            score = int(np.count_nonzero(evaluations == word))
            if score >= threshold:
                answers[coeffs] = score
        equation = diff_q_dict(equation, 1 if order else 0, F)
        stages += 1
    return answers, stages


def test_first_order():
    n, k, A, m, b, J = 49, 3, 12, 7, 3, 28
    p = 59
    F = GF(p)
    curve = EllipticCoordRing(F, 2, 3)
    points = sorted((int(P[0]), int(P[1])) for P in curve.E.points() if not P.is_zero())
    coords = np.array(points[:n])
    x, y = coords.T
    word = np.random.default_rng(4).integers(0, p, n)
    word[:A] = (1 + 2 * x + 3 * y)[:A] % p
    word[A : 2 * A] = (7 + 4 * x + 8 * y)[A : 2 * A] % p
    truth = affine_list(p, coords, word, A)
    field_points = [(F(int(a)), F(int(b))) for a, b in coords]
    received = [F(int(a)) for a in word]
    monoms, kernel_vector, rows, cols = interpolate_d1_fast(
        curve, field_points, received, k, m, A, b, B_jet=J
    )
    assert (cols, rows) == finite_counts(n, k, A, m, b, J) == (4122, 4116)
    equation = q_dict_from_vec(monoms, kernel_vector)
    decoded = {}
    centers_used = 0
    for px, py in points[n:]:
        center = F(px), F(py)
        fp = 3 * center[0] ** 2 + curve.A_E
        if 24 * center[0] * center[1] ** 2 == 2 * fp**2:
            continue
        found, _ = recover_at_center(curve, equation, center, coords, word, A)
        decoded.update(found)
        centers_used += 1
    assert decoded == truth == {(1, 2, 3): 12, (7, 4, 8): 12}
    assert k * n - A * A == 3
    print(f"F_59, n=49: full list {truth}, agrees over all {p**3} messages; {centers_used} centers")


def test_singular_stage():
    F = GF(37)
    curve = EllipticCoordRing(F, -1, 0)
    points = sorted((int(P[0]), int(P[1])) for P in curve.E.points() if not P.is_zero())
    coords = np.array(points[:15])
    word = np.zeros(len(coords), dtype=int)
    u, v = PolynomialRing(F, names=("u", "v")).gens()
    T = u**2 * (v - 1) * (v - 2) * (v - 3) * (v - 4)
    equation = {tuple(e): [(0, c)] for e, c in T.dict().items()}
    center = (F(0), F(0))
    decoded, stages = recover_at_center(curve, equation, center, coords, word, 12)
    assert decoded == affine_list(37, coords, word, 12) == {(0, 0, 0): 15}
    print(f"F_37: singular candidate recovered at a 2-torsion point in {stages} stages")


def closure_patterns(residuals, equations=(), nonzero=None):
    """Algebraic-closure zero patterns via Rabinowitsch's trick."""
    ring = residuals[0].parent()
    inv = ring.gens()[-1]
    nodes = [((), list(equations), ring.one() if nonzero is None else nonzero)]
    for i, polynomial in enumerate(residuals):
        new_nodes = []
        for support, zeros, nonzero_product in nodes:
            for indices, equations, nonzeros in (
                (support + (i,), zeros + [polynomial], nonzero_product),
                (support, zeros, nonzero_product * polynomial),
            ):
                ideal = ring.ideal(equations + [inv * nonzeros - 1])
                if ring.one() not in ideal:
                    new_nodes.append((indices, equations, nonzeros))
        nodes = new_nodes
    return {indices for indices, _, _ in nodes}


def linear_pattern_cover(residuals):
    """Zero-index cover produced by descending-cardinality prefix elimination."""
    ring = residuals[0].parent()
    active = [((), ring.one())]
    for i, polynomial in enumerate(residuals):
        children = active + [(indices + (i,), p * polynomial) for indices, p in active]
        children.sort(key=lambda node: -len(node[0]))
        pivots = {}
        active = []
        for indices, p in children:
            row = dict(p.dict())
            while row:
                lead = max(row)
                coeff = row[lead]
                if lead not in pivots:
                    pivots[lead] = {mon: c / coeff for mon, c in row.items()}
                    active.append((indices, p))
                    break
                for mon, c in pivots[lead].items():
                    value = row.get(mon, 0) - coeff * c
                    if value:
                        row[mon] = value
                    else:
                        row.pop(mon, None)
    return {
        tuple(i for i in range(len(residuals)) if i not in nonzeros)
        for nonzeros, _ in active
    }


def test_curve_chart_patterns():
    F = GF(17)
    points = [(2, 7), (3, 6), (5, 6), (8, 2), (9, 6), (11, 8)]
    assert all(F(y * y) == F(x**3 + 2 * x + 3) for x, y in points)
    word = [F(1 + x if i < 3 else 3 + 2 * x) for i, (x, _) in enumerate(points)]
    ring = PolynomialRing(F, names=("u", "v", "inv"))
    u, v, _ = ring.gens()
    x0, y0 = points[0]
    det = F(2 * y0)
    T = (v - det) * (v - 2 * det)
    separant = T.derivative(v)
    residuals = [det * (u - w) + (x - x0) * v for (x, _), w in zip(points, word)]
    patterns = closure_patterns(residuals, equations=[T], nonzero=det * separant)
    cover = linear_pattern_cover(residuals)
    assert patterns <= cover
    decoded = set()
    for indices in cover:
        if len(indices) < 3:
            continue
        restricted = matrix(F, [[1, points[i][0]] for i in indices])
        try:
            coefficients = restricted.solve_right(vector(F, [word[i] for i in indices]))
        except ValueError:
            continue
        a, b = coefficients
        if sum(a + b * x == w for (x, _), w in zip(points, word)) >= 3:
            decoded.add((int(a), int(b)))
    truth = {
        (a, b)
        for a, b in product(range(17), repeat=2)
        if sum(F(a + b * x) == w for (x, _), w in zip(points, word)) >= 3
    }
    assert decoded == truth == {(1, 1), (3, 2)}
    print("F_17: prefix-product cover contains all geometric patterns; decoder matches all 289 messages")


def test_large_certificates():
    n, m = 2**18, 40
    data = [
        (131072, 182427, 10, 56, 6178304, 17119, 102, 110),
        (65536, 124466, 16, 76, 4251700, 46840, 103, 111),
        (32768, 85224, 20, 105, 22793225, 14116, 101, 109),
        (16384, 58354, 24, 143, 18481845, 27118, 101, 109),
    ]
    for k, A, b, J, surplus, linear_degree, linear_bits, powers_bits in data:
        N, nR = finite_counts(n, k, A, m, b, J)
        assert N - nR == surplus and A * A < (k - 1) * n
        assert k * (n * (k - 1) - A**2) > n**2
        M = n * (1 + 2 * k * (J - 1))
        scalar = (b + 1) * J * (M + J + 2)
        assert scalar.bit_length() == 52
        for ell, bits in ((1, linear_bits), (16, powers_bits)):
            H = ell * J * nR // surplus
            assert (H + 1) * N > (H + ell * J + 1) * nR
            assert H * N <= (H + ell * J) * nR
            if ell == 1:
                assert H == linear_degree
            challenge = n * (ell + 2 * k * H)

            def quotient_dimension(h):
                jet_box = comb(M + h, h)
                jet_boundary = sum(comb(t + h - 1, h - 1) for t in range(M - J + 1, M + 1))
                return H * jet_box + (challenge - H + 1) * jet_boundary

            count = ell * (b + 1) * (quotient_dimension(2) + (J + 1) * quotient_dimension(1))
            assert count.bit_length() == bits
            assert count * 2 ** (149 if ell == 1 else 141) < 2**252
        print(f"n=2^18, k={k}: list < 2^52, line < 2^{linear_bits}, degree-16 < 2^{powers_bits}")


def test_small_characteristic_regime():
    F = GF(125, "a")
    curve = EllipticCurve(F, [-1, 0])
    points = [(P[0], P[1]) for P in curve.points() if not P.is_zero()][:12]
    basis = matrix(F, [[1, x, y] for x, y in points])
    answers = set()
    for indices in combinations(range(12), 4):
        restriction = basis.matrix_from_rows(indices)
        assert restriction.rank() == 3
        coefficients = restriction.solve_right(vector(F, [0] * 4))
        if (basis * coefficients).list().count(F.zero()) >= 10:
            answers.add(tuple(coefficients))
    assert answers == {(F.zero(), F.zero(), F.zero())}
    print("F_125: small-dimension regime recovers the unique message when p <= m")


def test_published_rs_comparison():
    """Reed-Solomon finite-length bounds from Dao, Kominers, and Thaler (Proposition 8.7 and Appendix C.2)."""
    n, m = 2**18, 40
    for k, A, b, J, list_bits, bad_bits in (
        (131072, 182426, 10, 56, 39, 79),
        (65536, 124465, 16, 76, 40, 81),
        (32768, 85223, 20, 105, 42, 81),
        (16384, 58353, 24, 143, 44, 84),
    ):
        D = k - 1
        N = sum(max(0, m * A - D * t + j) for t in range(J + 1) for j in range(min(t, b) + 1))
        R = sum(
            min(m - s, max(0, min(t, s) - max(0, t - b) + 1))
            for s in range(m)
            for t in range(J + 1)
            if s + (D - 1) * t < m * A
        )
        gamma = 1 + Fraction(N - n * R, 2 * n * R)
        assert n * R < gamma * n * R < N
        H = max(1, ceil(J / (gamma - 1)))
        delta = Fraction(A - k, n)
        lists = 2 * J**3 * n / delta
        bad = (H + 2 * J**3 / delta * (16 * H / delta + 3)) * n**2
        assert ceil(lists).bit_length() == list_bits
        assert ceil(bad).bit_length() == bad_bits
        print(f"Reed-Solomon comparison at A={A}: list < 2^{list_bits}, exceptions < 2^{bad_bits}")


def test_deep_specialization():
    n, q, security, L = 2**18, 2**252, 140, 2**52
    for k, A in ((131072, 182427), (65536, 124466), (32768, 85224), (16384, 58354)):
        mu = k.bit_length() - 1
        assert 2**mu == k and A > k
        assert q > Fraction(2 * (n - A), A - k) - 2
        theta = Fraction(mu, q)
        assert (2 ** (security // 2) * L) ** 2 * theta < 1
        K_upper = (1 + Fraction(2 * q * q, q * q - 1)) * 2
        assert K_upper < 8 and 3 * 47 > security
        error_upper = (
            Fraction(2, 2**security)
            + Fraction(n - A, q)
            + Fraction(n - A, q * q - 1)
            + 2**47 * K_upper * theta
        )
        assert error_upper < Fraction(1, 2**138)
    print("Two-round DEEP: all four failure bounds strictly below 2^-138 at A_0 + 1")


def test_divisor_transfer():
    F = GF(17**4, "a")
    curve = EllipticCurve(F, [2, 3])
    T = curve(F(-1), F.zero())
    halves = T.division_points(2)
    assert len(halves) > 0
    Q = halves[0]
    assert 2 * Q == T and (Q[0] ** 17 != Q[0] or Q[1] ** 17 != Q[1])
    slope = (3 * Q[0] ** 2 + 2) / (2 * Q[1])
    xs = [(2, 7), (3, 6), (5, 6), (8, 2), (9, 6), (11, 8)]
    scaled, translated = [], []
    for xx, yy in xs:
        x, y = F(xx), F(yy)
        h = (x + 1) / (y - Q[1] - slope * (x - Q[0]))
        scaled.append([h, h * y / (x + 1)])
        translated.append([1, (curve(x, y) - Q)[0]])
    left, right = matrix(F, scaled).transpose(), matrix(F, translated).transpose()
    assert left.rank() == 2 and left.row_space() == right.row_space()
    print("F_17^4: cyclic-subgroup divisor and translated one-point code agree up to diagonal scaling")


def test_implicit_lift():
    F = GF(101)
    ring = PolynomialRing(F, names=("x", "y", "u0", "u1", "u2"))
    x, y, u0, u1, u2 = ring.gens()
    curve_relation = ring.ideal(y * y - x**5 + x).groebner_basis()

    def normal(f):
        return ring(f).reduce(curve_relation)

    def curve_d(f):
        return normal(2 * y * f.derivative(x) + (5 * x**4 - 1) * f.derivative(y))

    f = x**2 + 3 * y
    jets = [f]
    for _ in range(6):
        jets.append(curve_d(jets[-1]))
    T = u2**2 + u1 * u0 - jets[2] ** 2 - jets[1] * jets[0]
    S = T.derivative(u2)

    def l0(a):
        return (
            2 * y * a.derivative(x)
            + (5 * x**4 - 1) * a.derivative(y)
            + u1 * a.derivative(u0)
            + u2 * a.derivative(u1)
        )

    def V(a):
        return normal(S * l0(a) - l0(T) * a.derivative(u2))

    def at_message(a):
        return normal(a(x, y, *jets[:3]))

    numerator, power = u2, 0
    for j in range(3, 7):
        numerator = normal(S * V(numerator) - power * numerator * V(S))
        power += 2
        assert normal(at_message(numerator) - at_message(S) ** power * jets[j]) == 0
    print("Genus 2: order-two cleared implicit lift verified identically through D^6")


def test_symbolic_supports():
    F = GF(7)
    ring = PolynomialRing(F, names=("a", "z", "inv"))
    a, z, _ = ring.gens()
    w0, w1 = (0, 0, 1, 2), (0, 0, 2, 1)
    residuals = [a - b - z * c for b, c in zip(w0, w1)]
    patterns = closure_patterns(residuals)
    assert patterns <= linear_pattern_cover(residuals)
    observed = set()
    exceptional = set()
    for I in patterns:
        if len(I) < 2:
            continue
        common = len({w0[i] for i in I}) == len({w1[i] for i in I}) == 1
        possible = set()
        for challenge, candidate in product(range(7), repeat=2):
            exact = tuple(i for i in range(4) if (w0[i] + challenge * w1[i] - candidate) % 7 == 0)
            observed.add(exact)
            if exact == I:
                possible.add(challenge)
                if common:
                    assert (w0[I[0]] + challenge * w1[I[0]]) % 7 == candidate
        if not common:
            assert len(possible) <= 1
            exceptional.update(possible)
    assert observed <= patterns and 1 in exceptional
    extension_example = [a**2 - 3, a]
    assert (0,) in closure_patterns(extension_example) <= linear_pattern_cover(extension_example)
    assert closure_patterns([a, a**2]) < linear_pattern_cover([a, a**2])
    for residuals in ([ring.zero(), a, ring.one(), a], [a, z, a * z, a + z]):
        assert closure_patterns(residuals) <= linear_pattern_cover(residuals)
    print(f"F_7: affine-line support lifting checked; exceptional challenges {sorted(exceptional)}")


if __name__ == "__main__":
    for params, expected in [
        ((49, 3, 12, 7, 3, 28), (4122, 4116)),
        ((60, 9, 23, 8, 3, 20), (6639, 6600)),
        ((65, 5, 18, 6, 3, 19), (4032, 4030)),
    ]:
        assert finite_counts(*params) == expected
    test_first_order()
    test_singular_stage()
    test_curve_chart_patterns()
    test_large_certificates()
    test_small_characteristic_regime()
    test_published_rs_comparison()
    test_deep_specialization()
    test_divisor_transfer()
    test_implicit_lift()
    test_symbolic_supports()
