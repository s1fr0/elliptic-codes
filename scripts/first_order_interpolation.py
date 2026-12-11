"""First-order interpolation matrix and Taylor expansions on short Weierstrass curves."""

import numpy as np
from sage.all import EllipticCurve, PolynomialRing, binomial, matrix


class EllipticCoordRing:
    """Taylor expansions in the pole-order basis of a short Weierstrass curve."""

    def __init__(self, field, a, b):
        self.F = field
        self.A_E = field(a)
        self.E = EllipticCurve(field, [a, b])

    def taylor_xy(self, P, m):
        X = [self.F(0)] * m
        Y = [self.F(0)] * m
        X[0], Y[0] = self.F(P[0]), self.F(P[1])
        for r in range(m - 1):
            inv_rp1 = self.F(r + 1) ** (-1)
            X[r + 1] = 2 * Y[r] * inv_rp1
            s_sq = sum(X[i] * X[r - i] for i in range(r + 1))
            Y[r + 1] = (3 * s_sq + (self.A_E if r == 0 else self.F(0))) * inv_rp1
        return X, Y

    def taylor_basis_table(self, P, max_pole, m):
        X, Y = self.taylor_xy(P, m)
        PT = PolynomialRing(self.F, 'T')
        Xp, Yp = PT(X), PT(Y)
        powX = [PT(1)]
        for _ in range(max_pole // 2):
            powX.append((powX[-1] * Xp).truncate(m))
        tab = {}
        for s in range(max_pole + 1):
            if s == 1:
                continue
            poly = powX[s // 2] if (s % 2 == 0) else (powX[(s - 3) // 2] * Yp).truncate(m)
            lst = poly.list()
            tab[s] = lst + [self.F(0)] * (m - len(lst))
        return tab


def build_gamma_row_basis_d1(F, m, B_par):
    """Curve-independent row basis of the first-order local substitution map."""
    V_basis = [(r, a, b) for r in range(m) for a in range(r + 1) for b in range(B_par + 1)]
    row_map = {}
    entries = {}
    for col, (r, a, b) in enumerate(V_basis):
        for c in range(a + 1):
            if r + c < m:
                key = (r, c, b + a - c)
                if key not in row_map:
                    row_map[key] = len(row_map)
                entries[(row_map[key], col)] = F(binomial(a, c))
    G = matrix(F, len(row_map), len(V_basis), entries)
    rk = G.rank()
    return V_basis, G.echelon_form()[:rk, :]


def interpolate_d1_fast(E_ring, pts, recv, k, m, A, B_par, B_jet=None):
    """Assemble the first-order scalar interpolation matrix and return a nonzero kernel vector."""
    F = E_ring.F
    p = int(F.order())
    if B_jet is None:
        B_jet = (m * A - 1) // k
    monoms = []
    for b1 in range(min(B_par, B_jet) + 1):
        for b0 in range(B_jet - b1 + 1):
            rem = m * A - 1 - k * b0 - (k + 1) * b1
            if rem >= 0:
                for s in range(rem + 1):
                    if s != 1:
                        monoms.append((s, b0, b1))
    V_basis, R_Gamma = build_gamma_row_basis_d1(F, m, B_par)
    rk = R_Gamma.nrows()
    dimV = len(V_basis)
    dimQ = len(monoms)
    n = len(pts)

    assert dimV * (p - 1) * (p - 1) < (1 << 62), "Prime exceeds int64 accumulator bound"
    R_np = np.array([[int(R_Gamma[r, c]) for c in range(dimV)] for r in range(rk)], dtype=np.int64)
    s_arr = np.array([s for (s, _, _) in monoms], dtype=np.int64)
    b0_arr = np.array([b0 for (_, b0, _) in monoms], dtype=np.int64)
    b1_arr = np.array([b1 for (_, _, b1) in monoms], dtype=np.int64)
    b1_indices = [np.where(b1_arr == b1)[0] for b1 in range(B_par + 1)]
    max_pole = int(s_arr.max())
    max_b0 = int(b0_arr.max())

    bin_mat = np.zeros((max_b0 + 1, m), dtype=np.int64)
    for b0 in range(max_b0 + 1):
        for a in range(min(b0, m - 1) + 1):
            bin_mat[b0, a] = int(F(binomial(b0, a)))

    M_np = np.empty((n * rk, dimQ), dtype=np.int64)
    Psi_np = np.zeros((dimV, dimQ), dtype=np.int64)
    for i in range(n):
        tay_phi = E_ring.taylor_basis_table(pts[i], max_pole, m)
        tay_mat = np.zeros((max_pole + 1, m), dtype=np.int64)
        for s_ord, coeffs in tay_phi.items():
            tay_mat[s_ord, :] = [int(c) for c in coeffs]
        v = recv[i]
        v_pows = [F(1)]
        for _ in range(max_b0):
            v_pows.append(v_pows[-1] * v)
        bv_mat = np.zeros((max_b0 + 1, m), dtype=np.int64)
        for b0 in range(max_b0 + 1):
            for a in range(min(b0, m - 1) + 1):
                bv_mat[b0, a] = (bin_mat[b0, a] * int(v_pows[b0 - a])) % p
        Psi_np.fill(0)
        for row, (r, a, b1) in enumerate(V_basis):
            cols = b1_indices[b1]
            if len(cols) > 0:
                Psi_np[row, cols] = (tay_mat[s_arr[cols], r - a] * bv_mat[b0_arr[cols], a]) % p
        M_np[i * rk : (i + 1) * rk, :] = (R_np @ Psi_np) % p

    M = matrix(F, M_np.tolist())
    ker = M.right_kernel()
    return monoms, ker.basis()[0], M.nrows(), M.ncols()


def q_dict_from_vec(monoms, q_vec):
    """Represent Q(x, y, Y0, Y1) as a mapping (b0, b1) -> [(s, coeff)]."""
    d = {}
    for c, (s, b0, b1) in zip(q_vec, monoms):
        if c != 0:
            d.setdefault((b0, b1), []).append((s, c))
    return d


def diff_q_dict(Q_dict, var_idx, F):
    """Formal partial derivative of Q with respect to Y0 (var_idx=0) or Y1 (var_idx=1)."""
    out = {}
    for (b0, b1), terms in Q_dict.items():
        exp = b0 if var_idx == 0 else b1
        if exp == 0:
            continue
        nk = (b0 - 1, b1) if var_idx == 0 else (b0, b1 - 1)
        ce = F(exp)
        nt = [(s, c * ce) for (s, c) in terms if c * ce != 0]
        if nt:
            out[nk] = nt
    return out
