"""Explicit complex four-vectors (M_N = 1, M_pi = 0.2). Follows the pair mass s from (E-m)^2 down to the cutoff and
locates where W^2 = (P-r-r')^2 meets (M_N+M_pi)^2, for two configurations in which W^2 stays real:
  opposite : spectators p' = -p, relative momenta n = n' parallel to p
  symmetric: p' = p, r' = r, relative momentum orthogonal to p"""
import numpy as np
from scipy.optimize import brentq
from domain import sigma_star, sigma_min
M, m = 1.0, 0.2
THR = (M + m) ** 2
G = np.diag([1, -1, -1, -1])
sq = lambda v: v @ G @ v

def pion(E, s, sign, n):
    """pion of the pair; spectator pion along sign*z; n = relative direction in the pair rest frame"""
    w = (E * E + m * m - s) / (2 * E)
    p = np.sqrt(max(w * w - m * m, 0))
    Q = np.array([E - w, 0, 0, -sign * p])
    U = Q / np.sqrt(s)
    v = np.r_[U[1:] @ n, n + U[1:] * (U[1:] @ n) / (1 + U[0])]
    q = np.sqrt(complex((s - (M + m) ** 2) * (s - (M - m) ** 2) / (4 * s)))
    r = (s + m * m - M * M) / (2 * s) * Q + q * v
    k = np.array([w, 0, 0, sign * p])
    N = Q - r
    for a, mass in ((k, m), (N, M), (r, m)):
        assert abs(sq(a) - mass**2) < 1e-12
    return r

def W2(E, s, symmetric=False):
    if symmetric:
        a = b = pion(E, s, 1, np.array([1.0, 0, 0]))
    else:
        a, b = (pion(E, s, sg, np.array([0, 0, 1.0])) for sg in (1, -1))
        Q0 = (E * E + s - m * m) / (2 * E)
        eq1 = E * E - 2 * E * (s + m * m - M * M) * Q0 / s + 4 * m * m * Q0**2 / s
        c = sq(np.array([E, 0, 0, 0]) - a - b)
        assert abs(c - eq1) < 1e-12
        if s < THR:   # r' is the parity image of the complex conjugate of r
            assert np.abs(b - np.r_[1, -1, -1, -1] * a.conj()).max() < 1e-12
    w = sq(np.array([E, 0, 0, 0]) - a - b)
    assert abs(w.imag) < 1e-12
    return w.real

if __name__ == "__main__":
    print("   E    sigma_min  sigma*   s_c opposite  s_c symmetric   W2 (opposite) at s=(E-m)^2, at N pi threshold, at sigma_min")
    for E in (1.256, 1.3, 1.35, 1.4, 1.45, 1.5, 1.55, 1.59, 1.599):
        top = (E - m) ** 2
        grid = np.linspace(top, sigma_min(E), 4001)
        sc = []
        for sym in (False, True):
            vals = np.array([W2(E, s, sym) for s in grid])
            i = np.argmax(vals > THR)
            assert vals[i] > THR and (vals[:i] < THR).all()
            sc.append(brentq(lambda s: W2(E, s, sym) - THR, grid[i], grid[i - 1]))
        at = f"{W2(E, THR):.4f}" if top > THR else "  --  "
        print(f"{E:6.3f}  {sigma_min(E):.5f}  {sigma_star(E, m):.5f}  {sc[0]:.5f}       {sc[1]:.5f}        {W2(E, top):.4f}  {at}  {W2(E, sigma_min(E)):.4f}")
