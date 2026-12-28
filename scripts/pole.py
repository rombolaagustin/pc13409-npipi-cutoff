"""Tree pole (p_N' - r)^2 = M_N^2: smallest |p_N'.r - m^2/2| found by random-start minimisation on the corrected domain."""
import sys
from multiprocessing import Pool
import numpy as np
from scipy.optimize import minimize
from domain import sigma_min, sigma_star, tau_star
M, m = 1.0, 0.2
def leg(E, y, pion_spect):
    ms, mu, lo, hi = (m, M, max(sigma_min(E), sigma_star(E, m)), (E-m)**2) if pion_spect else (M, m, tau_star(E, m), (E-M)**2)
    s = lo + (hi - lo) / (1 + np.exp(-np.clip(y[0], -50, 50))); ph = y[1:4]/np.linalg.norm(y[1:4]); n = y[4:7]/np.linalg.norm(y[4:7])
    Q0 = (E*E + s - ms*ms)/(2*E); w = E - Q0; p = np.sqrt(max(w*w - ms*ms, 0)); rs = np.sqrt(s)
    U = np.r_[Q0/rs, -(p/rs)*ph]; e = (s + m*m - mu*mu)/(2*rs); q = np.sqrt(complex((s - (mu+m)**2)*(s - (mu-m)**2)/(4*s)))
    g = U[1:] @ n; r = e*U + q*np.r_[g, n + U[1:]*g/(1 + U[0])]; k = np.r_[w, p*ph]
    return (rs*U - r, [r, k]) if pion_spect else (k, [r, rs*U - r])   # nucleon, pions
def job(a):
    E, A, B, seed = a; rng = np.random.default_rng(seed); best = 9
    if not (A and B) and (E-M)**2 <= tau_star(E, m): return E, A, B, None
    for j in range(2):
        def val(x):
            r = leg(E, x[:7], A)[1][j]; N = leg(E, x[7:], B)[0]; return abs(N[0]*r[0] - N[1:] @ r[1:] - m*m/2)
        for _ in range(8): best = min(best, minimize(val, rng.normal(size=14)*1.5, method="Nelder-Mead", options=dict(maxiter=2500, xatol=1e-7, fatol=1e-10)).fun)
    return E, A, B, best
if __name__ == "__main__":
    jobs = [(E, A, B, i) for i, (E, A, B) in enumerate((E, A, B) for E in (1.242, 1.25, 1.26, 1.3, 1.4, 1.5, 1.59) for A in (1, 0) for B in (1, 0))]
    with Pool(2) as p:
        for E, A, B, b in p.imap(job, jobs): print(f"E={E} initial spectator {'pi' if A else 'N '} final {'pi' if B else 'N '} min = {b if b is None else format(b, ".1e")}", flush=True)
