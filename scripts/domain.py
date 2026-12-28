"""sigma*(E), tau*(E) and random tests of the bound Re W^2 < (M+m)^2 on the corrected domain (M_N = 1)."""
import numpy as np
rng = np.random.default_rng(7)
G = np.diag([1, -1, -1, -1.0])
sq = lambda v: np.einsum("...i,ij,...j", v, G, v)
root = lambda a, b, c: (-b + np.sqrt(b * b + 4 * a * c)) / (2 * a)
def sigma_star(E, m, M=1.0): a = E*E - m*m; return root(a, m*(2*M - m)*E*E + 2*m**4, a*(M*M*E*E - m**4))
def tau_star(E, m, M=1.0): D = E*E - M*M; return root(E*E - m*m, m*(2*M + m)*E*E - 2*m*m*D, m*m*D*D)
sigma_min = lambda E: 1.04**2 + (1.192**2 - 1.04**2) * ((E - 1.24) / 0.36) ** 2
def unit(N): x = rng.normal(size=(N, 3)); return x / np.linalg.norm(x, axis=1)[:, None]

def pions(E, s, ms, mu, m):
    """pion momenta in a state with spectator ms and pair (mu, m) of squared mass s, random directions"""
    N = len(s); Q0 = (E*E + s - ms*ms) / (2*E); w = E - Q0; p = np.sqrt(np.maximum(w*w - ms*ms, 0)); rs = np.sqrt(s)
    ph, n = unit(N), unit(N)
    U = np.c_[Q0/rs, -(p/rs)[:, None]*ph]; e = (s + m*m - mu*mu) / (2*rs)
    q = np.sqrt(((s - (mu+m)**2) * (s - (mu-m)**2) / (4*s)).astype(complex))
    g = (U[:, 1:]*n).sum(1); v = np.c_[g, n + U[:, 1:]*(g/(1 + U[:, 0]))[:, None]]
    r = e[:, None]*U + q[:, None]*v
    assert abs(sq(r) - m*m).max() < 1e-9 and abs(sq(rs[:, None]*U - r) - mu*mu).max() < 1e-9
    return [r, np.c_[w, p[:, None]*ph] + 0j] if ms == m else [r, rs[:, None]*U - r]

if __name__ == "__main__":
    print("   E   sigma_min  sigma*   tau*")
    for E in (1.255, 1.3, 1.35, 1.4, 1.45, 1.5, 1.55, 1.6):
        print(f"{E:6.3f}  {sigma_min(E):.4f}   {sigma_star(E, .2):.4f}  {tau_star(E, .2):.4f}")
    g = np.linspace(1.255, 1.6, 100001); d = sigma_star(g, .2) - sigma_min(g)
    print(f"max sigma*-sigma_min = {d.max():.5f} = {d.max()/.04:.3f} M_pi^2 at E = {g[d.argmax()]:.4f}; min = {d.min():.2e}")
    print(f"at E = 1.6: threshold - sigma* = {(1.44 - sigma_star(1.6, .2))/.04:.3f} M_pi^2, threshold - sigma_min = {(1.44 - sigma_min(1.6))/.04:.3f} M_pi^2")
    N = 60000
    for m in (0.05, 0.1463, 0.2, 0.33):
        worst = -9
        for E in np.linspace(1 + 1.2*m, 1 + 2.999*m, 9):
            legs = [pions(E, sigma_star(E, m) + ((E-m)**2 - sigma_star(E, m))*rng.random(N)**3, m, 1.0, m)]
            if (E-1)**2 > tau_star(E, m): legs.append(pions(E, tau_star(E, m) + ((E-1)**2 - tau_star(E, m))*rng.random(N)**3, 1.0, m, m))
            for A in legs:
                for B in legs:
                    for r in A:
                        for rp in B: worst = max(worst, sq(np.array([E, 0, 0, 0]) - r - rp).real.max() - (1 + m)**2)
        print(f"M_pi/M_N = {m}: max of Re W^2 - (M_N+M_pi)^2 on the corrected domain = {worst:.2e}")
