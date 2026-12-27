"""Section 3 finite checks. Run python numerics.py with NumPy and SciPy."""
from itertools import product
from math import gamma, log, pi, sqrt

import numpy as np
from scipy import sparse
from scipy.sparse.linalg import splu


def check(x, y=0.0, tol=1e-11):
    err = np.max(np.abs(x - y))
    if not err <= tol:
        raise AssertionError(f"absolute error {err} exceeds {tol}")
    return err


def torus(n):
    """Invert the two-step spectrum, omitting both stationary frequencies."""
    L = 2*n
    k = np.arange(L)
    s = np.sin(pi*np.minimum(k, L-k)/L)**2
    minus = np.add.outer(s, s)                  # 1 - theta
    plus = np.roll(minus, (n, n), axis=(0, 1))  # 1 + theta
    denom = minus*plus
    G = np.fft.ifft2(np.divide(1, denom, out=np.zeros_like(denom), where=denom != 0)).real
    minus[0, 0] = np.inf
    K = np.fft.ifft2(1/minus).real
    even = np.add.outer(k, k) % 2 == 0
    err = check(G[even], K[even] - 1/(2*L**2))
    check(G[even].mean())

    def step(f):
        return sum(np.roll(f, d, axis=i) for d, i in product((-1, 1), (0, 1)))/4

    residual = G - step(step(G)) + 2/L**2
    residual[0, 0] -= 1
    check(residual[even])
    # Multiplication by two visits each even-even point four times.
    h = G[::2, ::2] + G[::2, :1] + G[:1, ::2]
    qL = (3 - 2*sqrt(2))**L
    h_err = check(h.mean(), 2/3 + sqrt(2)/L*(1 + qL)/(1 - qL) + 1/(3*L**2))
    return G, h, err, h_err


def folded(n, G, h):
    """Original reversed-exit grid. Repeated moves add at edges and corners."""
    L, N = 2*n, 2*n*n
    sites = np.array(list(product(range(n+1), repeat=2)))
    m = len(sites)
    dest = []
    for x, y in sites:
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            if not (0 <= x+dx <= n and 0 <= y+dy <= n):
                dx, dy = -dx, -dy
            dest.append((x+dx)*(n+1) + y+dy)
    one = sparse.csr_matrix((np.full(4*m, .25), (np.repeat(np.arange(m), 4), dest)),
                            shape=(m, m))
    color = sites.sum(axis=1) % 2
    i, j = np.where(color[:, None] == color)
    rows = i*m + j
    P = sparse.kron(one, one, format="csr")[rows][:, rows]
    hit = i == j
    live = ~hit
    corner = np.flatnonzero((i == 0) & (j == m-1)).item()
    lifts = np.where((sites == 0) | (sites == n), 1, 2).prod(axis=1)
    mu = lifts[i]*lifts[j]/(L**2*N)
    check(mu.sum(), 1)
    check(P.T @ mu, mu)
    check(mu[hit].sum(), (4*n - 2)**2/(L**2*N))

    W = np.zeros(i.size)
    for sign in product((-1, 1), repeat=2):
        W += G[tuple(((sites[j] - sites[i]*sign) % L).T)]
    contacts = hit*4/lifts[i]
    check(mu @ contacts, 4/N)
    drift = check(W - P @ W, contacts - 4/N)
    check(W[corner], 4*G[n, n])
    mean_W = check(mu @ W)
    boundary = h[tuple((sites[i[hit]] % n).T)]
    check(W[hit], G[0, 0] + boundary)

    # Backward equations for every start, including immediate meetings.
    Q, B = P[live][:, live], P[live][:, hit]
    lu = splu(sparse.eye(Q.shape[0], format="csc") - Q.tocsc())
    e = np.zeros(i.size)
    H = np.zeros(i.size)
    H[hit] = boundary
    e[live] = lu.solve(np.ones(Q.shape[0]))
    H[live] = lu.solve(B @ boundary)
    stop = check(e, N/4*(G[0, 0] + H - W))

    # Independently accumulate first arrivals by forward flow from both laws.
    laws = np.column_stack((mu, np.arange(i.size) == corner))
    visits = lu.solve(laws[live], trans="T")
    arrivals = laws[hit] + B.T @ visits
    check(arrivals.sum(axis=0), 1)
    means, first = visits.sum(axis=0), boundary @ arrivals
    check(means, laws.T @ e)
    check(first, laws.T @ H)
    check(means, N/4*(G[0, 0] + first - np.array([0, 4*G[n, n]])))
    check((means[1] - means[0])/n**2 + 2*G[n, n], (first[1] - first[0])/2)
    if n in (1, 2):
        check(means[1], 2 if n == 1 else 736/151)
    print(f"{n:2} {i.size:6} {mu[hit].sum():9.6f} {means[0]:12.8f} {means[1]:12.8f}"
          f" {first[0]:11.8f} {first[1]:11.8f} {mean_W:9.2e} {drift:9.2e} {stop:9.2e}")


def main():
    print("Section 3. All same-color ordered pairs on the folded grid, including time-zero hits.")
    print("M = mean time, F = mean h at first contact. mu = stationary, c = opposite corners.")
    print("Drift and stop are max absolute residuals over point starts, including the diagonal.")
    print(" n  pairs   mu(t=0)        M(mu)         M(c)       F(mu)        F(c)   |mu W|     drift      stop")
    for n in range(1, 9):
        G, h, _, _ = torus(n)
        folded(n, G, h)

    c0 = 2/pi*(np.euler_gamma + log(4*sqrt(2*pi)/gamma(.25)**2))
    ca = -log(2)/pi
    print(f"\nL = 2n. A = G(0) - 2 log(L)/pi, A0 = {c0:.12f}, B0 = -log(2)/pi = {ca:.12f}.")
    print("K err compares G with K - 1/(2L^2) on the even subgroup. For q = 3 - 2 sqrt(2),")
    print("h err compares the Section 4 mean with 2/3 + sqrt(2)/L (1+q^L)/(1-q^L) + 1/(3L^2).")
    print("  n              A   L^2(A-A0)         G(n,n)   G(n,n)-B0     mean(h)     h err     K err")
    for n in (1, 2, 4, 8, 16, 32, 64, 128, 256, 512):
        G, h, err, h_err = torus(n)
        A = G[0, 0] - 2*log(2*n)/pi
        print(f"{n:3} {A:14.11f} {(2*n)**2*(A-c0):11.7f} {G[n,n]:14.11f}"
              f" {G[n,n]-ca:+11.3e} {h.mean():11.8f} {h_err:9.2e} {err:9.2e}")
    print("PASS. Finite identities checked to absolute tolerance 1e-11 in double precision.")
    print("The samples of the two limiting constants do not prove asymptotic bounds.")


if __name__ == "__main__":
    main()
