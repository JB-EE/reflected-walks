#!/usr/bin/env python3
"""Independent small-grid replay for first contact and Meeting.Six.jointAt.

Run with Python 3, NumPy and SciPy. The reflected grid uses explicit
direction pairs. The torus uses two periodic adjacency matrices and a
Kronecker product. Only the contact test and output labels fold the torus.
"""
import os
from fractions import Fraction
from itertools import product
from math import floor, log, pi

if __name__ == "__main__":
    for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
        os.environ[key] = "1"

import numpy as np
from scipy import sparse
from scipy.sparse.linalg import splu


def reflected(n):
    """Integer live and first-hit transitions, with rows indexed by origin."""
    m = n + 1
    sites = list(product(range(m), repeat=2))
    live = [(a, b) for a, b in product(sites, repeat=2)
            if a != b and (sum(a) - sum(b)) % 2 == 0]
    index = {ab: i for i, ab in enumerate(live)}
    steps = [(1, 0), (-1, 0), (0, 1), (0, -1)]

    def move(p, d):
        q = tuple(u + v for u, v in zip(p, d))
        if all(0 <= u <= n for u in q):
            return q
        return tuple(u - v for u, v in zip(p, d))

    jumps = {a: [move(a, d) for d in steps] for a in sites}
    rows, cols = [], []
    for i, (a, b) in enumerate(live):
        for x, y in product(jumps[a], jumps[b]):
            rows.append(i)
            cols.append(index[x, y] if x != y else len(live) + m*x[0] + x[1])
    mat = sparse.csr_matrix((np.ones(len(rows), dtype=np.int64), (rows, cols)),
                            shape=(len(live), len(live) + m*m))
    # The reversible one-site weight counts grid preimages. Conditioning on
    # equal colors retains the diagonal, including meetings at time zero.
    weights = {p: 2**sum(0 < u < n for u in p) for p in sites}
    start = np.array([weights[a]*weights[b] for a, b in live], np.int64)
    now = np.array([weights[p]**2 for p in sites], np.int64)
    origin = index[(0, 0), (n, n)]
    return mat[:, :len(live)], mat[:, len(live):], start, now, origin, index


def unfolded(n, index):
    """Independent periodic walk on ordered pairs, killed on projected equality."""
    side = 2*n
    s = np.arange(side)
    cycle = sparse.csr_matrix((np.ones(2*side, dtype=np.int64),
                               (np.tile(s, 2), np.r_[(s+1) % side, (s-1) % side])))
    unit = sparse.eye(side, dtype=np.int64, format="csr")
    single = sparse.kron(cycle, unit, format="csr") + sparse.kron(unit, cycle, format="csr")
    both = sparse.kron(single, single, format="csr")
    x, y = np.divmod(np.arange(side*side), side)
    folded = np.minimum(x, side-x)*(n+1) + np.minimum(y, side-y)
    a, b = np.divmod(np.arange(both.shape[0]), side*side)
    same = (x[a] + y[a] - x[b] - y[b]) % 2 == 0
    contact = folded[a] == folded[b]
    live = np.flatnonzero(same & ~contact)
    hit = np.flatnonzero(contact)
    loc = folded[a[hit]]
    # Sparse projection maps retain integer counts even when many lifts meet.
    sites = (n+1)**2
    labels = sparse.csr_matrix((np.ones(len(hit), np.int64), (np.arange(len(hit)), loc)),
                               shape=(len(hit), sites))
    lookup = np.full((sites, sites), -1, dtype=int)
    for ((u, v), (r, t)), i in index.items():
        lookup[(n+1)*u + v, (n+1)*r + t] = i
    image = lookup[folded[a[live]], folded[b[live]]]
    projection = sparse.csr_matrix((np.ones(len(live), np.int64),
                                    (image, np.arange(len(live)))),
                                   shape=(len(index), len(live)))
    q = both[live][:, live]
    r = both[live][:, hit] @ labels
    origin = np.flatnonzero(live == n*side + n).item()
    return q, r, np.ones(len(live), np.int64), np.bincount(loc, minlength=sites), origin, projection


def point(size, i):
    v = np.zeros(size, np.int64)
    v[i] = 1
    return v


def verify_rows(q, r):
    counts = np.asarray(q.sum(axis=1) + r.sum(axis=1)).ravel()
    np.testing.assert_array_equal(counts, 16)


def exact(n):
    q, r, grid_start, grid_now, i, index = reflected(n)
    p, h, tor_start, tor_now, j, lift = unfolded(n, index)
    verify_rows(q, r)
    verify_rows(p, h)
    for law in ("corner", "stationary"):
        if law == "corner":
            g, z = point(q.shape[0], i), point(p.shape[0], j)
            a, b = np.zeros_like(grid_now), np.zeros_like(tor_now)
            denominator = 1
        else:
            g, z, a, b = grid_start, tor_start, grid_now, tor_now
            denominator = (2*n)**4 // 2
        if denominator * 16**9 > np.iinfo(np.int64).max:
            raise OverflowError("path count exceeds int64")
        initial = Fraction(int(a.sum()), denominator)
        previous = denominator
        for t in range(10):
            if t:
                a, g = r.T @ g, q.T @ g
                b, z = h.T @ z, p.T @ z
                previous *= 16
            # Compare every site at this first-hit time and every live pair.
            np.testing.assert_array_equal(a, b, err_msg=f"hit n={n} {law} t={t}")
            np.testing.assert_array_equal(g, lift @ z, err_msg=f"live n={n} {law} t={t}")
            np.testing.assert_equal(int(g.sum() + a.sum()), previous)
            previous = int(g.sum())
        print(f"{n:2d}  {law:10s}  {str(initial):>9s}  "
              f"{str(Fraction(int(a.sum()), denominator * 16**9)):>26s}  "
              f"{str(Fraction(previous, denominator * 16**9)):>26s}  PASS")


def direct_tail(p, h, origin, tmax):
    """First-hit vectors at successive times, with an explicit leftover mass."""
    pt = (p.T / 16).tocsr()
    ht = (h.T / 16).tocsr()
    v = point(p.shape[0], origin).astype(float)
    masses = []
    for k in range(1, 10001):
        masses.append(ht @ v)
        v = pt @ v
        left = v.sum()
        if k > tmax and left < 1e-14:
            break
    else:
        raise RuntimeError("direct first-hit sum did not reach the required precision")
    # masses[0] is the hit at tick 1. Index t of this suffix starts at tick t+1.
    suffix = np.cumsum(np.array(masses)[::-1], axis=0)[::-1]
    np.testing.assert_allclose(suffix[0].sum() + left, 1, atol=2e-13, rtol=0)
    return suffix, k, left


def joint(n):
    q, r, _, _, i, index = reflected(n)
    p, h, _, _, j, _ = unfolded(n, index)
    verify_rows(q, r)
    verify_rows(p, h)
    us = (0, 0.5, 1, 2, 3, 4)
    clocks = [floor(u*n*n*log(n)/pi) for u in us]
    suffix, last, left = direct_tail(p, h, j, max(clocks))

    # Solve simultaneously for all folded meeting locations.
    q = q / 16
    op = sparse.eye(q.shape[0], format="csc") - q.tocsc()
    rhs = r.toarray() / 16
    continuation = splu(op).solve(rhs)
    residual = np.max(np.abs(op @ continuation - rhs))
    np.testing.assert_allclose(residual, 0, rtol=0, atol=1e-12)
    np.testing.assert_allclose(continuation.sum(axis=1), 1, rtol=0, atol=1e-12)
    x, y = np.divmod(np.arange((n+1)**2), n+1)
    x, y = x/n, y/n
    # Bounded Lipschitz tests include a signed, nonsymmetric test.
    tests = np.column_stack((np.ones_like(x), x*y, np.abs(x-y), x*y - x/2))
    print(f"n={n}  last hit tick={last}  remaining={left:.3e}  solve residual={residual:.3e}")
    print("   u    t       S(t)           xy          |x-y|       xy-x/2       site L1    test max")
    v = point(q.shape[0], i).astype(float)
    t = 0
    for u, target in zip(us, clocks):
        while t < target:
            v = q.T @ v
            t += 1
        cont = v @ continuation
        direct = suffix[t]
        values = cont @ tests
        site_err = np.linalg.norm(cont-direct, ord=1)
        test_err = np.max(np.abs(values - direct @ tests))
        np.testing.assert_allclose(values[0], v.sum(), rtol=0, atol=1e-12)
        np.testing.assert_allclose([site_err, test_err], 0, rtol=0, atol=1e-12)
        print(f"{u:4.1f} {t:4d}" + "".join(f" {v0:12.9f}" for v0 in values)
              + f"   {site_err:.2e}   {test_err:.2e}")


def main():
    print("Exact paths at every t=0..9, reflected grid versus folded periodic walk")
    print("Each row checks every first-hit location, every live pair and mass balance.")
    print(f"{'n':>2}  {'law':10}  {'P(tau=0)':>9}  {'P(tau=9)':>26}  {'P(tau>9)':>26}")
    for n in range(1, 5):
        exact(n)
    print("\nStrict joint tails at t=floor(u n^2 log(n)/pi), opposite corners")
    print("Folded continuation versus direct torus first hits from t+1 onward.")
    print("Site L1 compares all locations. Test max compares all four displayed tests.")
    print("Remaining is the uncounted survival mass in the direct sum, in float64.")
    for n in (2, 4, 8):
        joint(n)
    print("PASS  Absolute tolerance 1e-12 on each numerical comparison.")


if __name__ == "__main__":
    main()
