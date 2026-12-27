#!/usr/bin/env python3
"""Finite checks for two synchronous walks on {0,...,n}², with m=n+1.

An attempted exit reverses the chosen step. The walkers begin at opposite
corners and tau is their first common vertex time. S(t) = Pr(tau > t).
Run with Python 3, NumPy and SciPy (>=1.12). No input files are needed.
"""
import os
from fractions import Fraction
from itertools import product
from math import log, pi, sqrt

if __name__ == "__main__":
    for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
        os.environ[key] = "1"

import numpy as np
from scipy import sparse
from scipy.sparse.linalg import cg, eigsh


def neighbors(x, y, n):
    """Keep repeated destinations to count all four equiprobable choices."""
    return ((abs(x - 1), y), (x + 1 if x < n else x - 1, y),
            (x, abs(y - 1)), (x, y + 1 if y < n else y - 1))


def exact_checks(n):
    """Verify a recurrence on every surviving state using integer counts."""
    sites = list(product(range(n + 1), repeat=2))
    jumps = {(a, b): list(product(neighbors(*a, n), neighbors(*b, n)))
             for a, b in product(sites, repeat=2)
             if a != b and (sum(a) - sum(b)) % 2 == 0}
    counts = [dict.fromkeys(jumps, 1)]
    for _ in range(4):
        counts.append({s: sum(counts[-1].get(t, 0) for t in dest)
                       for s, dest in jumps.items()})
    start = ((0, 0), (n, n))
    s = [Fraction(c[start], 16**t) for t, c in enumerate(counts)]
    if n == 1:
        assert all(v == 8 for v in counts[1].values())
        print("m=2: S(t)=2^(-t), lambda=1/2, E[tau]=2")
        return 0.5, 2

    # (16Q)^4 1 = 144(16Q)^2 1 - 320*1 implies the recurrence at every t.
    assert n == 2 and all(counts[4][k] == 144*counts[2][k] - 320
                          for k in jumps)
    assert s[:4] == [1, 1, Fraction(23, 32), Fraction(9, 16)]
    a, b = Fraction(9, 16), Fraction(5, 1024)
    mean = (sum(s[:4]) - a*sum(s[:2])) / (1 - a + b)
    assert mean == Fraction(736, 151)
    # The larger root of z^2 - a*z + b has nonzero weight since S(2)>a.
    print("m=3: S(0..3)=(1,1,23/32,9/16), "
          "S(t+4)=9*S(t+2)/16-5*S(t)/1024")
    print(f"     lambda=sqrt((9+2*sqrt(19))/32), E[tau]={mean}")
    return sqrt((9 + 2*sqrt(19))/32), float(mean)


def finite(n):
    """Return the killed spectral radius, corner mean and two residuals."""
    m = n + 1
    k = m*m
    cols = [u*m + v for x, y in product(range(m), repeat=2)
            for u, v in neighbors(x, y, n)]
    p = sparse.csr_matrix((np.full(4*k, 0.25), (np.repeat(np.arange(k), 4), cols)),
                          shape=(k, k))
    x, y = divmod(np.arange(k), m)
    parity = (x + y) % 2
    keep = (parity[:, None] == parity[None, :])
    np.fill_diagonal(keep, False)
    ids = np.flatnonzero(keep)
    start = np.searchsorted(ids, k - 1)
    assert ids[start] == k - 1
    q = sparse.kron(p, p, format="csr")[ids, :][:, ids]

    # Reversible weights count preimages of each reflected coordinate.
    w = np.full(m, 2.0)
    w[[0, -1]] = 1
    weight = w[x]*w[y]
    d = np.sqrt(weight[ids // k]*weight[ids % k])
    h = sparse.diags(d) @ q @ sparse.diags(1/d)
    assert abs(h - h.T).max() < 1e-14
    vals, vecs = eigsh(h, k=1, which="LA", v0=d.copy(), tol=1e-13)
    lam, v = vals[0], vecs[:, 0]
    op = sparse.eye(len(ids), format="csr") - h
    z, info = cg(op, d, rtol=1e-13, atol=0, maxiter=2000)
    if info != 0:
        raise RuntimeError(f"CG failed for n={n}, info={info}")
    re = np.linalg.norm(h @ v - lam*v)
    rm = np.linalg.norm(op @ z - d)/np.linalg.norm(d)
    assert re < 1e-11 and rm < 1e-10
    return lam, z[start]/d[start], re, rm


if __name__ == "__main__":
    exact = {n: exact_checks(n) for n in (1, 2)}
    print("D = 1/[n^2(1-lambda)] - log(n)/pi, C = E[tau]/n^2 - log(n)/pi")
    print("Residuals: ||Hv-lambda*v||_2 (unit v), ||(I-H)z-d||_2 / ||d||_2")
    print(" n       lambda           E[tau]          D           C         C-D"
          "        eig       mean")
    for n in (1, 2, 4, 8, 12, 16):
        lam, mean, re, rm = finite(n)
        if n in exact:
            np.testing.assert_allclose([lam, mean], exact[n], rtol=1e-12)
        D = 1/(n*n*(1-lam)) - log(n)/pi
        C = mean/(n*n) - log(n)/pi
        print(f"{n:2}  {lam:.12f}  {mean:14.9f}  {D:10.8f}  {C:10.8f}"
              f"  {C-D:10.8f}  {re:9.2e}  {rm:9.2e}")
