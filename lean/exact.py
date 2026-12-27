"""Exact check of the uniform mean by two independent finite calculations.

Uses Python's standard library only. A rational linear solve uses the walk,
and arithmetic in Q(sqrt(2)) evaluates the closed form without roundoff.
"""
from fractions import Fraction as F
from itertools import product

STEPS = ((1, 0), (-1, 0), (0, 1), (0, -1))


def walk_mean(n):
    L = 2*n
    cells = [(x, y) for x, y in product(range(L), repeat=2) if (x+y) % 2 == 0]
    N = len(cells)
    ix = {c: k for k, c in enumerate(cells)}
    # Solve (I-R+J/N) G = e_0 - 1/N. R counts all sixteen attempts.
    A = [[F(i == j) + F(1, N) for j in range(N)] + [F(i == 0) - F(1, N)]
         for i in range(N)]
    for row, (x, y) in zip(A, cells):
        for (a, b), (c, d) in product(STEPS, repeat=2):
            row[ix[(x+a+c) % L, (y+b+d) % L]] -= F(1, 16)
    for i in range(N):
        assert A[i][i] != 0
        row = [v / A[i][i] for v in A[i]]
        for j in range(N):
            if i != j and A[j][i]:
                scale = A[j][i]
                A[j] = [v - scale*w for v, w in zip(A[j], row)]
        A[i] = row
    G = {x: row[-1] for x, row in zip(cells, A)}
    assert sum(G.values()) == 0
    return sum(G[2*x % L, 0] + G[0, 2*y % L] + G[2*x % L, 2*y % L]
               for x, y in product(range(L), repeat=2)) / L**2


def formula_mean(n):
    L = 2*n
    a, b = 1, 0  # a + b sqrt(2) = (3 - 2 sqrt(2))^k
    for _ in range(L):
        a, b = 3*a - 4*b, 3*b - 2*a
    # Divide (1+q^L) by (1-q^L) by multiplying by the conjugate.
    den = (1-a)**2 - 2*b*b
    assert 1-a*a+2*b*b == 0 and den != 0
    return F(2, 3) + F(4*b, den*L) + F(1, 3*L*L)


if __name__ == "__main__":
    for n in range(1, 6):
        observed, predicted = walk_mean(n), formula_mean(n)
        assert observed == predicted
        print(f"n={n}, exact mean = {observed}, exact difference = {observed-predicted}")
