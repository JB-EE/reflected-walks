"""Reproduce the finite rotation check exactly with Python's standard library."""
from fractions import Fraction as F


def sums(radius):
    unsigned = signed = diamond = F(0)
    for x in range(radius + 1):
        for y in range(x + 1):
            if x == 0:
                continue
            weight = F(4 if y in (0, x) else 8, x*x + y*y)
            term = (-1)**(x+y) * weight
            unsigned += weight
            signed += term
            if x+y <= radius:
                diamond += term
    return unsigned, signed, diamond


for m in range(1, 30):
    small, a, _ = sums(m)
    large, b, d = sums(2*m)
    assert b+d == small-large, m
    assert abs(2*a - (small-large)) <= F(20, m), m
    if m == 1:
        print("At M=1, A_M =", a, "A_2M =", b, "D_2M =", d, "S_M - S_2M =", small-large)
        assert a+d != small-large
print("PASS. Both signed regions have radius 2M in the exact identity for M=1..29.")
print("The reduced radius M only enters the inequality. These are finite tests.")
