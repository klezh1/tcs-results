"""Reproduce the pair and triple rank-gap certificate in monotone-multiway-partition.tex.

Run with python3 verify-mixed.py. Only exact integer and rational operations
are used. The Bernstein check interpolates the transformed polynomial in
the manuscript at t = 0,...,r. This keeps the scalar formulas literal.
"""
from fractions import Fraction as F
from math import comb

D, u = F(".64"), F(".135")
c, Q = (1-u)/(D-u), 12*u*(1-u)
delta, q, v = F(".1845"), F(".648"), F(".733")
alpha = F("1.2131")
eta, a = alpha-1, F(".47")
kappa = q*(v-q)**2/(2*v*delta)
J0 = F("-.09266")
assert c == F(173,101) and Q == F("1.4013")
assert Q/(6*c) == 2*u*(D-u)
assert 0 < u < D < q < v < 1 and 3*c*D**2 > Q
assert 2*D > 3*u and 6*u*(D-u) > u
assert 6*v*(1-v) > q*(v-q)/(v*delta)

# The same logarithm estimate as in the common-support theorem.
x = (1-v)/(1+v)
log_upper = 2*sum(x**(2*j+1)/(2*j+1) for j in range(13))
log_upper += 2*x**27/(27*(1-x*x))
I_upper = q*(2-q/v+log_upper)
J_lower = (q*(alpha-q)/2-eta*I_upper)/delta-kappa
assert J_lower > J0
print("J >", J0)
assert Q/(3*c) < F(".52221")**2 < D**2
B0 = 2*Q*(alpha-F(".52221"))/3-3*eta*(1+c*D**2)


def B(z):
    # These polynomials are checked only on [D,1].
    return Q*(2*alpha/3-z)+c*D**3-3*eta*(1+c*D**2)


def phi(p):
    return 3*p**2-2*p**3


def T0(p):
    return J0+kappa+(q-p)**2/(2*delta)+phi(p)+B0


def T1(z):
    return B(z)-B0+(z-u)**2*(z+2*u)


def T2(z):
    return z**3*(B(z)-B0)+c*(z-u)*(z+2*u)*((D-u)*z**3-(z-u)*D**3)


def quartic(b, s):
    e, j = (6*delta,kappa) if b == q else (6*v*delta/q,F(0))
    return (1+e*s)*(1+B(1)+J0+j-(3-Q)*s+3*s*s-s**3)+3*b*b*s


def cubic(i, z, y):
    # Expand the polynomial valid for p <= D, including at extrapolated y.
    p = a+y
    n, d, ell = z-p, D-p, (D-u)/(z-u)
    if i == 1:
        Y = n**3+3*c*p*(ell*n*n-d*d)
    else:
        Y = c*(ell*n*n*(z+2*p)-d*d*(d+3*p))
    return (z-u)*(T0(p)-B0+B(z)+Y)


def cv(i, z):
    # Even and odd parts of a cubic at 0, +/-1, and +/-2.
    zero, pos, neg, pos2, neg2 = [cubic(i,z,y) for y in (0,1,-1,2,-2)]
    A3 = (pos2-neg2-2*(pos-neg))/12
    A2 = (pos+neg)/2-zero
    A1 = (pos-neg)/2-A3
    C = A2+(D-a)*A3
    return C, 4*C*zero-A1*A1


def bernstein(f, r, lo, hi):
    # Compute coefficients of (1+t)^r f((lo+hi*t)/(1+t)) by Lagrange
    # interpolation at integer t. The final division gives beta_j.
    coeffs = [F(0)]*(r+1)
    for i in range(r+1):
        term = [(1+i)**r*f((lo+hi*i)/(1+i))]
        for j in range(r+1):
            if i != j:
                term = [(s-j*t)/(i-j)
                        for s,t in zip([F(0)]+term,term+[F(0)])]
        coeffs = [s+t for s,t in zip(coeffs,term)]
    return [value/comb(r,j) for j,value in enumerate(coeffs)]


rows = [
    ("T0", T0, 3, [F(0),F(".3857"),q], ".00023"),
    ("T1", T1, 3, [D,F(1)], ".24"),
    ("T2", T2, 5, [D,F(1)], ".005"),
    ("Rq", lambda s: quartic(q,s), 4, [F(0),F(".102"),1-D], ".00036"),
    ("Rv", lambda s: quartic(v,s), 4, [F(0),1-D], ".00050"),
    ("C1", lambda z: cv(1,z)[0], 2, [D,F(1)], "1"),
    ("C2", lambda z: cv(2,z)[0], 1, [D,F(1)], ".50"),
    ("V1", lambda z: cv(1,z)[1], 6, [D,F(".86"),F(1)], ".00064"),
    ("V2", lambda z: cv(2,z)[1], 4, [D,F(".86"),F(1)], ".0036"),
]
for name, f, r, points, bound in rows:
    minima = [min(bernstein(f,r,lo,hi)) for lo,hi in zip(points,points[1:])]
    assert min(minima) > F(bound)
    print(f"{name} minimum = {min(minima)} > {bound}")
print("All 13 interval checks passed.")
