"""Exact constant checks for the two families of nested level sets."""
from fractions import Fraction as Q

def log_bounds(x):
    assert x >= 1
    z = (x-1)/(x+1)
    low = sum(2*z**(2*i+1)/(2*i+1) for i in range(32))
    return low, low + 2*z**65/(65*(1-z*z))

K = 2**14
c, m, A, theta = map(Q, ("1.3864","0.37501","1.779","0.74657"))
assert Q(3,8)+Q(1,8*K) < m
log2 = log_bounds(Q(2))[1]
assert 2*log2+Q(1,K) < c
print("upper bound for required cap", float(2*log2+Q(1,K)))
for i in range(1,K+1):
    width = Q(1,K+i-1)
    assert Q(1,2*K)+Q(K-i+1,2*K)*width == width
for t,price in [(theta,m),(1-theta,m+c)]:
    gap = A*log_bounds(1/t)[0]-2*price*log2
    print("height share and strict margin",float(t),float(gap))
    assert gap > Q(1,20000)
