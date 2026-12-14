"""Exact interval certificate for the interpolation tables in section 2.

All inequalities compare rational endpoints. The script does not prove the
reductions to these finite inequalities. Use Python 3.9+ without -O.
"""
from fractions import Fraction as F
from functools import cache


class Interval:
    """Directed exact rational intervals for this finite list of forms."""
    def __init__(self, lo, hi=None):
        self.lo = F(lo)
        self.hi = self.lo if hi is None else F(hi)
        assert self.lo <= self.hi
    @staticmethod
    def of(v):
        return v if isinstance(v, Interval) else Interval(v)
    def __add__(a, b):
        b = Interval.of(b)
        return Interval(a.lo+b.lo, a.hi+b.hi)
    __radd__ = __add__
    def __neg__(a):
        return Interval(-a.hi, -a.lo)
    def __sub__(a, b):
        return a + (-b)
    def __rsub__(a, b):
        return -a + b
    def __mul__(a, b):
        b = Interval.of(b)
        p = [u*v for u in (a.lo, a.hi) for v in (b.lo, b.hi)]
        return Interval(min(p), max(p))
    __rmul__ = __mul__
    def inv(a):
        assert a.lo*a.hi>0
        return Interval(1/a.hi, 1/a.lo)
    def __truediv__(a, b):
        return a*Interval.of(b).inv()
    def __rtruediv__(a, b):
        return a.inv()*b
    def __pow__(a, n):
        assert n==2
        return a*a
    def __lt__(a, b):
        return a.hi < Interval.of(b).lo
    def __gt__(a, b):
        return a.lo > Interval.of(b).hi
    def __repr__(a):
        return f'[{float(a.lo):.9f},{float(a.hi):.9f}]'


def shortlog(q):
    assert 1 <= q <= 2
    w=(q-1)/(q+1)
    p=2*sum(w**(2*j+1)/(2*j+1) for j in range(13))
    return Interval(p, p+2*w**27/(27*(1-w*w)))


@cache
def log(q):
    q=F(q)
    assert q>0
    s=0
    while q>2:
        q/=2
        s+=1
    while q<1:
        q*=2
        s-=1
    return shortlog(q)+s*shortlog(F(2))


@cache
def ell(i):
    v=i*i-i+1
    return (log(i)+(v-1)*log(i-1)/2)/v


@cache
def chord(k, i):
    return ell(k)+(i-k)*(ell(k+1)-ell(k))



def q(i):
    x=F(1,i)
    return F(7,25) if i==2 else x*(1-x)


@cache
def g(i):
    z=q(i)
    return ((1-z)/z+log(z))/(1-z)**2/i


def f(i):
    x=F(1,i)
    return x*(1/q(i)-2*i*g(i)*(x-q(i))-g(i))


def h(i):
    return (1-F(1,i))*g(i)


def slope(i,j):
    return (g(i)-g(j))/(F(1,i)-F(1,j))


def P(i,j):
    x,y=F(1,i),F(1,j)
    return ((x-y)*(f(i)-f(j))-(x*x-y*y)*(h(i)-h(j))
            -(x*x/g(i)+y*y/g(j))*(g(i)-g(j))**2/4)


def W(i,j):
    x,y=F(1,i),F(1,j)
    return x*g(i)*(y-x+x*(g(j)-g(i))/(2*g(i)))**2


def B(k,i,j):
    return 2*((chord(k,i)-ell(i))/i+(chord(k,j)-ell(j))/j)


def kmin(i,j):
    return 2*i*j//(i+j)


def E(k,i,j):
    return P(i,j)+B(k,i,j)+(W(i,j)-kappa if i==2<j else 0)


def check():
    assert g(10)>F(93,100) and g(10)>g(11)
    assert slope(9,10)<F(1,8) and g(9)<F(14,15)
    assert g(8)<F(935,1000) and slope(8,9)<F(21,100)
    assert g(7)<F(94,100) and slope(7,8)<F(304,1000)
    assert F(125,100)<g(2)<F(1253,1000)
    assert g(3)<F(11,10) and f(2)>2-g(2)-F(14,100)
    assert 0<kappa<F(3,1000)
    assert chord(2,1)>F(1,1000)
    assert ell(2)+ell(3)>F(68,100) and 2*ell(3)>F(907,1000)
    assert (2*ell(3)-ell(2)-ell(4))/2>F(31,1000)
    assert B(6,7,8)>F(2,1000)
    tau={2:1000,3:400,4:600,5:400,6:100}
    costs={2:(0,1250),3:(320,180),4:(50,30),5:(10,5),6:(2,1)}
    unit=F(1,100000)
    table={2:[5000,1800,5700,9400,11800],3:[1956,502,1964,2807],
           4:[1090,618,1415],5:[627,429],6:[387]}
    special={2:(-1200,None,1250),3:(-484,347,226),4:(-76,75,56),
             5:(-15,24,19),6:(-2,9,8)}
    for i in range(2,7):
        for j in range(i+1,8):
            candidates=[kmin(i,j)]
            if j==i+1:
                a,b=costs[i]
                el,wl,wr=special[i]
                assert E(i,i,j)>el*unit and W(j,i)>wr*unit
                assert i==2 or W(i,j)>wl*unit
                assert i==2 or W(i,j)>a*unit
                assert W(j,i)>b*unit and E(i,i,j)>-(a+b)*unit
                candidates=[i+1]+([i-1] if i>2 else [])
            for k in candidates:
                assert E(k,i,j)>table[i][j-i-1]*unit
                assert E(k,i,j)>tau[i]*unit
                print(f'k={k}, i={i}, j={j}, E={E(k,i,j)}')
        x=F(1,i)
        b8=F([1280,520,220,90,29][i-2],10000)
        G=F([353,200,108,70,51][i-2],1000)
        assert B(kmin(i,8),i,8)>b8
        assert g(i)-F(9,10)<G and 1-g(i)<G
        assert (1+x)*g(i)<1/(1-x)
        K=F(3,10) if i==2 else F(5,9)
        assert (x*x+F(1,64))/F(36,10)<=x*x*K
        if i==2:
            assert x*g(i)*(x-F(1,8))**2>F(87,1000)
        w=F(14,1000) if i==2 else F(0)
        assert b8+w-x*x*(F(9,8)*G+K*G*G)>tau[i]*unit
    for k,(a,b) in costs.items():
        assert k==2 or min(tau[j] for j in range(2,k))>(k-1)*a
        assert {2:2600,3:tau[4],4:tau[5],5:tau[6],6:200}[k]>k*b
    print('All scalar inequalities passed by rational interval arithmetic.')


z2=q(2)
kappa=F(2,3)*(log(z2)+(F(1,4)-z2)/z2-2*g(2)*(F(1,4)-z2)**2-log(F(1,4)))
if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O to enable assertions.')
    check()
