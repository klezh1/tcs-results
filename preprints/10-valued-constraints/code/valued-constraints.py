"""Independent exact-certificate audit for the manuscript's three sharp grids.

Run with Python 3, numpy and scipy. HiGHS finds floating primal and dual basic-LP
solutions, then every equality, dual inequality and primal-dual gap is checked
using fractions over the *original occurrence variables*. Also checks that the
specified majority preserves every unary pricing of every binary relation used.
"""
import itertools as it
from fractions import Fraction as Q
from functools import lru_cache
from math import prod
import scipy.optimize as opt
from scipy.sparse import coo_matrix
import numpy as np

def extension(b, extra, old):
    def m(x,y,z):
        t = x,y,z
        a = tuple(max(0,u-b+1) for u in t)
        if a == (0,0,0):
            return old(x,y,z)
        return next((u for u,v in zip(t,a) if a.count(v)>=2),x)
    return m

def lifted(E, d, e):
    return [(u,v,frozenset(set(A)|{(a,a) for a in range(d,e)})) for u,v,A in E]

def check_majority(d,E,m):
    D=range(d)
    for t in it.product(D,repeat=3):
        x=m(*t)
        assert x in t and all(x==a for a in t if t.count(a)>=2)
    # Tight-price characterization: write z_x = q_x, z_y = -q_y.
    # All minima at value 0 impose z_x >= z_y on every allowed edge.
    # Three prescribed minima impose also the reverse inequalities on them.
    # An output edge is necessarily tight iff the reverse is implied by reachability.
    tested=0
    for A in set(R for _,_,R in E):
        N=[set() for _ in range(d)]
        for u,v in A:
            N[u].add(v)
        for rows in it.product(A,repeat=3):
            if len(set(rows))<3: continue
            a,b=map(lambda c:m(*c),zip(*rows))
            assert (a,b) in A
            if (a,b) in rows: continue
            reachable={b}
            for _ in range(3):
                for x,y in rows:
                    if y in reachable: reachable.update(N[x])
            assert any(x==a and y in reachable for x,y in rows), (rows,a,b)
            tested+=1
    return tested

def exact_LP(d,n,E,c):
    # min cx subject to Ax=b, x>=0. No Hall compression or integrality assumption.
    C=list(c)
    terms=[]
    rhs=[]
    for v in range(n):
        terms.append({v*d+a:1 for a in range(d)})
        rhs.append(1)
    for u,v,R in E:
        rows=({u*d+a:-1} for a in range(d))
        s,t=list(rows),[{v*d+a:-1} for a in range(d)]
        for a,b in sorted(R):
            t[b][len(C)]=s[a][len(C)]=1
            C.append(0)
        terms.extend(s+t)
        rhs.extend([0]*(2*d))
    J=[(i,j,c) for i,row in enumerate(terms) for j,c in row.items()]
    i,j,f=zip(*J)
    A=coo_matrix((f,(i,j)),shape=(len(rhs),len(C)))
    sol=opt.linprog(C,A_eq=A,b_eq=rhs,bounds=(0,None),method='highs')
    assert sol.success, sol.message
    fr=lambda x:Q(float(x)).limit_denominator(10**5)
    x=list(map(fr,sol.x))
    y=list(map(fr,sol.eqlin.marginals))
    assert min(x)>=0
    K=[Q(0)]*len(C)
    for i,row in enumerate(terms):
        assert sum(x[j]*v for j,v in row.items())==rhs[i]
        for j,v in row.items(): K[j]+=y[i]*v
    assert all(K[j]<=C[j] for j in range(len(C)))
    l=sum(v*u for v,u in zip(C,x))
    assert l==sum(u*v for u,v in zip(rhs,y))
    return l

def cycle_instance(p,a,kind):
    n=d=1
    E=[]
    m=lambda x,y,z:0
    for _ in range(a):
        e=d+p-1
        E=lifted(E,d,e)
        m=extension(d,p-1,m)
        block=lambda x:max(0,x-d+1)
        eq=frozenset((x,y) for x,y in it.product(range(e),repeat=2) if block(x)==block(y))
        if kind=='binary':
            other=frozenset((x,y) for x,y in it.product(range(e),repeat=2) if block(x) or block(y))
        else:
            other=frozenset((x,y) for x,y in it.product(range(e),repeat=2) if (block(x)-block(y))%p==1)
        E.extend((n,v,eq) for v in range(n))
        E.append((n,0,other))
        n+=1
        d=e
    if kind=='fallback':
        E=lifted(E,d,d+1)
        m=extension(d,1,m)
        d+=1
    c=[int((x==0)==(kind=='cycle')) for x in range(d)]+[0]*(d*(n-1))
    expected=Q(1,p**a) if kind=='cycle' else 1-Q(1,p**a)
    return d,n,E,m,c,expected

def triangle_instance(d):
    n=1
    E=[]
    m=lambda x,y,z:0
    for i in range(1,d):
        m=extension(i,1,m)
        T=lifted(E,i,i+1)
        E=[(v+k*n,w+k*n,A) for v,w,A in T for k in range(3)]
        R=frozenset(set(it.product(range(i+1),repeat=2))-{(i,i)})
        E.extend((a*n,b*n,R) for a,b in it.combinations(range(3),2))
        n*=3
    return d,n,E,m,([1]+[0]*(d-1))*n,Q(3,2)**(d-1)

def main():
    cases=[(kind,cycle_instance(p,a,kind))
           for p in (2,3,5) for a in range(1,5)
           for kind in ('cycle','fallback','binary')
           if (kind!='binary' or p==2) and 2+a*(p-1)<=10]
    cases.extend(('triangle',triangle_instance(d)) for d in range(2,7))
    for kind,(d,n,E,m,c,expected) in cases:
        checks=check_majority(d,E,m)
        value=exact_LP(d,n,E,c)
        assert value==expected,(value,expected)
        print(f'{kind:9} d={d:2} n={n:3} L={str(value):7} nontrivial_maj_checks={checks}')
    print('All checks passed.',len(cases),'exact primal-dual certificates.')

if __name__=='__main__': main()
