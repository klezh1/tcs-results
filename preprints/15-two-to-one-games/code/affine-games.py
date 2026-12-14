"""Exact finite checks for triangle, shared-increment and Fourier identities.

Run with Python 3.10+ and no packages. No test stands in for the proof.
"""
from fractions import Fraction as F
from itertools import product
from random import Random
from functools import reduce
from operator import xor

rng = Random(20261213)


def bit(a, b):
    return (a & b).bit_count() & 1


def sign(a, b):
    return 1 - 2 * bit(a, b)


def walsh(values):
    return [F(sum(v * sign(i, j) for i, v in enumerate(values)), len(values))
            for j in range(len(values))]


def characters(n, c, d):
    return [(x, y) for x in range(n) if not bit(x, c) and bit(x, d)
            for y in range(n) if bit(y, c) and not bit(y, d)]


def triangle(n=8):
    checks = 0
    for c, d in product(range(1, n), repeat=2):
        if c == d:
            continue
        b = c ^ d
        chars = characters(n, c, d)
        for p, q, r in product(range(n), repeat=3):
            s = sum(sign(x, p) * sign(y, q) * sign(x ^ y, r) for x, y in chars)
            e, f, g = {p, p ^ c}, {q, q ^ d}, {r, r ^ b}
            target = (1 if e & f & g else
                      -1 if (e & f and e & g and f & g) else 0)
            assert s == target * len(chars)
            checks += 1
    print("all character and line signs", checks)


def trace(n=16, sample=5, repetitions=30):
    # Integer edge multiplicities represent probabilities divided by sample.
    for trial in range(repetitions):
        mats = []
        edges = []
        for _ in range(3):
            mat = [[0]*n for _ in range(n)]
            family = [[] for _ in range(n)]
            for a in range(1, n):
                for _ in range(sample):
                    x = rng.randrange(n)
                    y = a ^ x
                    mat[x][y] += 1
                    mat[y][x] += 1
                    family[a].append({x, y})
            mats.append(mat)
            edges.append(family)
        triangle_count = sum(1 for c in range(1, n) for d in range(1, n)
                             for e in edges[0][c] for f in edges[1][d]
                             for g in edges[2][c ^ d]
                             if (e & f and e & g and f & g and not (e & f & g)))
        a, b, c = mats
        value = sum(a[i][j]*b[j][k]*c[k][i]
                    for i, j, k in product(range(n), repeat=3))
        assert triangle_count == value
        assert value**2 <= (2 * (n-1))**3 * sample**6
    print("weighted trace including orientation", repetitions)


def folded_large_table(n=8, k=3, repetitions=20):
    for _ in range(repetitions):
        m = 4
        pi = [rng.randrange(2) for _ in range(3)]
        pull = [sum((1 << i) * bit(y, 1 << pi[i]) for i in range(3))
                for y in range(m)]
        odd = [reduce(xor, ((s >> i & 1) << pi[i] for i in range(3)))
               for s in range(n)]
        def fold(d):
            a = [rng.choice([-1, 1]) for _ in range(d//2)]
            return a + [-v for v in reversed(a)]
        a, b = fold(n), fold(m)
        fa, fb = walsh(a), walsh(b)
        p = F(1, (1 + _ % 2) * k**2)
        expected = sum(fa[s]**2 * fb[odd[s]] * (1 - 2*p)**s.bit_count()
                       for s in range(n))
        observed = sum(a[x]*b[y]*a[x ^ pull[y] ^ e] * p**e.bit_count()
                       * (1-p)**(3-e.bit_count())
                       for x in range(n) for y in range(m) for e in range(n)) / (n*m)
        assert observed == expected
        assert all((not fa[s]) or (s.bit_count() & 1 and odd[s].bit_count() & 1)
                   for s in range(n))
    print("folded test including repeated projections", repetitions)


def check_shared(n=4, hsize=2, large_alphabet_bruteforce=False):
    # Columns are K-elements, H points are bitmasks of columns. The right
    # stores one arbitrary lift per projected input for every b. n=4, hsize=2
    # exhausts every f, every b, all M, and all public directions.
    dimension = hsize.bit_length() - 1
    masks = range(hsize)
    columns = list(product(range(n), repeat=dimension))
    def shift(M, a, v):
        return tuple(z ^ (a if (v >> i) & 1 else 0) for i, z in enumerate(M))
    def project(M, b):
        return tuple(min(z, z ^ b) for z in M)
    def evaluate(M, w):
        return reduce(xor, (z for i,z in enumerate(M) if w >> i & 1), 0)
    def scalar_trial(f):
        w = rng.randrange(hsize)
        g = {(b, project(M,b)):rng.randrange(n)
             for b in range(1,n) for M in columns}
        if rng.randrange(5) == 0:
            g = {(b, project(M,b)): f[M] ^ evaluate(M,w)
                 for b in range(1,n) for M in columns}
        def reply(M,b):
            return g[b,project(M,b)] ^ evaluate(M,w)
        def success(M,b):
            return f[M] ^ reply(M,b) in (0,b)
        baseline = sum(success(M,b) for M in columns for b in range(1,n))
        s = F(baseline, len(columns)*(n-1))
        pair_count, quad_count, concurrent_count = 0,0,0
        for M in columns:
            for b in range(1,n):
                for h in masks:
                    z = shift(M,b,h)
                    pair = success(M,b) and success(z,b) and f[M] == f[z]
                    pair_count += int(pair)
                    for c in range(n):
                        d = c ^ b
                        p, q = shift(M,c,h), shift(M,d,h)
                        quad = (pair and success(p,b) and success(q,b)
                                and f[p] == f[q] == f[M])
                        quad_count += int(quad)
                        if not (c and d):
                            continue
                        valid = ({f[p], f[p] ^ c} & {f[q], f[q] ^ d}
                                 & {reply(M,b), reply(M,b) ^ b})
                        assert not quad or valid
                        concurrent_count += int(bool(valid))
        norm = len(columns)*(n-1)*hsize
        assert F(pair_count,norm) >= s**2/2
        assert F(quad_count,norm*n) >= s**6/16
        assert F(concurrent_count,norm*n) >= s**6/16-F(2,n)
        # Compare the raw average conditional on M0 and V to scalar Fourier.
        for _ in range(4):
            c,d = rng.sample(range(1,n),2)
            b = c ^ d
            xi,eta = rng.choice(characters(n,c,d))
            om = xi ^ eta
            M0 = rng.choice(columns)  # any affine translate works
            V = rng.randrange(hsize)
            phi = [sign(xi,f[shift(shift(M0,c,V),b,z)]) for z in masks]
            psi = [sign(eta,f[shift(shift(M0,d,V),b,x)]) for x in masks]
            gamma = [sign(om,g[b,project(shift(M0,d,v),b)]) for v in masks]
            f1,f2,f3 = walsh(phi),walsh(psi),walsh(gamma)
            predicted = sign(om,evaluate(M0,w))*sum(f1[l]*f2[l]*f3[l ^ w] for l in masks)
            for x,z in product(masks,repeat=2):
                M = shift(shift(M0,c,x),d,z)
                h = x ^ z ^ V
                raw = (sign(xi,f[shift(M,c,h)]) * sign(eta,f[shift(M,d,h)])
                       * sign(om,reply(M,b)))
                assert raw == (phi[z]*psi[x]*gamma[x^z]*sign(x^z,w)
                               * sign(om,evaluate(M0,w)))
            averaged = sum(phi[z]*psi[x]*gamma[x^z]*sign(x^z,w)
                           *sign(om,evaluate(M0,w)) for x,z in product(masks,repeat=2))
            assert predicted == F(averaged,hsize**2)
    if large_alphabet_bruteforce:
        tables = ([rng.randrange(n) for _ in columns] for _ in range(10))
    else:
        tables = product(range(n),repeat=len(columns))
    count = 0
    for values in tables:
        scalar_trial(dict(zip(columns,values)))
        count += 1
    print("all shared-increment identities at", n,hsize,"tables",count)


def fourth_power():
    # An arbitrary folded function with H_U=F_2^3, one equation. Verify the
    # shared-mask extension and independently the common-row likelihood law.
    n = 8
    B = 7
    for trial in range(100):
        a = [rng.choice([-1,1]) for _ in range(n//2)]
        f = a + a[::-1]
        x = walsh(f)
        assert all(not u or bit(l,B) == 0 for l,u in enumerate(x))
        cutoff = rng.choice([F(1,4),F(3,4),F(1)])
        p = [sum(sign(l,z)*u for l,u in enumerate(x) if abs(u) >= cutoff)
             for z in range(n)]
        residual = [f[z]-p[z] for z in range(n)]
        for slots in (range(n),[0,1],[0,2],[0,4]):
            av = sum(residual[x]*residual[y]*residual[z]*residual[x^y^z]
                     for x,y,z in product(slots,repeat=3))
            energy = sum(v**4 for v in walsh([residual[z] for z in slots]))
            assert energy == F(av,len(slots)**3)
            if len(slots)==n:
                assert energy <= cutoff**2
    # Verify squared density exactly when one random triple is exposed.
    for r in range(1,6):
        base = 2**(3*r)
        values = []
        for rows in product(range(n),repeat=r):
            single = sum(all(x in (0,j) for x in rows) for j in (1,2,4))
            values.append(F(2**(2*r)*single,3))
        assert sum(values) == base
        assert sum(x*x for x in values) == base*F(2**(2*r)+2**(r+1),3)
    print("folding, fourth-power energy, exact mask second moments", 100,5)



def affine_masked(repetitions=192):
    # Check the stronger formulation where the test masks AFTER projection.
    # c=1, d=2, b=3; L={0,4}; p_b clears bit 0.
    n,c,d,b=8,1,2,3
    def proj(t):
        return t ^ (b if t&1 else 0)
    def shifted(M, direction, X):
        return tuple(z ^ (direction if bit(X,1<<i) else 0)
                     for i,z in enumerate(M))
    def paired(M, X):
        return reduce(xor, (z for i,z in enumerate(M) if bit(X,1<<i)), 0)
    for v in (1,2,3):
        count_possible, count_clean = 0,0
        for M0 in product([0,4],repeat=2):
            for T in range(4):
                mask = M0 in ((0,0),tuple(4*bit(v,1<<i) for i in range(2))) and T in (0,v)
                count_possible += int(mask)
                count_clean += int(mask and M0==(0,0))
        assert F(count_possible,16) == F(2,n)
        assert F(count_clean,16) == F(8,n*n)
    checks, masked_groups, nonzero = 0,0,0
    for iteration in range(repetitions):
        k = 1+iteration%2
        N = 1 << (2*k)
        xi,eta=rng.choice(characters(n,c,d))
        omega=xi ^ eta
        M0=tuple(rng.choice([0,4]) for _ in range(2*k))
        if iteration % 4 <= 1:
            M0=(0,)*(2*k)
        V=rng.randrange(N)
        rhs=[rng.randrange(2) for _ in range(k)]
        slots=[rng.randrange(1,4) for _ in range(k)]
        kappa=[int(v==3)*r for v,r in zip(slots,rhs)]
        def table(M):
            if M not in f: f[M]=rng.randrange(n)
            return f[M]
        def bob(observation):
            if observation not in g: g[observation]=proj(rng.randrange(n))
            return g[observation]
        f,g={},{}
        alpha=walsh([sign(xi,table(shifted(shifted(M0,c,V),b,z)))
                     for z in range(N)])
        beta=walsh([sign(eta,table(shifted(shifted(M0,d,V),b,x)))
                    for x in range(N)])
        groups={}
        for T in range(N):
            masks=[]
            flattened=[]
            u0=T
            for i,v in enumerate(slots):
                t=(T >> (2*i)) & 3
                m=M0[2*i:2*i+2]
                direction=tuple(4*bit(v,1<<j) for j in range(2))
                if m in ((0,0),direction) and t in (0,v):
                    masks.append(i)
                    u0 &= ~(3 << (2*i))
                    flattened.append(('id',int(m!= (0,0))*4))
                else:
                    flattened.append(('eq',tuple(z ^ (d*bit(t,1<<j)) for j,z in enumerate(m))))
            groups.setdefault((tuple(masks),tuple(flattened),u0),[]).append(T)
        for (masks,observations,T0),ts in groups.items():
            assert len(ts)==2**len(masks)
            gamma_values=[]
            raw=0
            for t in range(len(ts)):
                T=T0
                answer_key=list(observations)
                offset=0
                for j,i in enumerate(masks):
                    v=slots[i]
                    if bit(t,1<<j):
                        T |= v << (2*i)
                    coeff=observations[i][1] ^ (d*bit(t,1<<j))
                    answer_key[i]=('id',coeff)
                    if kappa[i]:
                        offset ^= coeff
                assert T in ts
                # Only unmasked records include the candidate index.
                question=tuple((key,slots[i]) if key[0]=='eq' else key for i,key in enumerate(answer_key))
                answer=bob(question)
                gamma_values.append(sign(omega,answer))
                for x in range(N):
                    M=shifted(shifted(M0,c,x),d,x^T)
                    h=T ^ V
                    p=table(shifted(M,c,h))
                    q=table(shifted(M,d,h))
                    raw+=sign(xi,p)*sign(eta,q)*sign(omega,answer ^ offset)
                    projected=tuple(map(proj,M))
                    assert projected==tuple(map(proj,shifted(M,b,h)))
                    for i,(kind,z) in enumerate(answer_key):
                        data=tuple(z*bit(slots[i],1<<j) for j in range(2)) if kind=='id' else z
                        assert data == projected[2*i:2*i+2]
                    r=rng.randrange(N)
                    direct=0
                    for i,(kind,z) in enumerate(answer_key):
                        bits=(r>>(2*i))&3
                        if kind=='id':
                            if bit(bits,slots[i]) ^ kappa[i]:
                                direct ^= z
                        else:
                            direct ^= paired(z,bits)
                    assert direct == (proj(paired(M,r)) ^ offset)
            gamma=walsh(gamma_values)
            assert sum(x**2 for x in gamma)==1
            phase0=reduce(xor,(observations[i][1] for i in masks if kappa[i]),0)
            predicted=F(0)
            decoded=F(0)
            for lam in range(N):
                idx=sum((bit(lam,slots[i]<<(2*i)) ^ kappa[i]) << j
                        for j,i in enumerate(masks))
                signum=sign(omega,phase0)*sign(lam,T0)
                predicted += signum*alpha[lam]*beta[lam]*gamma[idx]
                decoded += alpha[lam]**2 * gamma[idx]**2
            assert predicted == F(raw,N*len(ts))
            assert predicted**2 <= decoded
            checks+=1
            masked_groups+=bool(masks)
            nonzero+=bool(predicted and masks)
    print("conditional affine mask identities", checks, "with masks", masked_groups,
          "nonzero conditioned sign with masks", nonzero)



def simple_graph():
    # Two repeated occurrences of (x_a+x_b+x_c=1) with distinct IDs.
    # k=2, |K|=4, truthful global assignment (1,0,0).
    edges=set()
    lifted={}
    assigned={}
    for U in product(range(2),repeat=2):
        for M in product(range(4),repeat=4):
            alice=M[0]^M[2]
            left=U,M
            old=len(edges)
            for b in (1,2,3):
                def proj(x): return min(x,x^b)
                for ids in product((1,2,3),repeat=2):
                    records=[]
                    shift=0
                    value=0
                    for i,j in enumerate(ids):
                        cols=tuple(map(proj,M[2*i:2*i+2]))
                        z=cols[0] if j & 1 else cols[1]
                        if cols==tuple(z*bit(j,1<<r) for r in range(2)):
                            # Variable name is disjoint from the occurrence ID.
                            records.append(('var',('a','b','c')[j-1],z))
                            if j==3: shift ^= z
                            if j==1: value ^= z
                        else:
                            records.append(('full',U[i],j,cols))
                            value ^= cols[0]
                    right=b,tuple(records)
                    edge=left,right
                    assert edge not in edges
                    edges.add(edge)
                    assert value==proj(alice)^shift
                    assert assigned.setdefault(right,value)==value
                    translated=alice ^ shift
                    assert proj(translated)==value
                    table=lifted.setdefault(right, {})
                    table[translated]=table.get(translated,0)+1
            assert len(edges)-old==27
    assert all(len(t)<=2 for t in lifted.values())
    kept=sum(max(t.values()) for t in lifted.values())
    assert kept*2>=len(edges)
    print('simple graph and majority translation lift',len(edges), 'edges, kept',kept)


if __name__ == '__main__':
    triangle()
    trace()
    folded_large_table()
    check_shared()
    check_shared(n=8,hsize=4,large_alphabet_bruteforce=True)
    fourth_power()
    affine_masked()
    simple_graph()
