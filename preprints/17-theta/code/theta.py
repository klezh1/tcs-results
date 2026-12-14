"""Exact checks for Recovering a vertex cover from the Lovasz theta bound.

Run with Python 3.10+ and the standard library. The local equalities, two
matrix annihilators, and bounded list of degree windows cover every
parameter. The larger examples are checks on representative instances.
All matrix entries use exact fractions. Modular elimination is used only
to certify linear independence of the chosen event indicators.
"""
from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Use normal Python mode to enable assertion checks.")

E = list(combinations(range(4), 2))
V = []
for node in range(4):
    for a, b in product((-1, 1), repeat=2):
        signs = iter((a, b, a*b*(-1 if node == 0 else 1)))
        V.append([1]+[next(signs) if node in e else 0 for e in E])
n = range(16)
m = range(7)

def dot(x, y):
    return sum(a*b for a, b in zip(x, y))

A = [[dot(x, y) for y in V] for x in V]
edge = [(i, j) for i, j in combinations(n, 2) if A[i][j] == 0]
assert len(edge) == 72
assert all(sum(r[i]*r[j] for r in V) == (8+8*(i == 0))*(i == j)
           for i in m for j in m)
assert set(a for row in A for a in row) == {0, 2, 4}

def elim(rows, nrhs=0):
    """RREF, returning pivot columns and nonzero rows. Require consistency."""
    rows = [list(map(F, row)) for row in rows]
    pivots = []
    for k in range(len(rows[0])-nrhs):
        r = len(pivots)
        hit = next((i for i in range(r, len(rows)) if rows[i][k]), None)
        if hit is None:
            continue
        rows[hit], rows[r] = rows[r], rows[hit]
        val = rows[r][k]
        rows[r] = [x/val for x in rows[r]]
        for j, row in enumerate(rows):
            if j != r and row[k]:
                rows[j] = [x-row[k]*y for x, y in zip(row, rows[r])]
        pivots.append(k)
    assert not any(any(row) for row in rows[len(pivots):])
    return pivots, rows[:len(pivots)]

C = [[V[i][p]*V[j][q]+V[i][q]*V[j][p] for p in m for q in range(p, 7)]
     for i, j in edge]
assert len(elim(C)[0]) == 27
c = [F(A[i][0]-A[i][1], 4) for i in n]
d = [c[i]+2*((i == 0)-(i == 1)) for i in n]
B = [[[4*(c[i]+d[i])*(i == j)-d[i]-d[j] for j in n] for i in n],
     [[4*c[i]*d[i]*(i == j)-d[i]*d[j] for j in n] for i in n]]
M = [[(i == a)*V[b][k]+(i == b)*V[a][k] for a, b in edge]
     + [-sum(H[i][j]*V[j][k] for j in n) for H in B] for i in n for k in m]
piv, R = elim(M, 2)
assert len(piv) == 66
for k, H in enumerate(B):
    for r, row in zip(piv, R):
        i, j = edge[r]
        H[i][j] = H[j][i] = H[i][j]+row[-2+k]
    assert all(not sum(H[i][j]*V[j][k] for j in n) for i in n for k in m)
    assert max(sum(map(abs, row)) for row in H) == (40, 20)[k]
Z0 = [[F(16, 3)*((i == j)-F(1, 16)-F(A[i][j]-1, 8)) for j in n] for i in n]
assert all(Z0[i][j] == (3 if i == j else -1 if A[i][j] else F(1, 3))
           for i in n for j in n)

def annihilates(H, coefficients):
    P = [[0]*16 for i in n]
    for z in coefficients:
        P = [[sum(P[i][k]*H[k][j] for k in n)+z*(i == j)
              for j in n] for i in n]
    return all(x == 0 for row in P for x in row)

assert annihilates(B[0], [1, 0, -448, 0, 40960, 0])
assert annihilates(B[1], [1, -12, -32, 528, -464, -1920, 2304, 0])

def cert(t):
    """Return the local normalized weights, Gram matrix, PSD certificate."""
    assert abs(t) <= F(1, 4)
    a = [1+t*v for v in c]
    w = [(1+t*d[i])/a[i] for i in n]
    X = [[a[i]*a[j]*A[i][j]/(4*(4+2*t*t)) for j in n] for i in n]
    D = [[(Z0[i][j]+t*B[0][i][j]+t*t*B[1][i][j])/(a[i]*a[j])
          for j in n] for i in n]
    assert all(D[i][j] == 4*w[i]*(i == j)-w[i]*w[j]
               for i in n for j in n if A[i][j])
    assert all(dot(D[i], X[j]) == 0 for i in n for j in n)
    assert all(dot(w, X[i]) == 4*X[i][i] for i in n)
    assert dot(w, [X[i][i] for i in n]) == 4
    assert sum(X[i][i] for i in range(4)) == 1
    assert all(X[i][j] >= 0 for i in n for j in n)
    for i in range(4, 16):
        compatible = [j for j in range(4) if A[i][j]]
        i2, = [j for j in range(4*(i//4), 4*(i//4)+4)
               if j != i and all(A[j][k] for k in compatible)]
        assert all(V[i][p]+V[i2][p] == sum(V[j][p] for j in compatible) for p in m)
    return w, X, D


certificate = lru_cache(None)(cert)

def maxdegrees(k):
    # An elementary event is given by type (U, cycle, local) and occupied rows.
    blocks = []
    def event(kind, *rows): return frozenset([(kind, frozenset(rows))])
    def simple(i,j,sign): return (i%4,j,sign)
    def add(mass, position, support, same=None, tag=None):
        blocks.append((mass, position, support, same, tag))
    def copy(i,j,sign,events):
        U,V,R,S,Z = events
        for q in range(16):
            w = 8+(sign == '-') if q == 0 else 3+2*(sign == '+') if q == 1 else 6
            if q in (2,3) and j == 1 and sign == '+': w += 1
            supp = frozenset().union(*(events[t] for t in range(4) if A[q][t]))
            add(w,j,supp,(i,j,sign),q)
        add(24,j,Z,(i,j,sign),16)
    for i in range(4):
        U = event('U',simple(i,1,'+'),simple(i,1,'-'))
        for j in range(1,k+1):
            P,N = simple(i,j,'+'),simple(i,j,'-')
            M = event('V-',P,N)
            O = event('O',P,*([simple(i,j+1,'+'),simple(i,j+1,'-')] if j<k else []))
            R = event('edge',P,simple(i+1,j,'+')) if j==1 else event('R+',P)
            S = event('edge',simple(i-1,j,'+'),P) if j==1 else event('S+',P)
            Z = event('Z+',P)
            copy(i,j,'+',[U,M|O,R,S,Z])
            copy(i,j,'-',[U,M,event('R-',N), event('S-',N),event('Z-',N)])
            add(1,j,M|O|R|S|Z)  # y
            add(2,j,U|R|S|Z)    # y'
            if j==1: add(2,j,U|M|O|S|Z)   # p_i
            if j==k: add(1,j,O)           # terminal
            U = O
    assert len(blocks)==144*k+8 and sum(b[0] for b in blocks)==976*k+20
    def possible(e,f):
        return e==f or (e[1].isdisjoint(f[1]) and not (e[0]==f[0] in ('edge','U')))
    def adjacent(a,b):
        w,j,s,cls,t = a
        w1,j1,s1,cl1,t1 = b
        if cls is not None and cls==cl1:
            return 16 in (t,t1) or A[t][t1]==0
        return not any(possible(e,f) for e in s for f in s1)
    deg = [0]*len(blocks)
    for z,z1 in combinations(range(len(blocks)),2):
        if adjacent(blocks[z],blocks[z1]):
            assert abs(blocks[z][1]-blocks[z1][1])<=2
            deg[z]+=blocks[z1][0]
            deg[z1]+=blocks[z][0]
    peaks = [max(d for d,record in zip(deg,blocks) if record[1]==j) for j in range(1,k+1)]
    roots = max(d for d,record in zip(deg,blocks) if record[1]==1 and record[4]==0 and record[3][2]=='+')
    print('k', k, 'max degree by position', peaks, 'root U+ degree', roots)
    assert max(peaks)<=296 and roots<=261
    return peaks,roots

def rho(b): return (F(6)/(9-b))**2
def mu(b): return ((15-b)/(18-2*b))**2
def a(b): return 4*b/(9-b)
def t(b): return (3-b)/(15-b)
def delta(b): return 8*b*b/(81-b*b)

def rankmod(A, prime=1000003):
    piv = {}
    for row in A:
        row = [(x.numerator * pow(x.denominator, -1, prime)) % prime for x in row]
        for i in range(len(row)):
            if row[i] == 0:
                continue
            if i not in piv:
                d = pow(row[i], -1, prime)
                piv[i] = [(v*d)%prime for v in row]
                break
            row = [(x-y*row[i])%prime for x, y in zip(row, piv[i])]
    return len(piv)

def moments(k, h, degree_table):
    """Check the full weighted Gram witness and its lifted support.

    Equal event vectors may share a row of G. Each weighted vertex is
    still recorded separately. An event split from its available set
    with probability p inherits p times that set's inner products with
    all earlier events and is orthogonal to its siblings.
    """
    b = [None]*k+[F(1)]
    for j in reversed(range(k)):
        b[j] = delta(b[j+1])
    assert F(8, 81)**(2**k-1) <= b[0] <= F(1, 10)**(2**k-1)
    G = [[F(1)]]
    handle = 0
    def append(vals):
        assert len(vals) == len(G)+1 and vals[-1] == vals[0]
        for r, x in zip(G, vals):
            r.append(x)
        G.append(vals)
        return len(G)-1
    def mass(i): return G[i][i]
    def split(positive, negative, masses):
        tvec = [sum(G[x][i] for x in positive)-sum(G[x][i] for x in negative)
                for i in range(len(G))]
        assert sum(masses) == tvec[0] and min(masses) > 0
        return [append([m*z/tvec[0] for z in tvec]+[F(0)]*j+[m])
                for j,m in enumerate(masses)]
    def complement(idx):
        return split([handle], [idx], [1-mass(idx)])[0]
    def active(labels, scale, angle):
        w, X, _ = certificate(angle)
        if labels:
            assert all(G[i][j] == scale*X[a][c] for a,i in enumerate(labels)
                       for c,j in enumerate(labels))
        n0 = len(G)
        ret = labels[:]
        for q in range(len(labels), 16):
            if labels:
                coeff = [X[q][j]/X[j][j] for j in range(4)]
                row = [sum(G[z][i]*w0 for z,w0 in zip(labels, coeff) if w0)
                       for i in range(n0)]
            else:
                row = [G[0][i]*X[q][q] for i in range(n0)]
            row += [scale*X[q][r] for r in range(len(labels), q+1)]
            ret.append(append(row))
        assert all(G[i][j] == scale*X[a][c] for a,i in enumerate(ret)
                   for c,j in enumerate(ret))
        return ret
    def orthogonal(ids):
        assert all(G[x][y] == 0 for x,y in combinations(ids, 2))
    def clique(ids):
        orthogonal(ids)
        assert sum(map(mass, ids)) == 1

    # Weighted vertices store their event or vector index, integer weight, and stage.
    graph = []
    def vertex(idx, weight, stage):
        graph.append((idx,weight,stage))
    roots = split([handle], [], [F(1,4)]*4)
    clique(roots)
    cycle = []
    for i in range(4):
        m0 = mu(b[1])/4
        cycle.append(append([m0]+[m0/2*(j not in (i,(i+1)%4)) for j in range(4)]
                            +[F(0)]*i+[m0]))
    orthogonal(cycle)
    base = roots+cycle
    assert len(base) == 8
    selected = []
    for i, r in enumerate(cycle):
        p = complement(r)
        vertex(p,2,1)
        selected.append(p)
        clique([r,p])
    stages = []
    expected = F(1,4)
    inputs = roots
    for j in range(1, k+1):
        next_inputs = []
        bp = b[j]
        assert a(bp)+a(-bp) == delta(bp)
        for i in range(4):
            U = inputs[i]
            assert mass(U) == expected
            x = mass(U)
            zp = 1-x*(1+rho(bp)+2*mu(bp))
            zm = 1-x*(1+rho(-bp)+2*mu(-bp))
            if j == 1:
                Rp,Sp = cycle[i],cycle[(i-1)%4]
                Vp,Zp = split([handle],[U,Rp,Sp],[rho(bp)*x,zp])
            else:
                Vp,Rp,Sp,Zp = split([handle],[U],
                                      [rho(bp)*x,mu(bp)*x,mu(bp)*x,zp])
                base += [Rp,Sp]
            Vm,O = split([Vp],[],[rho(-bp)*x,(rho(bp)-rho(-bp))*x])
            Rm,Sm,Zm = split([handle],[U,Vm],[mu(-bp)*x,mu(-bp)*x,zm])
            base += [Vm,O,Rm,Sm]
            next_inputs.append(O)
            y,yp = complement(U),complement(Vp)
            for group in ([U,Vp,Rp,Sp,Zp],[U,Vm,Rm,Sm,Zm],[yp,Vm,O],
                          [yp,Vp],[y,U]):
                clique(group)
            stages += [(j,bp,[U,Vp,Rp,Sp],Zp),(j,-bp,[U,Vm,Rm,Sm],Zm)]
            vertex(y,1,j)
            vertex(yp,2,j)
            selected += [y,yp,Zp,Zm]
            if j == k:
                vertex(O,1,j)
        expected *= rho(bp)-rho(-bp)
        inputs = next_inputs
    assert len(base) == 24*k
    assert rankmod([[G[i][j] for j in base] for i in base]) == 24*k
    for j,bs,labels,z in stages:
        chosen = active(labels,1-mass(z),t(bs))
        assert all(G[i][z] == 0 for i in chosen)
        w,_,_ = certificate(t(bs))
        assert 6*w[0] == 8-a(bs) and 6*w[1] == 3+bs
        assert 24*mass(z)+sum(6*c*mass(i) for i,c in zip(chosen,w)) == 24
        weights = [8+(bs<0),3+2*(bs>0)]+[6]*14
        if j == 1 and bs>0:
            weights[2] += 1
            weights[3] += 1
        for v,weight in zip(chosen,weights):
            vertex(v,weight,j)
        vertex(z,24,j)
    # Clause active labels and universally zero literal positions.
    zero = append([F(0)]*(len(G)+1))
    for j in range(h):
        ids = active([],F(1),F(0))
        for v in ids:
            vertex(v,1,None)
        selected += [ids[7],ids[11],ids[15]]
        for i in range(3):
            vertex(zero,4,None)
    assert all(x>=0 for row in G for x in row)
    assert all(G[i][j]>0 for i,j in combinations(selected,2))
    assert sum(w for i,w,j in graph) == 976*k+28*h+20
    T = 204*k+4*h+8+b[0]
    assert sum(w*mass(i) for i,w,j in graph) == T
    assert all(sum(w*G[i][a] for i,w,j in graph) == T*mass(a) for a in range(len(G)))
    assert len(graph) == 144*k+19*h+8
    largest = 0
    maxima = {}
    for i,w,j in graph:
        if j is None: continue
        assert all(G[i][b]>0 for b,W,J in graph if J is not None and abs(j-J)>2)
        degree = sum(W for b,W,J in graph if J is not None and G[i][b]==0)
        maxima[j] = max(maxima.get(j,0), degree)
        largest = max(largest,degree)
    root_degrees = [sum(W for b,W,J in graph if J is not None and G[i][b]==0)
                    for i in roots]
    assert (list(maxima.values()),max(root_degrees)) == degree_table[k-1]
    print('k,h',k,h,'weighted vertices',len(graph),'rank',48*k+6*h,
          'max completed chain degree inside chains',largest,
          'defect denominator bits',b[0].denominator.bit_length())


if __name__ == '__main__':
    for tilt in (F(-1, 4), F(0), F(1, 7), F(1, 5), F(1, 4)):
        certificate(tilt)
    print("72 conflicts, ranks 27 and 66, both annihilators and local certificates passed.")
    windows = [maxdegrees(k) for k in range(1,8)]
    assert [row[0] for row in windows] == [[264], [296,276]] + [
        [296,292]+[276]*(k-3)+[260] for k in range(3,8)]
    for k,h in [(1,1),(2,3),(3,2),(4,1)]:
        moments(k,h,windows)
    print("All checks passed.")
