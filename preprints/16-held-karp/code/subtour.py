"""Exact checks for the Held-Karp manuscript. No third-party packages needed."""
from fractions import Fraction as F
from collections import defaultdict
from itertools import combinations, product
from math import lcm


def cuts(n, edges, directed):
    """Run all rooted max flows. Equality of in/out degrees covers complementary cuts."""
    mul=lcm(*(F(w).denominator for w in edges.values()))
    tail=[0]*n
    head=[0]*n
    to=[]
    out=[[] for _ in range(n)]
    cap=[]
    for (u,v),w in edges.items():
        assert 0<=w<=1 and u!=v
        if not w: continue
        w=int(w*mul)
        out[u].append(len(to))
        out[v].append(len(to)+1)
        to.extend([v,u])
        cap.extend([w,0 if directed else w])
        tail[u]+=w
        head[v]+=w
    bound=mul if directed else 2*mul
    if directed: assert all(x==y==bound for x,y in zip(tail,head))
    else: assert all(x+y==bound for x,y in zip(tail,head))
    augmentations=0
    for sink in range(1,n):
        f=0
        res=cap.copy()
        while f<bound:
            prev=[-1]*n
            prev[0]=-2
            q=[0]
            for u in q:
                for i in out[u]:
                    v=to[i]
                    if res[i] and prev[v]==-1:
                        q.append(v)
                        prev[v]=i
                if prev[sink]!=-1: break
            assert prev[sink]>=0,(n,sink,f,bound,q)
            t=sink
            inc=bound
            while t:
                i=prev[t]; inc=min(inc,res[i]); t=to[i^1]
            t=sink
            while t:
                i=prev[t]; res[i]-=inc; res[i^1]+=inc; t=to[i^1]
            f+=inc
            augmentations+=1
        assert f==bound
    return n-1,augmentations


def rank(rows):
    pivots={}
    for row in rows:
        r={j:F(1) for j in row}
        while r:
            k=min(r)
            if k not in pivots:
                pivots[k]={j:v/r[k] for j,v in r.items()}
                break
            a=r[k]
            for j,v in pivots[k].items():
                t=r.get(j,0)-a*v
                if t: r[j]=t
                elif j in r: del r[j]
    return len(pivots)


def test_exchanges(n,G):
    """Enumerate every cut of a small witness, then test both exchange statements."""
    D=lcm(*(w.denominator for w in G.values()))
    edges=[(u,v,int(D*w)) for (u,v),w in G.items()]
    tight=[]
    for S in range(1,1<<(n-1)):
        cap=sum(w for u,v,w in edges if ((S>>u)^(S>>v))&1)
        assert cap>=2*D
        if cap==2*D: tight.append(S)
    def ok(u,v,b,c):
        for S in tight:
            edge=lambda u,v: ((S>>u)^(S>>v))&1
            if edge(u,v)+edge(b,c)>edge(u,b)+edge(v,c):
                return False
        return True
    tested=[0,0]
    for (u,v,_),(b,c,_) in combinations(edges,2):
        if len({u,v,b,c})<4: continue
        assert ok(u,v,b,c) or ok(u,v,c,b)
        tested[0]+=1
    for u,v,_ in edges+[(v,u,w) for u,v,w in edges]:
        for b in range(n):
            if b in (u,v) or G.get((u,b),G.get((b,u),0))==1: continue
            assert any(ok(u,v,b,c) for c in range(n) if c not in (b,u,v)
                       and ((b,c) in G or (c,b) in G))
            tested[1]+=1
    return tested


def fibonacci(c,odd):
    v=0
    n=2*c+int(odd)
    fib=[0,1]
    for _ in range(2,c+1): fib.append(fib[-1]+fib[-2])
    G={}
    for i in range(1,c+1):
        a,b=2*i-1,min(n-1,2*i)
        if a!=b: G[a,b]=1
        if i>=2:
            G[a,a-2]=F(fib[i-1],fib[c])
            G[b,(2 if i==2 else a-4)]=1-G[a,a-2]
    for j in range(1,n):
        d=2-sum(w for uv,w in G.items() if j in uv)
        if d: G[v,j]=d
    assert sum(v in e for e in G)==c+odd
    assert lcm(*(w.denominator for w in G.values()))==fib[c]
    E=list(G)
    rows=[[j for j,e in enumerate(E) if i in e] for i in range(n)]
    rows.extend([[j] for j,e in enumerate(E) if G[e]==1])
    rows.extend([[j for j,e in enumerate(E) if v not in e and max(e)<=2*i] for i in range(2,c)])
    assert rank(rows)==len(E)
    ex=test_exchanges(n,G) if n<=15 else (0,0)
    return (*cuts(n,G,False),*ex)


class Model:
    def __init__(self,D,sat=False,integer=False,mode="tetra"):
        self.mode=mode
        # A symbol with index sign represents either x or 1-x.
        self.D=D
        chain=[]
        ds=[1]
        for bit in bin(D)[3:]:
            j=len(ds)-1
            chain.append((j,j)); ds.append(2*ds[j])
            if bit=='1':
                chain.append((j+1,0)); ds.append(ds[-1]+1)
        k=len(chain); assert ds[-1]==D
        w=[0]*k+[1]
        for i in range(k-1,-1,-1):
            for t in chain[i]: w[t]+=w[i+1]
        assert w[0]==D
        self.labels={}
        self.clauses=[]
        def var(a): self.labels[len(self.labels)+1]=F(a); return len(self.labels)
        self.y=[var(0 if integer else F(d,D)) for d in ds]
        for i,(j,h) in enumerate(chain): self.clauses.append([self.y[j],self.y[h],-self.y[i+1]])
        if sat:
            # One satisfiable clause x OR !x OR x. All three selectors are distinct.
            x=var(1 if integer else F(1,2))
            s=[var(int(i==0) if integer else F(1,3)) for i in range(3)]
            self.clauses.append(s)
            for j,L in enumerate([x,-x,x]):
                h=var(int(j==2) if integer else F(1,6))
                self.clauses.append([s[j],h,-L])
            for q,bits in [(2,[x]),(3,s)]:
                r=var(0 if integer else F(1,q))
                self.clauses.append([r]*q+[-self.y[k]])
                for i in bits:
                    b=var(self.labels[i] if integer else 0)
                    d=var(1-self.labels[i] if integer else 0)
                    self.clauses.extend([[b,r,-i],[b,self.y[k],d]])
        self.blocks={i:[1-w,w] for i,w in self.labels.items()}
        def lit(j): return abs(j),int(j>0)
        def val(j): i,b=lit(j); return self.blocks[i][b]
        self.occ=defaultdict(list)
        self.alpha={}
        self.lam=defaultdict(F)
        for i in range(1,k+1): self.lam[self.y[i]]=F(w[i],2*D if mode=="tetra" else 4*D)
        alt=0
        for i,row in enumerate(self.clauses):
            assert sum(map(val,row))==1
            self.alpha[i,-1]=0
            for j,L in enumerate(row): self.occ[lit(L)].append((i,-1))
            for r in range(2 if i<k and mode=="tetra" else 1):
                alt-=1
                self.blocks[alt]=list(map(val,row))
                if i<k: self.lam[alt]=F(w[i+1],4*D)
                for j,L in enumerate(row):
                    self.alpha[i,j,r]=self.lam[alt]
                    self.occ[lit(-L)].append((i,j,r))
                    self.occ[alt,j].append((i,j,r))
        self.integer=integer
        self.first=self.second=None
        if mode=="half":
            assert D==1
            return
        lst=self.occ[self.y[0],0]
        if mode=="square":
            assert sum(self.alpha[r] for r in lst)==F(1,4)
            self.first=lst[-1]
            return
        lst.sort(key=lambda m:m[2])
        n=len(lst)//2
        self.first,self.second=lst[n-1:n+1]
        assert sum(self.alpha[r] for r in lst[:n])==sum(self.alpha[r] for r in lst[n:])==F(1,4)


class Graph:
    def __init__(self,m,directed=False):
        self.m=m
        self.d=directed
        self.n=0
        self.vertices=defaultdict(list)
        self.loc={}
        self.z={}
        self.fixed={}
        self.edges={}
        self.col={}
        self.terminal=False
        self.M={}
        self.charge=None
        self.exc={}
        self.hi={}
        self.body=[]
        for b,prob in m.blocks.items():
            self.block(b,prob)
        for i,(t,h) in enumerate(self.body):
            self.path(h,self.body[(i+1)%len(self.body)][0])
        for region,words in list(self.vertices.items()):
            if region is None: continue
            for i,(c,d) in enumerate(words):
                self.path(d,words[(i+1)%len(words)][0])
        assert self.charge
        if not directed: self.expand()
        for r in m.alpha:
            a,b=self.vertices[r][0]
            assert sum(self.edges[e] for e in self.edges if (self.loc[e[0]]==r)!=(self.loc[e[1]]==r))==2
        if not directed:
            assert self.hi.keys()=={0,1}
            self.pair=[[self.charge[j],self.hi[j]] for j in range(2)]
            assert {v for v,z in self.z.items() if z==F(1,2)}==set(sum(self.pair,[]))
            assert all(self.col[u]!=self.col[v] for u,v in self.edges)
        assert max(sum(i in e for e in self.edges) for i in range(self.n))<=(4 if self.d else 3)

    def expand(self):
        for a in range(self.n):
            links=[e for e in self.edges if a in e and e not in self.fixed]
            if len(links)<=2: continue
            assert self.loc[a] is None and len(links)==3
            z=self.z[a]; c=self.col[a]
            t1,t2,t3=[self.vertex(z,c) for _ in range(3)]
            o,y=[self.vertex(-z,1-c) for _ in range(2)]
            ps=[]
            for t,link in zip([t1,t2,t3],links):
                u,v=link
                assert link!=self.charge and link!=self.terminal
                w=self.edges.pop(link)
                self.edge(t if u==a else u,t if v==a else v,w)
                ps.append(w)
            assert sum(ps)==1
            for t,w in zip([t1,t2,a],ps): self.edge(o,t,1-w)
            self.edge(a,y,ps[2]); self.edge(y,t3,1-ps[2])
            for u,v,m in [(t1,y,2),(t2,t3,1)]:
                for i in range(m):
                    h=self.vertex(F(3,8),1-self.col[u])
                    self.edge(u,h,1); self.fixed[u,h]=1; u=h
                self.edge(u,v,1); self.fixed[u,v]=1

    def vertex(self,z,c,reg=None):
        a=self.n; self.n+=1
        self.loc[a]=reg
        self.z[a]=F(z)
        self.col[a]=c
        return a

    def edge(self,u,v,w):
        assert (u,v) not in self.edges and 0<=w<=1
        if not self.d: assert (v,u) not in self.edges
        self.edges[u,v]=F(w)

    def path(self,u,v):
        assert self.loc[u]==self.loc[v]
        x=u
        if not self.d:
            for y,z in [(u,0),(v,1)]:
                threshold=2*self.m.alpha.get(self.loc[y],0)-self.z[y]
                price=max(F(3,8),(F(1,2)+threshold)/2)
                assert (price==F(1,2))==(y in self.exc)
                i=self.vertex(price,z,self.loc[y])
                if y in self.exc: self.hi[self.exc[y]]=i
                self.edge(x,i,1)
                self.fixed[x,i]=1
                x=i
        self.edge(x,v,1)
        self.fixed[x,v]=1

    def block(self,b,prob):
        m=self.m
        lam=m.lam[b]
        def pos(t,h):
            p=(self.vertex(t,0),self.vertex(h,1))
            return p
        root=pos(-lam,-lam)
        self.body.append(root)
        front=[]
        back=[]
        def tree(lo,hi,top,bot):
            mass=sum(prob[lo:hi])
            a=pos(-lam,lam)
            d=pos(lam,-lam)
            front.append(a)
            back.append(d)
            self.edge(top[0],a[1],mass)
            self.edge(d[0],bot[1],mass)
            self.edge(*a,1-mass)
            self.edge(*d,1-mass)
            if lo+1<hi:
                mid=(lo+hi)//2
                tree(lo,mid,a,d)
                tree(mid,hi,a,d)
            else:
                self.bridge(b,lo,a[0],d[1],mass,front)
        mid=len(prob)//2
        tree(0,mid,root,root)
        tree(mid,len(prob),root,root)
        self.body.extend(front+back[::-1])

    def bridge(self,b,j,u,v,mass,front):
        prev=u
        for r in self.m.occ[b,j]:
            charged=b==self.m.y[0] and j==0 and r==self.m.second
            if prev!=u and not charged:
                for _ in range(2):
                    s=self.vertex(self.z[prev],0)
                    t=self.vertex(-self.z[prev],1)
                    front.append((s,t))
                    self.edge(prev,t,mass)
                    self.edge(s,t,1-mass)
                    prev=s
            zD=int(charged)-self.z[prev]
            zC=2*self.m.alpha[r]-zD
            c=self.vertex(zC,0,r)
            d=self.vertex(zD,1,r)
            self.vertices[r].append((c,d))
            if charged: self.charge=(prev,d)
            if b==self.m.y[0] and j==0:
                if r==self.m.first: self.exc[d]=0
                if r==self.m.second: self.exc[c]=1
            self.edge(prev,d,mass)
            self.edge(c,d,1-mass)
            prev=c
        self.edge(prev,v,mass)
        if b==self.m.y[-1] and j==0: self.terminal=(prev,v)

    def corner(self,left,right):
        assert not self.d
        E=self.edges.copy()
        w=E[self.charge]
        E[self.charge]=0
        E[self.pair[0][left],self.pair[1][right]]=w
        for i in range(2):
            if not (left,right)[i]: continue
            a=self.pair[i][0]; c=self.pair[i][1]
            d=next(v for v,w in self.exc.items() if w==i)
            def key(x,y): return (x,y) if (x,y) in E else (y,x)
            E[key(a,d)]+=w
            E[key(c,d)]-=w
        assert max(sum(i in e for e,w in E.items() if w) for i in range(self.n))<=(4 if self.d else 3)
        return E

    def certificate(self):
        assert not self.d
        alpha=self.m.alpha
        def dual(u,v):
            val=self.z[u]+self.z[v]
            r=self.loc[u]
            return val-2*alpha[r] if r is not None and self.loc[v]==r else val
        lower=2*sum(self.z.values())-sum(2*a*(len(self.vertices[r])*4-1) for r,a in alpha.items())
        unfixed=[]
        for e,w in self.edges.items():
            p=dual(*e)
            if e in self.fixed:
                assert p>=0
                lower-=p
                if p==0: unfixed.append(e)
            else:
                assert int(e==self.charge)-p==(2*self.m.lam[self.m.y[-1]] if e==self.terminal else 0)
        assert len(unfixed)==2
        assert lower==1-F(1,self.m.D)
        extra=set()
        for u,v in combinations(range(self.n),2):
            if (u,v) in self.edges or (v,u) in self.edges: continue
            val=dual(u,v)
            assert val<=1
            if val==1: extra.add(frozenset((u,v)))
        assert extra=={frozenset(p) for p in product(*self.pair) if p!=self.charge}
        if self.m.integer: return lower
        for price in [1,2]:
            E=[e for e in self.edges if (e not in self.fixed or e in unfixed) and e!=self.terminal and self.edges[e]>0]
            if price==1: E.extend(map(tuple,extra))
            rows=[[j for j,e in enumerate(E) if v in e] for v in range(self.n)]
            rows.extend([[j for j,(u,v) in enumerate(E) if (self.loc[u]==r)!=(self.loc[v]==r)] for r in alpha])
            assert len(E)-rank(rows)==(3 if price==1 else 0)
        return lower


def main():
    tests=aug=x1=x2=0
    for c in range(3,26):
        for odd in [False,True]:
            k,a,p,q=fibonacci(c,odd)
            x1+=p; x2+=q
            tests+=k
            aug+=a
    print('Fibonacci degrees n=6..51 and full ranks, rooted max flows',tests,'augmentations',aug,flush=True)
    print("On n=6..15, exchange checks",x1,x2,flush=True)
    for denominator,sat,integral in [(2,False,False),(3,False,False),(13,False,False),(17,False,False),(3,True,True),(3,True,False)]:
        m=Model(denominator,sat,integral)
        D=Graph(m,True)
        q,b=cuts(D.n,D.edges,True)
        tests+=q; aug+=b
        G=Graph(m)
        val=G.certificate()
        for i,j in product(range(2),repeat=2):
            if integral and i+j: continue
            E=G.corner(i,j)
            q,b=cuts(G.n,E,False)
            tests+=q; aug+=b
            assert sum(w for e,w in E.items() if e not in G.edges or e==G.charge)==(1 if integral else val)
        print('denominator',denominator,'SAT',sat,'integral',integral,'directed',D.n,'symmetric',G.n,'LP increment',val,'total flows',tests,flush=True)
    print('All checks passed. Rooted max flows',tests,'augmentations',aug,flush=True)


if __name__=='__main__': main()
