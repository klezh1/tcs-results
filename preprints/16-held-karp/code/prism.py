"""Two-distance endpoint and square. Run beside subtour.py."""
from pathlib import Path
from runpy import run_path
from collections import defaultdict
from itertools import product
from fractions import Fraction as F

base=run_path(str(Path(__file__).with_name('subtour.py')))
Graph,Model,cuts,rank=(base[s] for s in ('Graph','Model','cuts','rank'))


class Prism(Graph):
    def __init__(self,m):
        self.m=m; self.d=False
        self.n=0; self.terminal=False; self.charge=None
        self.vertices=defaultdict(list)
        self.loc={}; self.z={}; self.col={}
        self.exc={}; self.hi={}; self.fixed={}; self.edges={}; self.body=[]
        self.half=m.mode=='half'
        for block,prob in m.blocks.items(): self.block(block,prob)
        for u,v in zip(self.body[:-1],self.body[1:]): self.path(u[1],v[0])
        for region,words in list(self.vertices.items()):
            for j,(c,d) in enumerate(words): self.path(d,words[(j+1)%len(words)][0])
        a,b,i,j=[self.vertex(F(w,2),0) for w in (1,1,0,0)]
        self.a,self.b,self.i,self.j=a,b,i,j
        self.path(self.body[-1][1],b)
        self.path(a,i)
        self.path(j,self.body[0][0])
        w=m.labels[m.y[0]] if self.half else 1-m.labels[m.y[0]]
        self.w=w
        self.edge(i,j,1-w/2 if self.half or not m.integer else 0)
        self.edge(i,self.H,w/2 if self.half or not m.integer else 0)
        self.edge(j,self.H,w/2 if self.half or not m.integer else 1)
        if self.half:
            c=self.vertex(F(1,2),0)
            self.c=c
            self.edge(self.U,c,w)
        self.expand()
        self.cheap=set(self.edges)
        assert max(sum(u in e for e in self.cheap) for u in range(self.n))<=3
        if self.half:
            self.edge(a,b,w/2)
            self.edge(a,c,1-w/2)
            self.edge(b,c,1-w/2)
        else:
            self.edge(a,b,1-w/2 if not m.integer else 0)
            self.edge(self.U,a,w/2 if not m.integer else 1)
            self.edge(self.U,b,w/2 if not m.integer else 0)
            if m.integer: self.edge(b,i,1)
        for r in m.alpha:
            assert sum(w for (u,v),w in self.edges.items() if (self.loc[u]==r)!=(self.loc[v]==r))==2
        expected=2 if m.integer else 1+w/2
        assert sum(x for e,x in self.edges.items() if e not in self.cheap)==expected
        if m.integer: assert all(x.denominator==1 for x in self.edges.values())

    def bridge(self,b,j,u,v,mass,front):
        if self.half and b==self.m.y[0] and j==1:
            s,t=self.vertex(0,0),self.vertex(0,1)
            a,h=self.vertex(0,0),self.vertex(0,1)
            front.extend([(s,t),(a,h)])
            super().bridge(b,j,u,t,mass,front)
            self.edge(s,t,1-mass)
            self.edge(s,h,mass)
            self.edge(a,h,1-mass)
            self.U=a; self.H=v
        else:
            super().bridge(b,j,u,v,mass,front)
            if not self.half and b==self.m.y[0] and j==0:
                self.U,self.H=list(self.edges)[-1]
                assert self.H==v
                del self.edges[self.U,self.H]
        if self.half: self.terminal=False

    def certificate_prism(self):
        if self.m.integer: return
        alpha=self.m.alpha
        if not self.half:
            high={u for u,z in self.z.items() if z==F(1,2)}
            assert high=={self.U,self.hi[0],self.a,self.b}
            def dual(u,v):
                z=self.z[u]+self.z[v]
                r=self.loc[u]
                return z-2*alpha[r] if r is not None and self.loc[v]==r else z
            lower=2*sum(self.z.values())-sum(2*x*(len(self.vertices[r])*4-1) for r,x in alpha.items())
            for e,w in self.edges.items():
                if e in self.fixed:
                    assert dual(*e)>=0
                    lower-=dual(*e)
                else:
                    assert dual(*e)<=int(e not in self.cheap)
                    if w: assert dual(*e)==int(e not in self.cheap)
            assert lower==1+self.w/2
        else:
            for c in [self.a,self.b,self.c]:
                assert sum(c in e for e in self.cheap)==1
        E=[e for e,w in self.edges.items() if w and (e not in self.fixed or
             (not self.half and dual(*e)==0))]
        if self.half: E=[e for e in E if self.c not in e or e not in self.cheap]
        else: E.extend([(self.hi[0],self.a),(self.hi[0],self.b)])
        rows=[[j for j,e in enumerate(E) if v in e] for v in range(self.n)]
        rows.extend([[j for j,(u,v) in enumerate(E) if (self.loc[u]==r)!=(self.loc[v]==r)] for r in alpha])
        assert len(E)-rank(rows)==(0 if self.half else 2)

    def point(self,p,q):
        E=self.edges.copy()
        for b,t in zip([self.a,self.b],[p,q]):
            if not t: continue
            w=E[self.U,b]; E[self.U,b]=0
            I=self.hi[0]
            E[I,b]=w
            d=next(iter(self.exc))
            def key(x,y): return (x,y) if (x,y) in E else (y,x)
            E[key(self.U,d)]+=w; E[key(d,I)]-=w
        return E


def main():
    total=augment=0
    for d,sat,integral in [(1,False,False),(1,False,True),(2,False,False),(3,False,False),
                            (5,False,False),(3,False,True),(1,True,False),(1,True,True),
                            (3,True,False),(3,True,True)]:
        m=Model(d,sat,integral,mode='half' if d==1 else 'square')
        P=Prism(m); P.certificate_prism()
        for p,q in product(range(2),repeat=2):
            if (P.half or integral) and p+q: continue
            f,a=cuts(P.n,P.point(p,q),False)
            total+=f; augment+=a
        print(m.mode,'D',d,'SAT',sat,'integer',integral,'n',P.n,'total flows',total,flush=True)
    print('All tests passed, flows',total,'augmentations',augment,flush=True)


if __name__=='__main__': main()
