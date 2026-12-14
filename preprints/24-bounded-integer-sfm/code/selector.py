"""Finite tests for the one-leaf selector in the small-range SFM manuscript.

Check every subset, elementary square and public marginal budget for each
small tree. The examples include mixed left and right turns and unequally
deep leaves. No numerical tolerances or external packages are needed.
"""
from itertools import product


def bits(u):
    return (1 << u) - 1


def paths(m, position=0, right=0, left=0):
    if m == 1:
        return [(right,left)]
    k=m//2
    bit=1<<position
    return (paths(k,position+1,right,left|bit)
            + paths(m-k,position+k,right|bit,left))


def examples(size,M):
    # Integral local functions with zero endpoint values. Include
    # negative modular examples and a nonnegative directed cut.
    U=bits(size)
    base=[0]*(1<<size)
    yield base
    if size>=2:
        yield [int(bool(x&1))-int(bool(x&2)) for x in range(1<<size)]
        yield [int(bool(x&1) and not(x&2))*M for x in range(1<<size)]
        yield [int(bool(x) and x!=U) for x in range(1<<size)]
        yield [M*min(x.bit_count(),size-x.bit_count()) for x in range(1<<size)]


def check(sizes,M,tables):
    m=len(sizes)
    path=paths(m)
    n=m-1+sum(sizes)
    assert len(path)==m and all((r|l).bit_count()<=(m-1).bit_length()
                                and not r&l for r,l in path)
    U=bits(n)
    pos=m-1
    terms=[]
    bound=[0]*(m-1)+[M]*sum(sizes)
    for i,(r,l) in enumerate(path):
        s=sizes[i]
        terms.append((r,l,s,pos))
        pos+=s
        for j in range(m-1):
            if (r|l)&(1<<j):
                bound[j]+=M*s+1
    assert sum(bound)<=(1+2*(m-1).bit_length())*M*sum(sizes)
    values=[]
    hit=[set() for _ in terms]
    for z in range(1<<n):
        total=0
        queries=[]
        for i,(r,l,s,off) in enumerate(terms):
            x=(z>>off)&bits(s)
            a=int(bool(r&~z))
            b=int(bool(l&z))
            total+=M*(a*x.bit_count()+b*(s-x.bit_count()))+a*b
            if not a and not b:
                queries.append((i,x))
        assert len(queries)==1
        i,x=queries[0]
        if total==0:
            hit[i].add(x)
        values.append(total+tables[i][x])
    assert all(len(cover)==1<<size for cover,size in zip(hit,sizes))
    assert values[0]==values[U]==0
    assert -1<=min(values)==min(map(min,tables))
    assert max(values)<=M*sum(sizes)+m-1<=n*M
    squares=0
    for z in range(1<<n):
        for j in range(n):
            x=1<<j
            if z&x:
                continue
            assert abs(values[z|x]-values[z])<=bound[j]
            for q in range(j):
                y=1<<q
                if not z&y:
                    assert values[z|x]+values[z|y]>=values[z]+values[z|x|y]
                    squares+=1
    return len(values),squares


def run():
    cases=sets=squares=0
    for sizes in [(2,), (2,3), (3,2,1), (2,2,2), (1,1,2,2),
                  (2,1,1,1,1), (1,1,1,1,1,1), (1,1,1,1,1,1,1)]:
        for M in (1,17):
            for tables in product(*(list(examples(s,M)) for s in sizes)):
                a,b=check(sizes,M,tables)
                sets+=a
                squares+=b
                cases+=1
    print(f"{cases} trees, {sets} subsets, {squares} elementary squares passed")


if __name__=="__main__":
    run()
