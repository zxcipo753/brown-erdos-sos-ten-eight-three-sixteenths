"""Reconstruct ordered anchors, labelled gluing instances and a quotient by permutations."""
from profile_dfs import catalogue,combinations,Counter
from collections import defaultdict
from functools import lru_cache

rules=[(1,40),(5,40),(5,44),(11,20),(1,20),(3,20)]

def anchors():
    by=defaultdict(list)
    parents=set()
    for i,(n,e,h) in enumerate(catalogue()):
        if not set(h)&{1,3,5,11,20,40,44}:continue
        parents.add(i)
        assert len(e)+2==n<=8
        for a,b in combinations(range(n),2):
            mask=sum(1<<(j-1) for j in range(1,len(e)+1) if any(len(set([a,b]).union(*q))<=j+2 for q in combinations(e,j)))
            if mask in {1,3,5,11,20,40,44}:by[mask].append((n,tuple(e),a,b))
    assert len(parents)==62
    return by

def rename(e,p):
    return tuple(sorted(tuple(sorted(p[x] for x in z)) for z in e))

@lru_cache(None)
def canonical(n,e):
    links=[[tuple(y for y in z if y!=x) for z in e if x in z] for x in range(n)]
    def visit(colors):
        while True:
            sig=[(colors[x],tuple(sorted(tuple(sorted(colors[y] for y in l)) for l in links[x]))) for x in range(n)]
            table={s:i for i,s in enumerate(sorted(set(sig)))}
            new=tuple(table[s] for s in sig)
            if new==colors:break
            colors=new
        if len(table)==n:
            return rename(e,colors),colors
        _,c=min((a,c) for c,a in Counter(colors).items() if a>1)
        return min(visit(tuple(n if y==x else v for y,v in enumerate(colors))) for x in range(n) if colors[x]==c)
    return visit((0,)*n)

def gluings():
    by=anchors()
    for s,t in rules:
        for l in by[s]:
            n,e,a,b=l
            for r in by[t]:
                m,f,c,d=r
                for flip in [False,True]:
                    u,v=(b,a) if flip else (a,b)
                    g=[u if x==c else v if x==d else n+x-int(c<x)-int(d<x) for x in range(m)]
                    E=tuple(sorted(e+rename(f,g)))
                    assert len(E)==len(set(E))==n+m-4
                    canon,p=canonical(n+m-2,E)
                    yield s,t,l,r,flip,E,canon,p[:n],tuple(p[x] for x in g)

def stats():
    data=list(gluings())
    labelled=set(z[5] for z in data)
    iso=set(z[6] for z in data)
    print('rooted',len(data),'distinct labels',len(labelled),'classes',len(iso),Counter(map(len,iso)))
    pairs=ok=good=0
    for e in iso:
        n=len(e)+2
        for a,b in combinations(range(n),2):
            pairs+=1
            f=rename(e,[x if x!=b else a for x in range(n)])
            if len(set(f))!=len(e) or any(len(set(z))!=3 for z in f):continue
            ok+=1
            if all(len(set().union(*q)) >= (k+2 if k<8 else 11) for k in range(2,min(8,len(f))+1) for q in combinations(f,k)):good+=1
    print('identifications',pairs,'simple',ok,'valid',good)
if __name__=='__main__':stats()
