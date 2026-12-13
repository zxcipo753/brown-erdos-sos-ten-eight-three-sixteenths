"""Profile the subset search with the reference edge order and pruning."""
from pathlib import Path
from collections import Counter
from itertools import combinations
from time import perf_counter
import json
pop = getattr(int, "bit_count", lambda n: bin(n).count("1"))

ROOT = Path(__file__).resolve().parent / '_refs'

def catalogue():
    for line in (ROOT / 'clusters_C1_5683.txt').read_text().splitlines():
        l,r = line.split('|')
        n,m,*hist = l.split()
        edges=[tuple(map(int,t.split(','))) for t in r.split()]
        assert len(set(edges)) == int(m) == len(edges)
        assert set().union(*map(set,edges)) == set(range(int(n)))
        yield int(n),edges,dict(tuple(map(int,t.split(':'))) for t in hist)

def profile():
    start=perf_counter()
    W=json.loads((ROOT/'bes8_cert.json').read_text())['W1_num']
    visits=[0]*9
    by_size=Counter()
    peak=reject=total=tight=0
    for n,es,hist in catalogue():
        edges=[sum(1<<v for v in e) for e in es]
        masks=dict.fromkeys(combinations(range(n),2),0)
        count=0
        def visit(idx,d,vm):
            nonlocal count,reject
            count+=1
            visits[d]+=1
            if d:
                assert d<8 and pop(vm)>=d+2
                if pop(vm)==d+2:
                    for p in combinations((i for i in range(n) if vm>>i&1),2):
                        masks[p] |= 1<<(d-1)
            for j in range(idx,len(edges)):
                v=vm|edges[j]
                if pop(v)<=10:
                    visit(j+1,d+1,v)
                else:
                    reject+=1
        visit(0,0,0)
        assert Counter(masks.values())==hist
        s=sum(W[m] for m in masks.values())
        assert s>=384*len(edges)
        tight+=s==384*len(edges)
        total+=count
        by_size[len(es)]+=count
        peak=max(peak,count)
    print('calls incl roots',total,'pruned extensions',reject,'max per row',peak)
    print('by depth',visits,'by edge count',dict(sorted(by_size.items())))
    print('equality',tight,'elapsed',round(perf_counter()-start,3))
if __name__=='__main__':
    profile()
