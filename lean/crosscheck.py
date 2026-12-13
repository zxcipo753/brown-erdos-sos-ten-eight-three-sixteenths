"""Independent bit-column replay of all row tests on the generated data."""
from profile_dfs import *
from generate_catalogue import code,decode,DST,SHARDS,packed_hist,plan_data,indices
from gluing import rules
import re

def table(n,es):
    m=len(es)
    w=1<<m
    one=(1<<w)-1
    def hits(p):
        v=0
        k=1
        for e in reversed(es):
            v=(v&((1<<k)-1))|(((1<<k)-1 if p(e) else v)<<k)
            k*=2
        return v
    def atmost(cols):
        a=[one]*11
        for b in reversed(cols):
            a=[((one^b)&a[j])|(b&(a[j-1] if j else 0)) for j in range(11)]
        return a
    ec=atmost([hits(lambda e:e==t) for t in es])
    inc=[hits(lambda e:x in e) for x in range(n)]
    vc=atmost(inc)
    def slab(j,k):return ec[j]&(one^ec[j-1])&vc[k]
    assert all(slab(j,10 if j==8 else j+1)==0 for j in range(1,9))
    tight=[slab(j,j+2) for j in range(1,8)]
    return {(x,y):sum(1<<j for j,t in enumerate(tight) if t&inc[x]&inc[y]) for x,y in combinations(range(n),2)}

def inspect():
    start=perf_counter()
    cert=json.loads((ROOT/'bes8_cert.json').read_text())
    raw=(DST/'CertCore.lean').read_text()
    tables=[int(t,16).to_bytes(128,'little') for t in re.findall(r'0x[0-9a-f]+',raw)]
    assert len(tables)==2
    for j,t in enumerate(tables,1): assert list(t)==cert[f'W{j}_num']
    C=list(catalogue())
    D,roots,_=plan_data()
    R=set((code(n,es),s,x,y) for s,(n,es,x,y) in roots)
    assert len(R)==157
    seen=set()
    order=indices(C)
    for i in range(1,SHARDS+1):
        src=(DST/'C1Shards'/f'Shard{i:02d}.lean').read_text()
        lines=re.findall(r'theorem row_(\d+) : BaseResult roots8 (0x\w+) :=\s+base_sound \(h := (0x\w+)\)',src)
        assert len(lines)==len(order[i-1])
        for k,c,h in lines:
            n,es,hist=C[int(k)-1]
            c=int(c,16)
            assert decode(c)==(n,tuple(es)) and c not in seen
            seen.add(c)
            P=table(*decode(c))
            assert Counter(P.values())==hist
            assert sum(1<<(8*s) for s in P.values())==int(h,16)==packed_hist(hist)
            assert sum(tables[0][s] for s in P.values())>=384*len(es)
            for (x,y),s in P.items():
                if s in [1,3,5,11,20,40,44]:
                    assert n==len(es)+2
                    R.remove((c,s,x,y))
    assert len(seen)==5683 and not R
    print('C1 passed, exact columns, histograms, sums and anchor coverage',round(perf_counter()-start,3),flush=True)
    joined=[int(x,16) for x in re.findall(r'theorem joined_\d+ : SecondResult (0x\w+)',(DST/'C2Verify.lean').read_text())]
    assert D==joined
    identifications=0
    for c in D:
        n,es=decode(c)
        assert n==len(es)+2 and len(es) in (6,7,9)
        P=table(n,es)
        assert sum(tables[1][s] for s in P.values())>=384*len(es)
        for (x,y) in P:
            assert len({x if z==y else z for e in es for z in e})<len(es)+2
            identifications+=1
    print('C2 passed,',len(D),'graphs,',identifications,'identifications')
    def reach(l):
        d={0}
        for s in l:
            d={x+y for x in d for y in range(8) if x+y<=8 and (y==0 or s>>(y-1)&1)}
        return d
    nz=[]
    for s in range(128):
        assert tables[1][s]<=tables[0][s]<=144
        if not s%4 and 8 not in reach([s]*8):
            assert tables[0][s]==0
            nz.append(s)
    assert len(nz)==12
    W=tables[0]+tables[1]
    states=[]
    def visit(l):
        states.append(l)
        for s in range(l[0] if l else 0,256):
            if W[s]==0:continue
            if any((x%4 and s%4) or (x,s) in rules or (s,x) in rules for x in l):continue
            if 8 not in reach([s]+l):visit([s]+l)
    visit([])
    assert len(states)==176 and max(sum(W[s] for s in l) for l in states)==144
    print('pair DFS passed',Counter(map(len,states)),'elapsed',round(perf_counter()-start,3))
if __name__=='__main__': inspect()
