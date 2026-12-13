"""Deterministic generation of the row proofs, anchor list and both orientations of every gluing."""
from pathlib import Path
from profile_dfs import ROOT,catalogue,Counter,combinations
from gluing import anchors,gluings,rules,rename

HERE=ROOT.parent
DST=HERE/'BESPi8'
SHARDS=20

def code(n,e):
    assert 0<n<32 and len(e)<32
    c=n+32*len(e)+sum(x<<(10+15*i+5*j) for i,t in enumerate(e) for j,x in enumerate(t))
    assert decode(c)==(n,tuple(e))
    return c

def decode(c):
    return c%32,tuple(tuple((c>>(10+15*i+5*j))%32 for j in range(3)) for i in range((c>>5)%32))

def hexes(L):
    return '[\n    '+',\n    '.join(map(hex,L))+']'

def packed_hist(h):
    assert all(0<=k<128 and 0<v<256 for k,v in h.items())
    return sum(v<<(8*k) for k,v in h.items())

def indices(rows):
    keys=[code(n,e)%1000000007 for n,e,_ in rows]
    assert len(set(keys))==len(rows)
    ids=sorted(range(len(rows)),key=keys.__getitem__)
    return [ids[i*len(rows)//SHARDS:(i+1)*len(rows)//SHARDS] for i in range(SHARDS)]

def grouped():
    rows=list(catalogue())
    return [[rows[k] for k in ids] for ids in indices(rows)]

def header(*imports):
    return ('module\n\n'+''.join('public import BESPi8.'+i+'\n' for i in imports)+
        '\n@[expose] public section\n\nnamespace BESPi8\n\nset_option maxRecDepth 16384\nset_option maxHeartbeats 0\n\n')

def rootlist():
    by=anchors()
    return [(s,r) for s in sorted(by) for r in by[s]]

def rootedLiteral(roots):
    return '[\n    '+',\n    '.join(f'({hex(code(n,e))},{s},{x},{y})' for s,(n,e,x,y) in roots)+']'

def link(c,p,q):
    return c,sum(x<<(4*i) for i,x in enumerate(p)),sum(x<<(4*i) for i,x in enumerate(q))

def plan_data():
    rows=list(gluings())
    D=sorted({code(len(z[6])+2,z[6]) for z in rows})
    assert len(rows)==1614 and len(D)==294
    witnesses={(s,t,l,r,b):link(code(len(g)+2,g),p,q) for s,t,l,r,b,_,g,p,q in rows}
    roots=rootlist()
    plans=[]
    for s,l in roots:
        ws=[]
        for t,r in roots:
            if (s,t) not in rules:continue
            pair=[]
            for b in (False,True):
                z=witnesses.pop((s,t,l,r,b))
                c,u,v=z
                n,e,a0,a1=l
                m,f,b0,b1=r
                p=[u>>(4*i)&15 for i in range(n)]
                q=[v>>(4*i)&15 for i in range(m)]
                assert len(set(p))==n and len(set(q))==m
                assert p[a0]==q[b1 if b else b0] and p[a1]==q[b0 if b else b1]
                assert set(rename(e,p))|set(rename(f,q))==set(decode(c)[1])
                pair.append(z)
            ws.append(pair)
        plans.append(ws)
    assert not witnesses
    return D,roots,plans

def gen(destination=DST, verbose=True):
    C=grouped()
    order=indices(list(catalogue()))
    D,roots,plans=plan_data()
    small=sorted({code(n,e) for s,(n,e,x,y) in roots})
    assert len(small)==62
    (destination/'Anchors.lean').write_text(header('Gluing')+f'''def roots8 : List Anchor := {rootedLiteral(roots)}

def participants : List ℕ := {hexes(small)}

theorem participants_checked :
    participants.length = 62 ∧ participants.Nodup ∧
    (∀ c ∈ participants, (verts (graphOf c)).card = (graphOf c).card + 2 ∧
      ∃ a ∈ roots8, a.1 = c) ∧
    (∀ a ∈ roots8, a.1 ∈ participants ∧
      a.2.2.1 < a.2.2.2 ∧
      ({{a.2.2.1,a.2.2.2}} : Finset ℕ) ∈ pairs a.1 ∧
      active a.2.1 = true ∧ readMask a.1 {{a.2.2.1,a.2.2.2}} = a.2.1) := by
  decide +kernel

theorem cons_base {{c : ℕ}} {{l : List ℕ}} (h : BaseResult roots8 c)
    (t : ∀ d ∈ l, BaseResult roots8 d) : ∀ d ∈ c :: l, BaseResult roots8 d := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl | he
  · exact h
  · exact t d he

theorem nil_base : ∀ d ∈ ([] : List ℕ), BaseResult roots8 d := by simp

end BESPi8
''')
    (destination/'C1Shards').mkdir(exist_ok=True)
    catnames=[]
    for i,group in enumerate(C,1):
        name=f'shard{i:02d}'
        catnames.append(name)
        text=header('Anchors')
        text+='-- Source line numbers are one-based. Residue order distributes the largest rows.\n'
        cs=[]
        proofs=[]
        for j,(n,e,h) in enumerate(group):
            c=code(n,e)
            cs.append(c)
            rn=f'row_{order[i-1][j]+1:04d}'
            text+=f'theorem {rn} : BaseResult roots8 {hex(c)} :=\n  base_sound (h := {hex(packed_hist(h))}) (by decide +kernel)\n\n'
            proofs.append(rn)
        text+=f'def {name} : List ℕ := {hexes(cs)}\n\n'
        text+=f'theorem {name}_valid : ∀ c ∈ {name}, BaseResult roots8 c :=\n  '
        text+='\n  '.join('cons_base '+a+' (' for a in proofs)+'nil_base'+')'*len(proofs)+'\n\n'
        text+=f'theorem {name}_count : {name}.length = {len(cs)} := by decide +kernel\n\nend BESPi8\n'
        (destination/'C1Shards'/f'Shard{i:02d}.lean').write_text(text)
    cat=header(*['C1Shards.'+k.capitalize() for k in catnames])
    cat+='def C1 : List ℕ :=\n  '+' ++ (\n  '.join(catnames)+')'*(SHARDS-1)+'\n\n'
    cat+='theorem catalogue_size : C1.length = 5683 := by decide +kernel\n\n'
    cat+='''-- Distinct residues imply distinct codes. No hashing assumption is used.
theorem catalogue_nodup : C1.Nodup := by
  have hs : (C1.map (fun x => x % 1000000007)).SortedLT := by decide +kernel
  exact List.Nodup.of_map (fun x => x % 1000000007) hs.pairwise.nodup

'''
    cat+='theorem catalogue_sound : ∀ c ∈ C1, BaseResult roots8 c :=\n  '
    cat+='\n  '.join('all_append '+k+'_valid (' for k in catnames[:-1])+catnames[-1]+'_valid'+')'*(len(C)-1)
    cat+='\n\nend BESPi8\n'
    (destination/'C1Verify.lean').write_text(cat)
    def tri(z):return '('+','.join(map(hex,z))+')'
    def pair(z):return '('+tri(z[0])+','+tri(z[1])+')'
    C2=header('Anchors')+f'def C2 : List ℕ := {hexes(D)}\n\n'
    C2+='def links8 : List (List (Link × Link)) := [\n    '
    C2+=',\n    '.join('['+',\n     '.join(map(pair,ws))+']' for ws in plans)+']\n\n'
    C2+='''theorem c2_card : C2.length = 294 ∧ C2.Nodup := by decide +kernel

theorem c2_covered : Covered C2 roots8 := by
  apply grid_sound (plans := links8)
  decide +kernel

theorem cons_second {c : ℕ} {l : List ℕ} (h : SecondResult c)
    (t : ∀ d ∈ l, SecondResult d) : ∀ d ∈ c :: l, SecondResult d := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl | he
  · exact h
  · exact t d he

theorem nil_second : ∀ d ∈ ([] : List ℕ), SecondResult d := by simp

'''
    for j,c in enumerate(D):
        C2+=f'theorem joined_{j:03d} : SecondResult {hex(c)} := second_sound (by decide +kernel)\n'
    C2+='\ntheorem c2_sound : ∀ c ∈ C2, SecondResult c :=\n  '
    C2+='\n  '.join(f'cons_second joined_{j:03d} (' for j in range(len(D)))+'nil_second'+')'*len(D)
    C2+='\n\nend BESPi8\n'
    (destination/'C2Verify.lean').write_text(C2)
    if verbose:
        print('generated',sum(map(len,C)),len(D),len(roots),sum(2*len(ps) for ps in plans))

if __name__=='__main__':
    gen()
