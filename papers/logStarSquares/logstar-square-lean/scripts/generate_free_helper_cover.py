#!/usr/bin/env python3
"""Find whole-component two-reader covers and emit independent Lean checks."""
from pathlib import Path
from collections import defaultdict, Counter
import json
from generate_closure_certificates import load_data,STEPS
from generate_private_atoms import source,save,chunk_every
from export_frozen_data import pos

root=Path(__file__).resolve().parents[1]
aa,tiles,_=load_data()
s=json.loads((root/'certificates/inputs/system_713.json').read_text())
ann=json.loads((root/'certificates/inputs/system_713_annotations.json').read_text())
own=[t for t in s['tiles'] if t['level']>0]
ids={t['id']:i for i,t in enumerate(own)}
readers={ids[t['id']]:ann['tile_roles'][str(t['id'])]['reader_sides'] for t in own}

def reader_count(A):
    occupied={(x,y) for x,y,t in A}
    return sum((x+STEPS[d][0],y+STEPS[d][1]) not in occupied
               for x,y,t in A for d in readers[t])

ec=[reader_count(a) for a in aa]
candidates=defaultdict(list)
for j,a in enumerate(aa):
    if ec[j]==2:
        for x,y,t in a:candidates[t].append((j,x,y))
cover=[]
for i,a in enumerate(aa):
    if ec[i]==2:
        cover.append((i,i,0,0));continue
    x,y,t=a[0]
    found=[]
    for j,u,v in candidates[t]:
        dx,dy=x-u,y-v
        b={(px+dx,py+dy,pt) for px,py,pt in aa[j]}
        if set(a)<=b:found.append((len(b),j,dx,dy))
    if not found:raise RuntimeError(('No whole-component cover',i,a))
    _,j,dx,dy=min(found)
    assert j>=1549
    cover.append((i,j,dx,dy))

prev=None
for chunk,start in enumerate(range(0,len(aa),128)):
    name=f'FrozenHelperCover{chunk:02d}'
    imports=['LogstarSquare.FreeHelperCover','LogstarSquare.Generated.FrozenReaderComponents']
    if prev:imports.append('LogstarSquare.Generated.'+prev)
    out=source(imports)+'open ReaderAttachment ReaderViewCertificates FreeHelperCover\n\n'
    for i,j,dx,dy in cover[start:start+128]:
        out+=f'theorem helperCover{i:04d} : HasTwoReaderExtension asm{i:04d} := by\n'
        if i==j:
            out+='  left\n'
            out+=f'  rw [← rav{i:04d}_erase, ← viewExternalReaderPorts_eq rav{i:04d}_valid]\n'
            out+='  decide +kernel\n\n'
        else:
            out+=f'  right\n  refine ⟨asm{j:04d},asm{j:04d}_mem,{pos(dx,dy)},subset_of_check (by decide +kernel),?_⟩\n'
            out+=f'  rw [← rav{j:04d}_erase, ← viewExternalReaderPorts_eq rav{j:04d}_valid]\n'
            out+='  decide +kernel\n\n'
    save(name,out);prev=name
out=source(['LogstarSquare.Generated.'+prev])+'open ReaderAttachment FreeHelperCover\n\n'
out=chunk_every(out,'helperCoverList','HasTwoReaderExtension',
                [f'asm{i:04d}' for i in range(len(aa))],[f'helperCover{i:04d}' for i in range(len(aa))])
out+='''theorem helperCoverList_eq : helperCoverList = freeInventory := rfl

/-- Every entire literal free component embeds in one actually listed free
superassembly with exactly two external oriented readers. -/
theorem frozen_whole_helper_two_reader_cover {A : Assembly} (hA : A ∈ freeInventory) :
    ∃ B ∈ freeInventory, ∃ v : Pos,
      (∀ c ∈ A, c ∈ translate v B) ∧
      (externalReaderPorts freeSystem frozenReaderB B).length = 2 := by
  have h : Every HasTwoReaderExtension freeInventory :=
    Eq.mp (congrArg (Every HasTwoReaderExtension) helperCoverList_eq) helperCoverList_checked
  exact complete_cover hA (h.sound A hA)
'''
save('FrozenHelperCover',out)
report={'entries':len(aa),'external_reader_histogram':dict(Counter(ec)),
        'nontrivial_extensions':sum(i!=j for i,j,_,_ in cover),
        'maximum_superassembly_size':max(len(aa[j]) for _,j,_,_ in cover),
        'scope':'Untrusted search summary. Every typed inclusion and reader count is kernel-checked.'}
(root/'certificates/helper_cover_summary.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
