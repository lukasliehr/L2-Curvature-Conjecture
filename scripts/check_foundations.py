"""Recheck the bottom of the recorded dependency graph and selected numerical identities.

No proof assistant is called. The checks concern reference coverage and the
specified models of the algebra, not the semantic correctness of TeX.
"""
from route import *
from fractions import Fraction as Q
from itertools import product,combinations_with_replacement
from collections import Counter,defaultdict
import json

index={r['label']:r for r in rows(out/'page-index.tsv')}
data={r['label']:r for r in rows(out/'working-order.tsv')}
notes={r['label']:r for r in rows(out/'review-all.tsv')}
assert data.keys()==index.keys()==notes.keys()
g={x:set() for x in index}
for e in rows(out/'working-edges.tsv'):g[e['from']].add(e['requires'])
refs=defaultdict(set)
for e in rows(out/'library-uses.tsv'):refs[e['label']].add(e['name'])
loc={r['name']:r for r in rows(out/'foundation-review.tsv')}
assert set().union(*refs.values())==loc.keys()
primary={x:v for x,v in data.items() if not g[x]}
def base():
    for x,v in primary.items():
        w=index[x]
        yield (x,v['kind'],v['file'],v['start'],w['page'],len(refs[x]),' '.join(sorted(refs[x])),notes[x]['evidence'])
write('starting-points.tsv','label kind file line page named_sources sources local_evidence',base())
print('No labelled inputs:',Counter(('named library' if refs[x] else 'no named source',v['kind']) for x,v in primary.items()))

# Every explicit cross-reference in a unit points to a declaration, a
# preserved display, or the one introductory constraint in batches.py.
volume=Corpus(ROOT/'manuscript')
assert volume.edges==g
import batches
printed={}
for x,v in data.items():
    excerpt=batches.excerpt(v,volume.text[v['file']].splitlines(),True)
    printed[x]=set(LAB.findall(clean(excerpt)))
miss=[]
for x,v in volume.rec.items():
    own=set(LAB.findall(v['body']))
    for label in REF.findall(v['body']):
        if label in own:continue
        if label=='KRS:const':
            assert x=='def:maximal-data'
            continue
        a=volume.owner[label]
        if label not in printed[a]:miss.append((x,a,label))
assert not miss,miss[:15]
# Local shorthand in the weighted calculus now has a specific source.
for x,v in volume.rec.items():
    if v['f'][:4] in ('S005','S016'):
        source='st:weighted:background' if v['f'][:4]=='S005' else 'st:weighted-elliptic-a:background'
        if x!=source and re.search(r'\(B\d+\)',v['body']):
            assert source in g[x],x
    if v['f'].startswith('S207') and 'NF-family' in v['decl'] and x!='st:classical-lapse:family':
        assert 'st:classical-lapse:family' in g[x],x
for x in ('st:initial-paired:inputs-def','st:fm086-1:scale-pair'):
    assert 'st:initial-paired:setting' in g[x]
assert 'st:bel:three-dim' in g['st:fd189-1:curvature-slots']
assert 'st:fd195-2:harmonic-cap' in closure(g,['thm:given-development'])
assert 'st:xb-019:local-integration-by-parts' in g['st:fm005-1:classical-weak']
for x in ('st:fm019-4:weak-smooth','st:fm025-2:classical-weak','st:fd022-1:composition-weak','st:fm048-1:local-formulas'):
    assert 'st:fm005-1:classical-weak' in g[x]
assert loc['ContDiffAt.iteratedFDeriv_comp_perm']['callers']=='st:optical-a:background'
assert loc['Submodule.orthogonal_eq_bot_iff']['callers']=='st:initial-angular:forced-strip:background'
assert not {'Module.finrank_subsingleton','Manifold.IsImmersionAt.writtenInCharts'}&loc.keys()
assert 'Measurable.congr_ae' in refs['st:xb-160:interval-substitution']
print('Every cited external label appears in its scheduled input declaration or the preserved displays.')

# Check that a new use of a specialized intermediate statement cannot
# silently escape the separate caller review in the portable edition.
revisions={v['label']:v for v in rows(out/'declaration-changes.tsv')}
limited={x for x,v in revisions.items() if v['change']=='specialization'}
assert len(limited)==6 and not {'thm:main','thm:given-development'} & revisions.keys()
for x,v in revisions.items():
    assert hashlib.sha256(volume.rec[x]['decl'].encode()).hexdigest()==v['current_sha256']
    assert set(v['callers'].split())=={y for y in g if x in g[y]}
reviewed={(v['supplier'],v['caller']) for v in rows(out/'specialization-uses.tsv') if v['evidence'].strip()}
assert reviewed=={(x,y) for y in g for x in g[y]&limited}
print('Matched all',len(reviewed),'direct applications of the specialized statements.')

# Independent finite check of the curvature identity on all basis elements
# of the symmetric bilinear forms on the three-dimensional exterior square.
indices=range(3)
def bivector(i,j):
    if i==j:return 0,0
    return 3-i-j,1 if (i+1)%3==j else -1
count=0
for a,b in combinations_with_replacement(indices,2):
    def curvature(i,j,k,l):
        p,c=bivector(i,j)
        q,d=bivector(k,l)
        return c*d*int((min(p,q),max(p,q))==(a,b))
    def ric(j,l):return sum(curvature(i,j,i,l) for i in indices)
    tr=sum(ric(j,j) for j in indices)
    for i,j,k,l in product(indices,repeat=4):
        reconstructed=((i==k)*ric(j,l)+(j==l)*ric(i,k)-(i==l)*ric(j,k)-(j==k)*ric(i,l)
                       -Q(tr,2)*((i==k)*(j==l)-(i==l)*(j==k)))
        assert reconstructed==curvature(i,j,k,l)
        count+=1
assert count==486
# Exact scalar comparisons in the chart correction, interpolation, row
# norm estimate, signed FIO bound and low bootstrap.
assert Q(11,4)+Q(1,8)==Q(23,8)<3 and Q(5,2)**2*Q(6,5)<Q(11,4)**2
assert Q(7,6)<=Q(6,5) and 3*Q(1,9)**2<Q(1,2)**2
assert Q(1,6)+Q(1,12)==Q(1,4)
for q,weight in [(3,Q(1,2)),(4,Q(3,4))]:
    assert (1-weight)/2+weight/6==Q(1,q)
assert 2*(3*3+3)==24<=7**2 and 4*7*2*Q(1,112)==Q(1,2)
assert (1+11)*19==228 and 2*19==38
assert 2+4+2==8 and 48*Q(16,15)**2*Q(129,128)==Q(1376,25)<56
assert 128*Q(1,16384)==Q(1,128)
print('Verified',count,'curvature components and the selected rational comparisons.')
