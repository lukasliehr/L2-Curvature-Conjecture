"""Reconcile source notes, direct citations and the frozen two-root edition.

The pins and local notes provide textual evidence. No term is checked here.
"""
from route import *
from working import THEOREMS
from collections import Counter,defaultdict
import json
from functools import lru_cache

base=out/'before-readiness'
proofs=ROOT/'repairs/readiness'
def by(folder,filename,key='label'):
    data=list(rows(folder/(filename+'.tsv')))
    d={v[key]:v for v in data}
    assert len(d)==len(data) and all(None not in v for v in data),filename
    return d
def h(s):return hashlib.sha256(s.encode()).hexdigest()
idx=by(out,'working-order')
was=by(base,'working-order')
changes=by(proofs,'changes')
pruned=by(proofs,'retired')
hashes=by(base,'unit-hashes')
reviews=by(out,'review-all')
assert was.keys()==hashes.keys() and idx.keys()==reviews.keys()
assert pruned.keys()==was.keys()-idx.keys() and changes.keys()<=idx.keys()<=was.keys()
assert not set(THEOREMS)&(changes.keys()|pruned.keys())
assert all(v['evidence'].strip() for v in [*changes.values(),*pruned.values()])
@lru_cache(maxsize=32)
def load_lines(f):
    return (ROOT/'manuscript'/(f+'.tex')).read_text().splitlines()
def text(x):
    v=idx[x]
    s='\n'.join(load_lines(v['file'])[int(v['start'])-1:int(v['end'])])
    assert len(s.encode())==int(v['bytes']) and LAB.findall(clean(BLOCK.match(s)[0]))[0]==x,x
    return s
def graph(folder,nodes):
    g={x:set() for x in nodes}
    for r in rows(folder/'working-edges.tsv'):
        assert r['requires'] in nodes
        g[r['from']].add(r['requires'])
    return g
g0,g=graph(base,was),graph(out,idx)
def uses(folder):
    d=defaultdict(Counter)
    for r in rows(folder/'library-uses.tsv'):
        assert r['name'] not in d[r['label']]
        d[r['label']][r['name']]=int(r['mentions'])
    return d
u0,u=uses(base),uses(out)
def fd(links):return h('\n'.join(sorted(links)))
def words(lst):return ' '.join(sorted(lst))
check=[]
for x in was:
    old=hashes[x]
    assert fd(g0[x])==old['dependency_list_sha256'],x
    if x in pruned:continue
    s=text(x)
    assert Counter(MATH.findall(clean(s)))==u[x],x
    if x not in changes:
        assert old['unit_sha256']==h(s) and g[x]==g0[x] and u[x]==u0[x],x
    else:
        d=changes[x]
        assert d['old_hash']==old['unit_sha256']!=d['new_hash']==h(s),x
        assert s==(proofs/d['file']).read_text().strip() and reviews[x]['status']=='repaired',x
        assert reviews[x]['evidence']==d['evidence'],x
    check.append((x,h(s),fd(g[x])))
write('unit-hashes.tsv','label unit_sha256 dependency_list_sha256',check)
def diffs():
    for x in sorted(changes.keys()|pruned.keys()):
        v=idx.get(x,{})
        d=g.get(x,set())
        yield (x,'retired' if x in pruned else 'repaired',was[x]['file'],was[x]['start'],
               v.get('file',''),v.get('start',''),was[x]['bytes'],v.get('bytes',0),
               words(d-g0[x]),words(g0[x]-d),words((u[x]-u0[x]).elements()),words((u0[x]-u[x]).elements()),
               (changes.get(x) or pruned[x])['evidence'])
write('readiness-changes.tsv','label status earlier_file earlier_line file line before_bytes after_bytes added_inputs removed_inputs added_citations removed_citations evidence',diffs())
measures=[]
for v in rows(base/'working-targets.tsv'):
    roots=v['roots'].split()
    before,now=closure(g0,roots),closure(g,roots)
    assert len(before)==int(v['units'])
    if v['target'] in ('construction','given_development','full'):
        assert not (now-before), (v['target'],now-before)
    size=sum(int(idx[x]['bytes']) for x in now)
    measures.append((v['target'],len(before),len(now),len(changes.keys()&now),len(before-now),int(v['bytes'])-size,words(before-now),words(now-before)))
write('readiness-routes.tsv','target before after revised omitted saved_bytes omitted_labels other_inputs',measures)

loc0,loc=(by(d,'library-locations','name') for d in (base,out))
earlier=set().union(*(by(base,p,'name')for p in ['closing-library','given-library']))
unexamined=sorted((n for n in loc0 if n not in earlier and loc0[n]['method'] in ('lexical','module')),
                  key=lambda n:(loc0[n]['module'],int(loc0[n]['line']),n))
notes={}
for k in ('bounds','measure','space','main'):
    for v in rows(out/('deep-'+k+'.tsv')):
        i=int(v['id'])
        assert 1<=i<=len(unexamined) and v['name']==unexamined[i-1]
        assert v['name'] not in notes and v['evidence'].strip()
        assert v['status'] in {'checked','retire','repair'},v
        notes[v['name']]=v
assert notes.keys()==set(unexamined)
def invert(uses):
    d=defaultdict(Counter)
    for x,m in uses.items():
        for k,mult in m.items():d[k][x]+=mult
    return d
pairs0,pairs=invert(u0),invert(u)
assert pairs0.keys()==loc0.keys() and pairs.keys()==loc.keys()
def deep():
    for n in unexamined:
        v=notes[n]
        if v['status']=='retire':assert n not in loc
        edits=pairs0[n].keys()&(pruned.keys()|changes.keys())
        if v['status']!='checked':assert edits,n
        yield (v['id'],n,loc0[n]['source'],len(pairs0[n]),sum(pairs0[n].values()),v['status'],words(edits),
               'retained' if n in loc else 'removed',v['evidence'])
write('source-followup.tsv','id name original_source earlier_callers earlier_mentions finding changed_units citation evidence',deep())
prior=by(out,'closing-library','name')
given=by(out,'given-library','name')
supplement=by(proofs,'new-sources','name')
assert supplement.keys()==loc.keys()-loc0.keys(),supplement.keys()^(loc.keys()-loc0.keys())
resolved=by(proofs,'resolved','id')
assert resolved.keys()=={v['id'] for k,v in notes.items() if k in loc and v['status']=='repair'}
def cover():
    for n,v in loc.items():
        evidence=v['note']
        src=v['source']
        method=v['method']
        if n in supplement:
            a=supplement[n]
            assert a['module']==v['module'] and a['line']==v['line']
            evidence=a['evidence']
            scope='new'
        elif n in notes:
            a=notes[n]
            evidence=resolved.get(a['id'],a)['evidence']
            scope='followup'
        elif n in given or n in prior:
            a=given[n] if n in given else prior[n]
            evidence=a['evidence']
            src=a['source']
            scope='given' if n in given else 'closing'
        else:
            assert method in ('reader','located','generator'),n
            scope=method
        assert src.startswith('https://github.com/') and evidence.strip() and 'Unique declaration line' not in evidence,n
        assert sum(pairs[n].values())==int(v['mentions']),n
        yield (n,scope,method,v['module'],src.rsplit('#L',1)[1],src,len(pairs[n]),v['mentions'],words(pairs[n]),evidence)
complete=list(cover())
write('foundation-review.tsv','name review location_method module line source callers_count mentions callers evidence',complete)
summary=dict(previous_units=len(was),current_units=len(idx),revised=len(changes),retired=len(pruned),
             identical=len(idx)-len(changes),earlier_names=len(loc0),names=len(loc),removed_names=len(loc0.keys()-loc.keys()),
             added_names=len(supplement),pairs=sum(map(len,pairs.values())),mentions=sum(int(v['mentions']) for v in loc.values()),
             followup_names=len(notes),followup_findings=Counter(v['status'] for v in notes.values()),
             followup_pairs=sum(len(pairs0[n]) for n in notes),followup_mentions=sum(int(loc0[n]['mentions']) for n in notes),
             by_method=Counter(r[2] for r in complete),by_review=Counter(r[1] for r in complete))
(out/'readiness.json').write_text(json.dumps(summary,indent=2)+'\n')
print(summary)

# Distinguish changes in declarations from changes to the attached proof or
# reference list. Include all consumers for rechecking any change of scope.
decl0=by(base,'declarations')
assert decl0.keys()==was.keys()
old_decl={x:v['declaration_hash'] for x,v in decl0.items()}
current_decl={x:h(BLOCK.match(text(x))[0]) for x in idx}
modified={x for x in idx if current_decl[x]!=old_decl[x]}
assert modified<=changes.keys() and not modified&set(THEOREMS)
callers=defaultdict(set)
for x,ds in g.items():
    for y in ds:callers[y].add(x)
groups={
    'specialization':{
        'sc:fio:prepared-applicability','sc:harmonic:chart-compactness',
        'st:fd019-1:inverse-coefficients','st:fd019-1:inverse-stability',
        'st:fd019-1:transition-w34','st:fio-b:coarea'},
    'wider scope':{'st:fm005-1:classical-weak','st:fd011-1:schwartz-coordinates'},
    'stronger conclusion':{'st:global-maximal:a-priori'},
    'estimate or parameter choice':{
        'st:fd028-1:homogeneous-high','st:fd195-2:harmonic-cap','st:fd195-2:physical',
        'st:fd195-2:low-choices','st:fd195-2:parameters','st:zp-s147:prefix-data'},
    'domain or hypothesis':{
        'st:initial-symbol:bg-finite-functions','st:initial-phase:background',
        'st:fio-a:background','st:fio-a:determinant','st:heat-a:background',
        'st:fd084-2:series','st:low-reference:bootstrap','st:fm179-2:provisional-data',
        'st:main-apriori-input:background'},
    'reference or heading':{
        'st:initial-diagonal:cap-integration-facts','st:initial-paired:inputs-def',
        'st:fm086-1:scale-pair','st:fd013-2:lapse-order','st:paracont-b:plane',
        'st:paracont-b:rotations','st:fm207-1:chart-coefficients',
        *('st:classical-lapse:'+s for s in ('connection-variation','energy-space',
          'interpolation','jet-property','jets','lapse-energy','recovery-step','source-bounds'))}}
categories={x:name for name,ids in groups.items()for x in ids}
assert categories.keys()==modified and sum(map(len,groups.values()))==len(modified),categories.keys()^modified
for x in groups['specialization']:
    assert callers[x],x
write('declaration-changes.tsv','label change file line earlier_sha256 current_sha256 callers_count callers evidence',
      ((x,categories[x],idx[x]['file'],idx[x]['start'],old_decl[x],current_decl[x],
        len(callers[x]),words(callers[x]),changes[x]['evidence'])for x in sorted(modified)))
print('Edited declaration blocks',len(modified),Counter(categories.values()))
expected={(x,y) for x in groups['specialization'] for y in callers[x]}
verified=set()
checks=[]
for v in rows(proofs/'specialization-uses.tsv'):
    x,y=v['supplier'],v['caller']
    assert (x,y) not in verified and v['evidence'].strip()
    verified.add((x,y))
    checks.append((x,y,idx[y]['file'],idx[y]['start'],v['evidence']))
assert expected==verified,expected^verified
write('specialization-uses.tsv','supplier caller file line evidence',checks)
print('Caller checks for the six specializations:',len(verified))
