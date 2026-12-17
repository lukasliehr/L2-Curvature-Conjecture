"""Audit the two independent theorem roots and the second reading selection.

These are structural, source-location and numerical checks, not proof checking.
"""
from route import *
from fractions import Fraction as Q
import argparse, json, tarfile
from functools import lru_cache

a=argparse.ArgumentParser(description=__doc__)
a.add_argument('--archive',help='check direct named library citations against the compressed pinned source')
options=a.parse_args()
index={v['label']:v for v in rows(out/'page-index.tsv')}
g={x:set() for x in index}
for r in rows(out/'working-edges.tsv'):g[r['from']].add(r['requires'])
one,two='thm:main','thm:given-development'
c1,c2=closure(g,[one]),closure(g,[two])
fresh=c2-c1
assert c1|c2==index.keys() and one not in c2 and two not in c1
pruned={v['label'] for v in rows(ROOT/'repairs/readiness/retired.tsv')}
assert not pruned&index.keys()
assert c1|pruned=={r['label'] for r in rows(out/'before-second/unit-hashes.tsv')}
assert fresh=={v['label']for v in rows(out/'given-review.tsv')}
assert all(v['status'] in {'repaired','conditional'} for v in rows(out/'given-review.tsv'))
restored={'st:fe001-1:'+k for k in ('background','waves','graphs','integrals','cuts','local')}
assert restored==fresh&{v['label'] for v in rows(out/'order.tsv')}
assert fresh-restored=={two,'st:fe001-1:first-loss','st:fe001-1:propagation','st:fe001-1:graph-observer'}
low='st:main:a-priori'
conditional='st:zp-s208:prefix-estimate'
local='st:fe001-1:local'
prop='st:fe001-1:propagation'
assert {low,conditional,prop}<=g[two]
assert {local,'st:fe001-1:first-loss','st:fe001-1:integrals','st:fe001-1:cuts','st:a21-intrinsic-recovery:interval','st:classical-assembly:leaf-data'}<=g[prop]
assert {low,'st:fe001-1:graph-observer','st:fe001-1:graphs','st:fe001-1:waves'}<=g[local]
assert not closure(g,[local])&{one,two,prop,conditional,'st:xt-208:higher-choice','st:zp-s208:regular-prefix'}
assert not c2&{'st:main:continuation','st:a21-main:assembly','st:fd208-2:data','st:fd208-2:reach','st:fd208-2:seed'}
assert not closure(g,[low])&{conditional,local,prop,one,two}
assert all(e['cited_in_uses']=='1' for e in rows(out/'working-edges.tsv') if e['from'] in fresh)
@lru_cache(maxsize=32)
def load_lines(f):
    return (ROOT/'manuscript'/(f+'.tex')).read_text().splitlines()
def unit(x):
    v=index[x]
    s='\n'.join(load_lines(v['file'])[int(v['start'])-1:int(v['end'])])
    assert x in LAB.findall(BLOCK.search(s)[0])
    return s
# Freeze the addition of the second theorem separately from later proof repairs.
base={v['label']:v for v in rows(out/'before-readiness/unit-hashes.tsv')}
assert base.keys()==index.keys()|pruned
for r in rows(out/'before-second/unit-hashes.tsv'):
    assert r==base[r['label']]
changed={v['label']:v for v in rows(ROOT/'repairs/readiness/changes.tsv')}
assert changed.keys()<=index.keys() and not {one,two}&changed.keys()
previous={x:set() for x in base}
for v in rows(out/'before-readiness/working-edges.tsv'):previous[v['from']].add(v['requires'])
def h(s):return hashlib.sha256(s.encode()).hexdigest()
for x,r in base.items():
    expected=r['unit_sha256']
    assert h('\n'.join(sorted(previous[x])))==r['dependency_list_sha256'],x
    if x in pruned:continue
    if x in changed:
        v=changed[x]
        assert v['old_hash']==expected!=v['new_hash'] and v['evidence'].strip(),x
        expected=v['new_hash']
    else:
        assert previous[x]==g[x],x
    assert h(unit(x))==expected,x
reader={v['label']:v for v in rows(out/'given-development.tsv')}
stats=json.loads((out/'given-development.json').read_text())
assert hashlib.sha256((ROOT/'output/pdf/given-development.pdf').read_bytes()).hexdigest()==stats['sha256']
assert fresh<=reader.keys()<=c2
chapters={i+1:v.read_text() for i,v in enumerate(sorted((ROOT/'reader/given/chapters').glob('*.tex')))}
assert len(chapters)==stats['chapters'] and len(reader)==stats['units']
for x,v in reader.items():
    assert index[x]['number']==v['number'] and index[x]['page']==v['main_page']
    assert unit(x) in chapters[int(v['chapter'])],x
labels=set(LAB.findall(clean('\n'.join(chapters.values()))))
refs=set(REF.findall(clean('\n'.join(chapters.values()))))
assert refs-labels=={v['label'] for v in rows(out/'given-companion-links.tsv')}
oldinputs=set().union(*(g[x]for x in fresh))-fresh
assert oldinputs<=c1
write('given-inputs.tsv','label number page file start callers',
      ((x,v['number'],v['page'],v['file'],v['start'],' '.join(sorted(y for y in fresh if x in g[y])))
       for x,v in index.items() if x in oldinputs))
schedule=list(rows(out/'completion-order.tsv'))
before=set()
for v in schedule:
    x=v['label']
    assert g[x]<=before and x not in before
    assert (x in fresh)==(v['stage']=='given_development')
    before.add(x)
assert before==index.keys()
write('given-order.tsv','order common_stage label file start end main_page reader_page',
      ((j,v['stage'],x,v['file'],v['start'],v['end'],v['main_page'],reader.get(x,{}).get('reader_page',''))
       for j,v in enumerate((v for v in schedule if v['label']in c2),1) for x in [v['label']]))
uses=collections.defaultdict(list)
for x in sorted(fresh):
    for k in MATH.findall(clean(unit(x))):uses[k].append(x)
notes={v['name']:v['evidence']for v in rows(out/'given-pin-notes.tsv')}
assert notes.keys()==uses.keys(),notes.keys()^uses.keys()
loc={v['name']:v for v in rows(out/'library-locations.tsv')}
if options.archive:
    pending=collections.defaultdict(list)
    for k in uses:pending[loc[k]['module']].append(k)
    with tarfile.open(options.archive,'r|gz') as t:
        for f in t:
            assert f.name.split('/')[0].endswith('520045a')
            if not f.isfile() or not f.name.endswith('.lean'):continue
            module='/'.join(f.name[:-5].split('/')[2:])
            if module not in pending:continue
            lines=t.extractfile(f).read().decode().splitlines()
            for k in pending.pop(module):
                i=int(loc[k]['line'])-1
                name='tprod_fintype' if k=='tsum_fintype' else k.split('.')[-1]
                assert re.search(r"(?<![\w'])"+re.escape(name)+r"(?![\w'])",lines[i]),(k,lines[i])
                if k=='tsum_fintype':assert 'to_additive' in lines[i-1]
    assert not pending
write('given-library.tsv','name mentions module line source callers evidence',
      ((k,len(v),loc[k]['module'],loc[k]['line'],loc[k]['source'],' '.join(sorted(set(v))),notes[k]) for k,v in sorted(uses.items())))
# Small constants used to compare normals, speeds, volumes, and the lattice cover.
assert Q(1,4)-Q(1,100)-Q(5,4)*Q(9,100)**2>Q(1,5)
assert Q(92,101)>Q(1,8) and Q(101,100)**2*8<16
assert (4-Q(1,100))**2>5
assert Q(3,2)*8*Q(101,100)**2<48 and 2*(8+Q(2,48))<20
assert Q(91,100)>Q(1,2) and 5*Q(1,200*48)<1
assert 8+2*2**2==16 and 16*4==64 and 16**3==64**2 and 3*Q(1,2)**2<1
assert 8>2*3 and 10-1>8 and 8-6>1 and 2+6<12-1
report=dict(shared=len(c1&c2),construction=len(c1),given=len(c2),construction_only=len(c1-c2),
            added=len(fresh),restored=len(restored),direct_old_inputs=len(oldinputs),
            direct_library_names=len(uses),direct_library_mentions=sum(map(len,uses.values())),
            new_bytes=sum(len(unit(x).encode()) for x in fresh),
            given_batches=[int(v['batch'])for v in rows(out/'batches.tsv')if v['stage']=='given_development'])
(out/'given-summary.json').write_text(json.dumps(report,indent=2)+'\n')
print(report)
