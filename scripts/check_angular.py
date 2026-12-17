"""Structural and arithmetic regressions for the signed angular review. No proof checking."""
from fractions import Fraction as F
import collections, json, hashlib
from route import ROOT, out, rows, write, verify, closure, src, LAB, MATH, BLOCK, clean

def get_graph(where):
    data={x['label']:x for x in rows(where/'working-order.tsv')}
    graph={x:set() for x in data}
    for v in rows(where/'working-edges.tsv'):
        graph[v['from']].add(v['requires'])
    return data,graph

verify()
prev,pg=get_graph(out/'before-angular')
cur,g=get_graph(out)
idx={v['label']:v for v in rows(out/'page-index.tsv')}
reader={v['label']:v for v in rows(out/'angular-reader.tsv')}
assert idx.keys()==cur.keys() and reader.keys()<=cur.keys()
m='thm:main'
sphere,bootstrap,optical,assembly,domain,prepared,signed,physical,errors,choices,comparison,first=(
    'st:'+x for x in ('p1-sphere:upper','fd152-4:bootstrap','a28-optical-prefix:main',
    'a19-angular-assembly:main','fd147-3:domain','zp-s147:prepared-prefix','p1-signed:theorem',
    'a20-physical-error:estimate','zp-s180:errors','ff208-1:angular','ff136-1:comparison','p1-first:full'))
targets=[sphere,first,comparison,signed,bootstrap,optical,assembly,domain,prepared,physical,errors,choices,m]
cl={x:closure(g,[x]) for x in targets}
sizes=[]
for x in targets:
    bef=closure(pg,[x])
    now=cl[x]
    a=sum(int(prev[k]['bytes']) for k in bef)
    b=sum(int(cur[k]['bytes']) for k in now)
    sizes.append((x,len(bef),len(now),len(bef-now),len(now-bef),a,b,a-b,len(reader.keys()&now)))
write('angular-cost.tsv','root before_units current_units omitted added before_bytes current_bytes saved_bytes in_reader',sizes)
base,base_g=get_graph(out/'before-analytic')
def incremental_cost():
    for x in targets:
        bef,now=closure(base_g,[x]),cl[x]
        a=sum(int(base[k]['bytes']) for k in bef)
        b=sum(int(cur[k]['bytes']) for k in now)
        yield (x,len(bef),len(now),len(bef-now),len(now-bef),a,b,a-b,len(reader.keys()&now))
write('analytic-cost.tsv','root before_units current_units omitted added before_bytes current_bytes saved_bytes in_reader',incremental_cost())
# Check dependency direction, independently of the order in which the book presents its lemmas.
assert not cl[bootstrap]&{optical,assembly,domain,prepared,signed,physical,errors,choices,'st:fd152-4:alignment','st:fd152-4:wave-cuts'}
assert not cl[prepared]&{signed,physical,errors,choices}
assert not cl[signed]&{prepared,domain,errors,choices}
assert {signed,prepared,physical}<=cl[errors] and {errors,domain}<=cl[choices]
assert {bootstrap,optical,assembly}<=cl[domain] and domain in cl[prepared]
assert first in g[comparison] and 'st:a25-tangential:physical-caps' in g[comparison]
assert {'st:fd144-2:'+s for s in ('paired-flux','paired-compact','directed-compact')}<=g[first]
assert {'st:angular:'+s for s in ('sectors','faces','single','products','choices')}<=g['st:p1-pullback:domain']
assert {'st:angular:sign','st:angular:rotations',sphere,first,'st:fd136-3:cross-coarea'}<=cl[signed]
assert not {'st:fd144-2:high-transport','st:zp-s136:prepared-consequences',
            'st:fd144-2:directed-differences','st:a20-fixed-bands:prefix'}&g.keys()
assert 'sc:operator:schur' not in g['st:xb-115:schur']
assert set(cl[sphere])<=reader.keys() and len(cl[sphere])==12
retired={'st:a17-cut-heat:physical','st:aggregation:bands','st:fm144-2:heat-input','st:fd147-3:low-cap'}
assert retired<=base.keys() and not retired&cur.keys()
assert not any(v['file'].startswith(('S142-','S147-03')) for v in cur.values())
assert 'st:angular:pair-bounds' in cl[comparison] and 'st:compact-rays:energy' in cl[domain]
assert sphere not in cl[bootstrap] and sphere not in cl[prepared]
def block(x,where,name):
    text=(where/(name+'.tex')).read_text().split('\n\\endinput')[0]
    return next(b[0] for b in BLOCK.finditer(text) if x in LAB.findall(b[0]))
old={v['label']:v for v in rows(out/'order.tsv')}
for x in (m,signed,optical):
    assert block(x,src,old[x]['file'])==block(x,ROOT/'manuscript',cur[x]['file']),x
# Each reader entry is a complete unit of the main text. Index every direct dependency left outside.
names=collections.defaultdict(list)
piecefiles=sorted((ROOT/'reader/chapters').glob('*.tex'))
assert len(piecefiles)==len({v['chapter'] for v in reader.values()})
pieces={i+1:p.read_text() for i,p in enumerate(piecefiles)}
def unit(x):
    v=idx[x]
    txt=(ROOT/'manuscript'/(v['file']+'.tex')).read_text()
    return '\n'.join(txt.splitlines()[int(v['start'])-1:int(v['end'])])
for x,r in reader.items():
    text=unit(x)
    assert r['number']==idx[x]['number'] and r['main_page']==idx[x]['page']
    assert text in pieces[int(r['chapter'])]
    assert r'\openpoint{' not in clean(text)
    for k in sorted(set(MATH.findall(clean(text)))): names[k].append(x)
pin={v['name']:v for v in rows(out/'working-pin-check.tsv')}
write('angular-mathlib.tsv','name pin_text_status distinct_units reader_labels candidate_locations',
    ((k,pin[k]['status'],len(v),' '.join(v),pin[k]['candidate_locations']) for k,v in sorted(names.items())))
outside=collections.defaultdict(set)
for x in reader:
    for y in g[x]-reader.keys():outside[y].add(x)
write('angular-inputs.tsv','input number main_page file start end reader_users user_labels',
      ((k,idx[k]['number'],idx[k]['page'],v['file'],v['start'],v['end'],len(outside[k]),' '.join(sorted(outside[k])))
       for k,v in cur.items() if k in outside))
write('angular-delta.tsv','label change file start end',
    ((x,'added' if x in g else 'omitted',r['file'],r['start'],r['end'])
     for x in sorted(g.keys()^pg.keys()) for r in [(cur if x in g else prev)[x]]))
# Rational constants, independent of the value of pi. Check the displayed witnesses, not sharpness.
N=F(16,15)
ratio=N**2*F(5,3)
assert ratio==F(256,135)<2
assert 8*(1+ratio)<24
assert 2*24*N**2*F(129,128)==F(1376,25)<56
assert r'56\pi^2 C_P^2' in unit(signed) and r'(1376/25)' in unit('st:p1-pullback:cross')
assert r'K(c,C)&=8\pi(1+C/c)' in unit(sphere)
# Exact coefficient checks for the finite polynomial and mask identities.
for n in (1,2,3,7,13,16,31,64,200):
    A=collections.Counter()
    for k in range(1,n+1):
        A[k]+=k+1
        A[k-1]-=k
    assert A==collections.Counter({n:n+1,0:-1})
    # 1 - (1-x)^2 T_N(x) = x^N + N*x^(N-1)*(1-x).
    diff=collections.Counter({0:1})
    for k in range(1,n):
        diff[k-1]-=k
        diff[k]+=2*k
        diff[k+1]-=k
    assert diff==collections.Counter({n:1-n,n-1:n})
    assert sum(F(k,k) for k in range(1,n))==n-1
for f,report,key in [('angular-reader','angular-reader','sha256'),('curvature-working','summary','pdf_sha256')]:
    assert hashlib.sha256((ROOT/'output/pdf'/(f+'.pdf')).read_bytes()).hexdigest()==json.loads((out/(report+'.json')).read_text())[key]
print('Checked declarations, graph directions, reader text, hashes and arithmetic.')
print(len(reader),'reader units,',len(outside),'external direct inputs,',len(names),'library spellings.')
print('Library text categories',collections.Counter(pin[k]['status'] for k in names))
volume={v['label']:v for v in rows(out/'sphere.tsv')}
assert volume.keys()==cl[sphere]
report=json.loads((out/'sphere.json').read_text())
assert report['external_labels']==0 and report['units']==len(volume)
assert hashlib.sha256((ROOT/'output/pdf/sphere.pdf').read_bytes()).hexdigest()==report['sha256']
small={i+1:p.read_text() for i,p in enumerate(sorted((ROOT/'reader/sphere/chapters').glob('*.tex')))}
for x,v in volume.items():
    assert unit(x) in small[int(v['chapter'])]
    assert v['number']==idx[x]['number'] and v['main_page']==idx[x]['page']
from route import REF
contents=clean('\n'.join(small.values()))
assert not set(REF.findall(contents))-set(LAB.findall(contents))
write('sphere-order.tsv','depth label number page file start end bytes direct_inputs',
    ((v['depth'],x,idx[x]['number'],volume[x]['reader_page'],v['file'],v['start'],v['end'],v['bytes'],' '.join(sorted(g[x])))
        for x,v in cur.items() if x in volume))
print(len(volume),'sphere units, all retained references internal.')

# A reusable proof order. A unit appears exactly once, at the first milestone
# requiring it. Each extra stage carries the full statements cited by that stage.
milestones=[
    ('sphere',sphere),
    ('optical_improvement',bootstrap),
    ('optical_prefix',optical),
    ('angular_assembly',assembly),
    ('signed_hypotheses',domain),
    ('signed_estimate',signed),
    ('radial_pairing','st:normal-lapse:physical-radial:pairing'),
    ('normal_estimate','st:normal-lapse:localized-main'),
    ('preparation',prepared),
    ('cell_errors',physical),
    ('spectral_errors',errors),
    ('common_spacetime','st:registration:common-vacuum:embedding'),
    ('atlas_development','st:a15-common:development'),
    ('reference_buffers','st:a20-reference-buffer:main'),
    ('reference_budgets','st:a20-reference-budgets:main'),
    ('reference_improvement','st:a20-reference-improve:main'),
    ('reference_units','st:a20-reference-unit:existence'),
    ('registered_windows','st:a2-registered-family:windows'),
    ('signed_units',choices),
    ('common_preparation','st:xt-208:preparation-exists'),
    ('low_estimates','st:main:a-priori'),
    ('prefix_estimate','st:zp-s208:prefix-estimate'),
    ('assembly','st:a21-main:assembly'),
    ('main',m),
    ('given_development','thm:given-development')]
claimed=set()
schedule=[]
totals=[]
for stage,root in milestones:
    needed=closure(g,[root])
    extra=needed-claimed
    for x,v in cur.items():
        if x not in extra:continue
        assert g[x]<=claimed,(stage,x,g[x]-claimed)
        claimed.add(x)
        schedule.append((len(claimed),stage,x,v['file'],v['start'],v['end'],idx[x]['page'],reader.get(x,{}).get('reader_page',''),v['bytes']))
    totals.append((stage,root,len(needed),len(needed-extra),len(extra),len(claimed),
                   sum(int(cur[x]['bytes']) for x in extra),len(extra&reader.keys())))
assert claimed==cur.keys()
write('completion-order.tsv','order stage label file start end main_page reader_page bytes',schedule)
write('completion-cost.tsv','stage root reachable reused new cumulative new_bytes new_in_reader',totals)
assert {x for x,v in cur.items() if v['kind'] not in ('definition','remark') and not int(v['proof'])}==set()
from batches import plan
plan()
