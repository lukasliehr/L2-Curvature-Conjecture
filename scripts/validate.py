"""Reconcile the reports with the original snapshot, revised dependency graph and TeX build."""
from route import *
from working import work, THEOREMS
from pdfpages import align_pages
from collections import Counter
import json

verify()
current={r['label']:r for r in rows(out/'working-order.tsv')}
old={r['label']:r for r in rows(out/'order.tsv')}
orig={r['label'] for r in rows(src/'labels.tsv') if r['below_main_theorem']=='yes'}
assert orig=={x for x,v in old.items() if v['full']=='1'}
reviews={}
for report in ('bootstrap','assembly','reference','transfer'):
    for row in rows(out/(report+'.tsv')):
        x=row['label']
        assert x not in reviews and row['evidence'].strip() and row['status']
        reviews[x]=(report,row['status'],row['evidence'])
pending=list(rows(out/'upstream-pending.tsv'))
assert len(pending)==142==len(reviews) and {r['statement'] for r in pending}==reviews.keys()
for row in pending:
    assert old[row['statement']]['file']==row['split_file']
    s=(src/(row['split_file']+'.tex')).read_text().splitlines()
    assert r'\label{'+row['statement']+'}' in s[int(row['line'])-1]
write('pending-review.tsv','label source line report status retained revised_file revised_start evidence',
      ((x,v['split_file'],v['line'],reviews[x][0],reviews[x][1],int(x in current),current.get(x,{}).get('file',''),current.get(x,{}).get('start',''),reviews[x][2]) for v in pending for x in [v['statement']]))
graph={x:set() for x in current}
for e in rows(out/'working-edges.tsv'):
    x,y=e['from'],e['requires']
    assert int(current[x]['depth'])>int(current[y]['depth'])
    graph[x].add(y)
assert closure(graph,THEOREMS)==current.keys()
low=['st:xt-208:preparation-exists','st:main:a-priori']
higher=low+['st:zp-s208:prefix-estimate']
groups=[('signed_error',['st:p1-signed:theorem']),('reference',['st:a20-reference-unit:existence']),('low',low),('finite_prefix',higher),('assembly',['st:a21-main:assembly']),('construction',[THEOREMS[0]]),('given_development',[THEOREMS[1]]),('full',THEOREMS)]
targets=[]
def weight(a):return sum(int(current[x]['bytes']) for x in a)
for k,roots in groups:
    nodes=closure(graph,roots)
    targets.append((k,len(nodes),weight(nodes),len(current)-len(nodes),' '.join(roots)))
write('working-targets.tsv','target units bytes excluded_vs_full roots',targets)
# Order-only reduction. A citation concealed by a longer path may still be mathematically needed.
anc={}
pos={x:i for i,x in enumerate(current)}
reduced=[]
for x in current:
    reached=0
    for y in sorted(graph[x],key=lambda y:-pos[y]):
        if reached & (1<<pos[y]):continue
        reduced.append((x,y))
        reached |= (1<<pos[y])|anc[y]
    anc[x]=reached
    assert all((reached>>pos[y])&1 for y in graph[x])
write('scheduling-edges.tsv','from requires',reduced)
pin={v['name']:v for v in rows(out/'working-pin-check.tsv')}
actual={v['name']:v for v in rows(out/'working-mathlib.tsv')}
assert actual.keys()==pin.keys()
assert all(actual[x]['mentions']==pin[x]['mentions'] for x in actual)
notes={v['name']:v for v in rows(out/'generated-names.tsv')}
assert {x for x,v in pin.items() if v['status']=='token-missing'}==notes.keys()
upstream=set((out/'upstream-mathlib-review.txt').read_text().splitlines())
assert not upstream & actual.keys()
orig_names={v['name']:v for v in rows(out/'mathlib.tsv')}
write('upstream-names-outcome.tsv','original snapshot_mentions on_original_route working_mentions',((x,orig_names.get(x,{}).get('mentions',0),orig_names.get(x,{}).get('active_mentions',0),actual.get(x,{}).get('mentions',0)) for x in sorted(upstream)))
wtext={k:s for k,s in files(work)}
usr=Counter(y for ys in graph.values() for y in ys)
write('section-coverage.tsv','section units size_bytes scheduled_inputs pending_reviewed kept_from_pending removed_from_full',((sec,len(S),weight(S),sum(1 for x,y in reduced if x in S),sum(1 for x in reviews if old[x]['file'][:4]==sec),len(S&reviews.keys()),sum(1 for x in orig-current.keys() if old[x]['file'][:4]==sec)) for sec in sorted({v['file'][:4] for v in old.values()}) for S in [{x for x,v in current.items() if v['file'][:4]==sec}]))
pdf=ROOT/'output/pdf/curvature-working.pdf'
log=(ROOT/'tmp/pdfs/main.log').read_text(errors='replace')
aux=(ROOT/'tmp/pdfs/main.aux').read_text(errors='replace')
assert pdf.exists() and pdf.read_bytes()==(ROOT/'tmp/pdfs/main.pdf').read_bytes()
assert not re.search(r'undefined references|multiply defined|Missing character|Overfull|Rerun to get|Label\(s\) may have changed|LaTeX Error|^!',log,re.M)
pages=int(re.search(r'Output written on .*?\((\d+) pages',log)[1])
labels={x:(n,p) for x,n,p in re.findall(r'\\newlabel\{([^}]+)\}\{\{([^{}]*)\}\{(\d+)\}',aux)}
assert current.keys()<=labels.keys(),current.keys()-labels.keys()
align_pages(labels,aux,pdf,current)
titles={}
for line in aux.splitlines():
    m=re.match(r'\\newlabel\{([^}]+)\}\{\{[^{}]*\}\{\d+\}\{',line)
    if m and m[1] in current:
        titles[m[1]]=line[m.end():balanced(line,m.end())-1].strip()
assert titles.keys()==current.keys()
write('page-index.tsv','label number page file start end depth citations title',((x,*labels[x],v['file'],v['start'],v['end'],v['depth'],usr[x],titles[x]) for x,v in sorted(current.items(),key=lambda z:(z[1]['file'],int(z[1]['start'])))))
summary=dict(files=len(list(src.iterdir())),source_bytes=sum(p.stat().st_size for p in src.iterdir()),source_units=len(old),source_active=len(orig),source_active_bytes=sum(int(old[x]['bytes']) for x in orig),working_units=len(current),working_active_bytes=weight(current),working_files=len(wtext),working_tex_bytes=sum(p.stat().st_size for p in work.glob('*.tex')),removed=len(orig-current.keys()),new=len(current.keys()-orig),depth=max(int(v['depth']) for v in current.values()),citations=sum(map(len,graph.values())),scheduling_edges=len(reduced),old_pending=len(reviews),retained_pending=len(current.keys()&reviews.keys()),old_flags=len(upstream),working_mathlib=len(actual),pin=Counter(v['status'] for v in pin.values()),pages=pages,pdf_sha256=hashlib.sha256(pdf.read_bytes()).hexdigest(),tex_warnings=log.count('Warning:'),proof_environments=sum(int(v['proof']) for v in current.values()),tex_sections=sum(s.count(r'\section{') for s in wtext.values()),patches=sum(len(list(rows(p))) for p in (ROOT/'repairs').glob('*/apply.tsv')))
(out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
