"""Rebuild the four volumes in a temporary directory and test TeX excerpt selection."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import zipfile
from route import ROOT, out, rows, verify

args=argparse.ArgumentParser(description=__doc__)
args.add_argument('--readers-only',action='store_true',help='skip typesetting the large companion volume')
options=args.parse_args()
verify()

def check_files(folder):
    expected=set()
    for line in (folder/'SHA256SUMS').read_text().splitlines():
        sha,path=line.split('  ',1)
        assert path not in expected
        expected.add(path)
        content=(folder/path).read_bytes()
        assert hashlib.sha256(content).hexdigest()==sha,path
        if path!='README.md':
            assert content==(ROOT/path).read_bytes(),path
    assert {p.relative_to(folder).as_posix() for p in folder.rglob('*') if p.is_file()}==expected|{'SHA256SUMS'}
    print('Verified',len(expected),'archive checksums and correspondence to working files.')

def check_excerpts(folder):
    def extract(*options):
        return subprocess.check_output([sys.executable,'scripts/extract.py',*options],cwd=folder,text=True)
    def labels(text):
        return re.findall(r'^% (\S+)  .* lines ',text,re.M)
    def check_range(a,b):
        chosen=order[a-1:b]
        inputs={e['requires'] for e in edges if e['from'] in chosen}-set(chosen)
        result=labels(extract('--steps',str(a),str(b),'--inputs'))
        assert set(result[:len(inputs)])==inputs and result[len(inputs):]==chosen

    signed=extract('st:p1-signed:theorem','--closure','--after','st:p1-pullback:domain',
                   '--after','st:p1-sphere:upper')
    want={r['label'] for r in rows(out/'signed-review.tsv')}-{r['label'] for r in rows(out/'sphere-order.tsv')}
    assert len(labels(signed))==len(want) and set(labels(signed))==want
    schedule=list(rows(folder/'audit/completion-order.tsv'))
    order=[v['label'] for v in schedule]
    costs={v['stage']:v for v in rows(folder/'audit/completion-cost.tsv')}
    edges=list(rows(folder/'audit/working-edges.tsv'))
    for stage in ('sphere','signed_estimate','given_development'):
        hi=int(costs[stage]['cumulative'])
        lo=hi-int(costs[stage]['new'])+1
        chapter=extract('--stage',stage)
        assert chapter==extract('--steps',str(lo),str(hi))
        assert labels(chapter)==order[lo-1:hi]
        if stage=='sphere':assert chapter==extract('st:p1-sphere:upper','--closure')
        check_range(lo,min(hi,lo+8))
        check_range(max(lo,hi-3),hi)
    given=extract('thm:given-development','--closure','--after','thm:main')
    assert set(labels(given))=={r['label'] for r in rows(folder/'audit/given-review.tsv')}
    assert set(labels(given))==set(labels(extract('--stage','given_development')))
    set_of_given=set(labels(extract('thm:given-development','--closure')))
    assert 'thm:main' not in set_of_given
    assert [v['label'] for v in rows(folder/'audit/given-order.tsv')]==[x for x in order if x in set_of_given]
    check_range(len(order),len(order))
    groups=list(rows(folder/'audit/batches.tsv'))
    assert [x for g in groups for x in g['labels'].split()]==order
    ids={x:int(g['batch']) for g in groups for x in g['labels'].split()}
    groupsets={int(g['batch']):set() for g in groups}
    step={x:i for i,x in enumerate(order)}
    for e in edges:
        x,y=e['from'],e['requires']
        assert step[y]<step[x]
        if ids[x]!=ids[y]:groupsets[ids[x]].add(ids[y])
    for g in groups:assert sorted(groupsets[int(g['batch'])])==list(map(int,g['earlier_batches'].split()))
    # Verify the byte accounting from the actual TeX at every cut.
    from batches import excerpt
    idx={v['label']:v for v in rows(folder/'audit/working-order.tsv')}
    from functools import lru_cache
    @lru_cache(maxsize=32)
    def source(name):return (folder/'manuscript'/(name+'.tex')).read_text().splitlines()
    def nbytes(x,short):
        v=idx[x]
        return len(excerpt(v,source(v['file']),short).encode())
    body={x:nbytes(x,False) for x in idx}
    decl={x:nbytes(x,True) for x in idx}
    direct={x:set() for x in idx}
    for v in edges:direct[v['from']].add(v['requires'])
    totals=json.loads((folder/'audit/batch-summary.json').read_text())
    actual=0
    for g in groups:
        selected=set(g['labels'].split())
        needed=set().union(*(direct[x] for x in selected))-selected
        printed=sum(body[x] for x in selected)
        cost=printed+sum(decl[x] for x in needed)
        assert len(needed)==int(g['inputs']) and printed==int(g['body_bytes']) and cost==int(g['total_bytes'])
        if printed>totals['body_limit'] or cost>totals['with_inputs_limit']:
            assert len(selected)==1 and g['oversize']=='1'
        actual+=cost
    assert actual==totals['batched_with_inputs_bytes']<=totals['fixed_order_bytes']
    print('Verified excerpt cost and prerequisite lists for all',len(groups),'batches.')
    for g in [groups[0],groups[len(groups)//2],groups[-1],max(groups,key=lambda g:int(g['total_bytes']))]:
        for suffix,key in [((),'body_bytes'),(('--inputs',),'total_bytes')]:
            txt=extract('--batch',g['batch'],*suffix)
            assert len(txt.encode())==int(g[key])
            assert txt==extract('--steps',g['first'],g['last'],*suffix)
    assert '% library ' in extract('--batch',groups[0]['batch'],'--library')
    annotated=extract('st:fm025-1:schwartz-seminorms','--hypotheses')
    assert '% library schwartz_withSeminorms ' in annotated and '% source note ' in annotated
    assert {v['name'] for v in rows(folder/'audit/foundation-review.tsv')}=={v['name'] for v in rows(folder/'audit/library-locations.tsv')}
    assert labels(extract('--steps','1',str(len(order))))==order
    print('Read all',len(order),'steps. Checked stages, prior results and deduplication.')

def build(folder,subdirectory,name,report):
    cwd=folder/subdirectory
    expected=json.loads((out/(report+'.json')).read_text())['pages']
    for _ in range(4):
        p=subprocess.run(['pdflatex','-interaction=nonstopmode','-halt-on-error',name+'.tex'],
                         cwd=cwd,stdout=subprocess.PIPE)
        assert p.returncode==0,p.stdout[-1200:]
        log=(cwd/(name+'.log')).read_text(errors='replace')
        if not re.search(r'Warning:|Rerun to get|Label\(s\)',log):break
    assert not re.search(r'Warning:|Rerun to get|Overfull|Missing character|LaTeX Error|^!',log,re.M)
    pages=int(re.findall(r'Output written on .*?\((\d+) pages',log.replace('\n',''))[-1])
    assert pages==expected,(name,pages,expected)
    print('Built',name,'from the archive,',pages,'pages.')

with tempfile.TemporaryDirectory() as d:
    folder=Path(d)
    with zipfile.ZipFile(ROOT/'output/curvature-tex.zip') as z:
        assert not any(e.endswith('.lean') for e in z.namelist())
        assert len(z.namelist())==len(set(z.namelist()))
        z.extractall(folder)
    check_files(folder)
    check_excerpts(folder)
    subprocess.run([sys.executable,'scripts/check_foundations.py'],cwd=folder,check=True)
    assert (folder/'audit/starting-points.tsv').read_bytes()==(out/'starting-points.tsv').read_bytes()
    build(folder,'reader/given','given-development','given-development')
    build(folder,'reader/sphere','sphere','sphere')
    build(folder,'reader','angular-reader','angular-reader')
    if not options.readers_only:build(folder,'manuscript','main','summary')
