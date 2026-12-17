"""Reconcile the reader's library notes by exact citation spelling, optionally checking source locations.
The line anchors can be attributes, generated names or a parent class field. A module links to line 1.
"""
import argparse, tarfile, re
from collections import defaultdict, Counter
from route import out, rows, write

PIN='520045ab14e26149ee970e2e617ca04b09bde5d6'
CORE='v4.32.1'
args=argparse.ArgumentParser(description=__doc__)
args.add_argument('--archive',help='check module paths and line numbers against the compressed mathlib snapshot')
args.add_argument('--core',action='store_true',help='verify two core lines at the tag required by that snapshot over HTTPS')
options=args.parse_args()
inventory={v['name']:v for v in rows(out/'angular-mathlib.tsv')}
sphere={v['name']:v for v in rows(out/'sphere-library.tsv')}
evidence={}
for p in sorted(out.glob('pins-*.tsv')):
    for v in rows(p):
        key=v['name']
        assert key not in evidence,(key,p)
        assert v['evidence'].strip() and int(v['line'])>0 and v['module']
        evidence[key]=v
assert inventory.keys()==evidence.keys(),(inventory.keys()-evidence.keys(),evidence.keys()-inventory.keys())
modules=defaultdict(list)
types=Counter()
records=[]
for k,v in sorted(evidence.items()):
    m,i=v['module'],v['line']
    raw=inventory[k]
    if m.startswith('Core/'):
        kind='core'
        url=f'https://github.com/leanprover/lean4/blob/{CORE}/src/{m[5:]}.lean#L{i}'
    else:
        kind='module' if k.startswith('Mathlib.') else 'mathlib'
        if kind=='module':
            assert m==k[len('Mathlib.'):].replace('.','/') and i=='1'
        url=f'https://github.com/leanprover-community/mathlib4/blob/{PIN}/Mathlib/{m}.lean#L{i}'
    if k in sphere:
        assert url==sphere[k]['pinned_source'],(k,url,sphere[k]['pinned_source'])
    types[kind]+=1
    modules[m].append((int(i),k))
    records.append((k,kind,m,i,url,v['evidence'],raw['distinct_units'],raw['reader_labels']))
assert sphere.keys()<=inventory.keys()
if options.archive:
    # These names are produced by attributes on a differently named declaration.
    generated={
        'Finset.sum_add_distrib':'prod_mul_distrib','Finset.sum_le_sum':"prod_le_prod'",
        'Fintype.sum_equiv':'prod_equiv','Fintype.sum_bool':'prod_bool',
        'Fintype.sum_prod_type':'prod_prod_type','ENNReal.holderTriple_iff':'HolderTriple',
        'abs_of_nonneg':'mabs_of_one_le','le_of_abs_le':'le_of_mabs_le',
        'norm_sub_le':'norm_div_le','norm_sub_rev':'norm_div_rev'}
    pending={m for m in modules if not m.startswith('Core/')}
    found_version=False
    with tarfile.open(options.archive,'r|gz') as archive:
        for f in archive:
            prefix,_,file=f.name.partition('/')
            assert prefix.endswith(PIN[:7])
            if not f.isfile():continue
            if file=='lean-toolchain':
                assert archive.extractfile(f).read().decode().strip()=='leanprover/lean4:'+CORE
                found_version=True
            if not file.startswith('Mathlib/') or not file.endswith('.lean'):continue
            m=file[8:-5]
            if m not in pending:continue
            lines=archive.extractfile(f).read().decode().splitlines()
            for i,k in modules[m]:
                assert 1<=i<=len(lines) and lines[i-1].strip(),(k,m,i)
                if not k.startswith('Mathlib.'):
                    token=generated.get(k,k.split('.')[-1])
                    assert re.search(r"(?<![\w'])"+re.escape(token)+r"(?![\w'])",lines[i-1]),(k,m,i,lines[i-1])
            pending.remove(m)
    assert found_version and not pending,pending
if options.core:
    from urllib.request import urlopen
    for m in modules:
        if not m.startswith('Core/'):continue
        assert m in {'Core/Init/Data/Nat/Div/Basic','Core/Init/Prelude'}
        raw=f'https://raw.githubusercontent.com/leanprover/lean4/{CORE}/src/{m[5:]}.lean'
        with urlopen(raw,timeout=20) as response:
            lines=response.read().decode().splitlines()
        for i,k in modules[m]:
            assert re.search(r'theorem (?:Nat\.)?'+re.escape(k.split('.')[-1])+r'\b',lines[i-1]),(k,i)
write('reader-library.tsv','name source module line pinned_source evidence distinct_units reader_labels',records)
print('Citations with a location and use note',len(records),dict(types),'including',len(sphere),'in the sphere argument')
