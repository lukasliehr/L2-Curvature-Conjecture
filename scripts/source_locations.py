"""Find source anchors for all library citations using pinned texts, without elaboration.

A lexical match is a locator, not evidence that the hypotheses of a use hold.
The supplementary tables record manually located generators, aliases and instances.
"""
from route import *
from collections import Counter, defaultdict
from argparse import ArgumentParser
import tarfile
import json

PIN='520045ab14e26149ee970e2e617ca04b09bde5d6'
CORE='v4.32.1'
a=ArgumentParser(description=__doc__)
a.add_argument("archive")
a.add_argument("--core",help="archive of the core source tag, checked against the pinned toolchain")
a.add_argument("--preview",action="store_true",help="show missing or stale rows without updating the index")
options=a.parse_args()
W={v['name']:v for v in rows(out/'working-pin-check.tsv')}
manual={}
def add(k,m,i,note,how):
    if k in manual:
        assert manual[k][:2]==(m,int(i)),(k,manual[k],m,i)
        return
    manual[k]=(m,int(i),note,how)
for v in rows(out/'reader-library.tsv'):
    add(v['name'],v['module'],v['line'],v['evidence'],'reader')
for v in rows(out/'generated-names.tsv'):
    add(v['name'],v['module'],v['line'],v['source_evidence'],'generator')
names={v['original']:v['replacement'] for v in rows(out/'name-changes.tsv')}
names.update({'AbsolutelyContinuousOnInterval.congr':'absolutelyContinuousOnInterval_iff',
              'ClosedSubmodule.innerProductSpace':'Submodule.innerProductSpace'})
for p in sorted(out.glob('locate-*.tsv')):
    for v in rows(p):
        k=names.get(v['name'],v['name'])
        if k not in W and options.preview: continue
        if k in manual:continue
        note=v['evidence']
        if k!=v['name']:
            note='Updated '+v['name']+' to '+k+'. '+note.split('. ',1)[-1]
        add(k,v['module'],v['line'],note,'located')
D=defaultdict(list)
short=defaultdict(list)
ns=re.compile(r'^(?:(?:noncomputable|public)\s+)?(namespace|section|end)\b[ \t]*([\w\'.]*)')
dec=re.compile(r'^(?:(?:noncomputable|public|protected|unsafe|nonrec|partial|local)\s+)*(theorem|lemma|def|abbrev|structure|class|alias|instance|inductive|axiom|opaque|irreducible_def)\s+([\w\'.]+)')
attribute=re.compile(r'^@\[(.*?)\]\s*(?=(?:(?:noncomputable|public|protected|unsafe|nonrec|partial|local)\s+)*(?:theorem|def|lemma|instance|structure|class|alias|abbrev|irreducible_def) )')
def scan(name,s):
    stack=[]
    section=''
    depth=0
    # Ignore comment-only lines, including nested documentation comments.
    for i,line in enumerate(s.splitlines(),1):
        line=line.strip()
        if not line:continue
        if depth or '/-' in line or '-/' in line:
            line0=line
            keep=not depth and not line.startswith('/-')
            for mark in re.finditer(r'/\-|-/|--',line0):
                token=mark[0]
                if token=='--' and depth==0:break
                if token=='/-':depth+=1
                elif token=='-/' and depth:depth-=1
            if not keep:continue
        if line.startswith('@['):line=attribute.sub('',line)
        m=ns.match(line)
        if m:
            kind,k=m.groups()
            if kind=='end':
                if k:
                    ix=next((j for j in reversed(range(len(stack))) if stack[j][1]==k),None)
                    if ix!=None: stack=stack[:ix]
                    elif stack:stack.pop()
                elif stack:stack.pop()
            else:stack.append((kind,k))
            section='.'.join(x for t,x in stack if t=='namespace' and x)
            continue
        m=dec.match(line)
        if m:
            kind,k=m.groups()
            if not k:continue
            full=k[7:] if k.startswith('_root_.') else ((section+'.' if section else '')+k)
            V=(name,i,k,full)
            if full in W:D[full].append(V)
            if k.split('.')[-1] in suffix:short[k.split('.')[-1]].append(V)
suffix={k.split('.')[-1] for k in W}
targets=defaultdict(list)
for k,(m,i,_,_) in manual.items():targets[m].append((i,k))
sources={}
modules=set()
version=False
for core,path in [(False,options.archive),(True,options.core)]:
    if not path:continue
    with tarfile.open(path,'r|gz') as t:
        for f in t:
            prefix,_,file=f.name.partition('/')
            if not f.isfile():continue
            if not core:
                assert prefix.endswith(PIN[:7])
                if file=='lean-toolchain':
                    assert t.extractfile(f).read().decode().strip()=='leanprover/lean4:'+CORE
                    version=True
            elif not prefix.endswith(CORE[1:]):raise ValueError(prefix)
            root='src/Init/' if core else 'Mathlib/'
            if not file.startswith(root) or not file.endswith('.lean'):continue
            name='Core/'+file[4:-5] if core else file[8:-5]
            if core and name not in targets:continue
            s=t.extractfile(f).read().decode()
            if name in targets:
                lines=s.splitlines()
                for i,k in targets[name]:
                    assert 0<i<=len(lines) and lines[i-1].strip(),(k,name,i)
                    sources[k]=(name,i)
            if not core:
                modules.add('Mathlib.'+name.replace('/','.'))
                scan(name,s)
assert version
left=[k for k in W if k not in manual and k not in modules and len(D[k])!=1]
print('Without unique lexical location or source note:',len(left))
for k in left:print(k, W[k]['first'], ' '.join(v[3] for v in short[k.split('.')[-1]][:4]))
stale=set(manual)-W.keys()
missing={k for k in manual.keys()-sources.keys() if options.core or not manual[k][0].startswith('Core/')}
print('Stale',sorted(stale),'Missing lines',sorted(missing))
if options.preview:sys.exit(0)
assert not left and not stale and not missing
kinds=Counter()
def table():
    for k,v in W.items():
        if k in manual:m,i,note,how=manual[k]
        elif k in modules:
            m=k[8:].replace('.','/')
            i,how,note=1,'module','The citation specifies a module.'
        else:
            m,i,raw,_=D[k][0]
            how,note='lexical','Unique declaration line under the reconstructed namespace.'
        kinds[how]+=1
        path=(f'leanprover/lean4/blob/{CORE}/src/'+m[5:]) if m.startswith('Core/') else (f'leanprover-community/mathlib4/blob/{PIN}/Mathlib/'+m)
        yield k,v['mentions'],how,m,i,'https://github.com/'+path+'.lean#L'+str(i),v['first'],note
write('library-locations.tsv','name mentions method module line source first note',table())
print('Source locations',sum(kinds.values()),kinds)
