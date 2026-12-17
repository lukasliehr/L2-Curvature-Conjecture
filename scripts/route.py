"""Index the supplied TeX. Only the text before the real endinput line counts."""
from pathlib import Path
import collections, csv, hashlib, re, sys, graphlib
ROOT = Path(__file__).resolve().parents[1]
src = ROOT/'SPLIT-CLEAN'
out = ROOT/'audit'
def rows(f):
    with open(f, encoding='utf8') as fp:
        yield from csv.DictReader(fp, delimiter='\t', quoting=csv.QUOTE_NONE)
def write(name, headers, records):
    with open(out/name,'w',encoding='utf8',newline='') as fp:
        w=csv.writer(fp,delimiter='\t',lineterminator='\n')
        w.writerow(headers.split())
        w.writerows(records)
def verify():
    listed=set()
    for line in (out/'source-blobs.tsv').read_text().splitlines():
        sha,size,name=line.split('\t')
        b=(src/name).read_bytes()
        assert len(b)==int(size) and hashlib.sha1(f'blob {size}\0'.encode()+b).hexdigest()==sha,name
        listed.add(name)
    assert listed=={f.name for f in src.iterdir()}
def clean(s):
    return re.sub(r'(?<!\\)%[^\n]*','',s)
def balanced(s,i):
    level=1
    for m in re.finditer(r'\\[{}]|[{}]',s[i:]):
        if m[0]=='{': level+=1
        if m[0]=='}': level-=1
        if not level: return i+m.end()
    raise ValueError(s[i-30:i+100])
REF = re.compile(r'\\(?:eq|page|auto)?ref\s*\{([^}]+)\}')
LAB = re.compile(r'\\label\s*\{([^}]+)\}')
MATH = re.compile(r'\\mathlib\{([^}]+)\}')
ENV=r'(theorem|proposition|lemma|corollary|definition|remark|claim)'
BLOCK=re.compile(r'\\begin\{'+ENV+r'\}(.*?)\\end\{\1\}',re.S)
SKIP=re.compile(r'(?:\s|%[^\n]*\n)*')
CMD=re.compile(r'\\(uses|openpoint|proofsource)\s*\{')
PROOF=re.compile(r'\\begin\{proof\}.*?\\end\{proof\}',re.S)
def units(s):
    for m in BLOCK.finditer(s):
        start=m.start()
        p=m.end()
        args=[]
        while True:
            i=SKIP.match(s,p).end()
            wrapper=re.match(r'(?:\{\\(?:raggedright|sloppy|small)\s*|\\begin\{sloppypar\}\s*)(?=\\uses)',s[i:i+100])
            if wrapper: i+=wrapper.end()
            a=CMD.match(s,i)
            if not a: break
            p=balanced(s,a.end())
            args.append((a[1],s[i:p]))
            if wrapper:
                z=SKIP.match(s,p).end()
                if s[z:z+1]=='}': p=z+1
                elif s.startswith(r'\end{sloppypar}',z):p=z+len(r'\end{sloppypar}')
        if s[SKIP.match(s,p).end():][:25].startswith('For the boundary formulas'):
            p=s.index(r'\begin{proof}',p)
        proof=PROOF.match(s,SKIP.match(s,p).end())
        if proof:
            p=proof.end()
            while (a:=CMD.match(s,SKIP.match(s,p).end())) and a[1]=='openpoint':
                p=balanced(s,a.end())
                args.append((a[1],s[a.start():p]))
        yield start, p, m.group(), args, proof[0] if proof else ''
def files(folder=src):
    for f in sorted(folder.glob('S[0-9]*.tex')):
        yield f.stem,f.read_text().split('\n\\endinput')[0]+'\n'
def closure(graph,roots):
    stack=list(roots)
    found=set()
    while stack:
        x=stack.pop()
        if x not in found:
            found.add(x)
            stack.extend(graph[x]-found)
    return found
class Corpus:
    def __init__(self,folder=src):
        self.text=dict(files(folder))
        self.rec={}
        self.owner={}
        self.edges={}
        self.names=collections.defaultdict(list)
        self.unnamed=[]
        self.unowned=[]
        for f,s in self.text.items():
            pos=0
            line=1
            for i,j,decl,args,proof in units(s):
                line+=s[pos:i].count('\n')
                pos=i
                labels=LAB.findall(clean(decl))
                if not labels:
                    self.unnamed.append((f,line))
                    continue
                x=labels[0]
                body=clean(s[i:j])
                for a in LAB.findall(body):
                    assert a not in self.owner,(a,x)
                    self.owner[a]=x
                self.rec[x]=dict(f=f,i=i,j=j,line=line,end=line+s[i:j].count('\n'),decl=decl,
                      kind=BLOCK.match(decl)[1],args=args,proof=proof,body=body,
                      size=len(s[i:j].encode()),names=set(MATH.findall(body)))
                for a in MATH.findall(body):
                    self.names[a].append(x)
        for x,r in self.rec.items():
            def refs(s):
                return {self.owner[y] for y in REF.findall(clean(s)) if y in self.owner and self.owner[y]!=x}
            self.edges[x]=refs(r['body'])
            r['uses']=refs(' '.join(t for a,t in r['args'] if a=='uses'))
            r['content']=refs(r['decl']+r['proof'])
            for y in set(REF.findall(r['body']))-self.owner.keys():
                self.unowned.append((x,y))
    def total(self,nodes):
        return sum(self.rec[x]['size'] for x in nodes)
    def report(self):
        meta={r['label']:r for r in rows(src/'labels.tsv') if r['below_main_theorem']}
        assert self.rec.keys()==meta.keys(),(self.rec.keys()-meta.keys(),meta.keys()-self.rec.keys())
        r=self.rec
        g=self.edges
        active=closure(g,['thm:main'])
        upstream={x for x,v in meta.items() if v['below_main_theorem']=='yes'}
        print('units,edges,active,extra,missing,unnamed',len(r),sum(map(len,g.values())),len(active),len(active-upstream),len(upstream-active),self.unnamed)
        print('different',sorted(active-upstream)[:12], sorted(upstream-active)[:12])
        print('unowned',len(self.unowned),'total proofs',sum(bool(v['proof']) for v in r.values()),'no proof',[(x,v['f']) for x,v in r.items() if x in active and not v['proof'] and v['kind'] not in ['definition','remark']][:30])
        print('open',sum(v['body'].count(r'\openpoint') for x,v in r.items() if x in active),'removed',sum(v['body'].count(r'\removedref') for x,v in r.items() if x in active))
        print('mathlib',len(self.names),'total size',self.total(r),'active',self.total(active))
        print('forward',sum(r[x]['f']<r[y]['f'] or (r[x]['f']==r[y]['f'] and r[x]['i']<r[y]['i']) for x in r for y in g[x]))
        print('refs in proof only',sum(len(v['content']-v['uses']) for v in r.values()))
        print('some gap reasons',[(x,v['f']) for x,v in r.items() if r'\removedref' in v['body'] and x in active][:40])
        print('all open',sum(v['body'].count(r'\openpoint') for v in r.values()))
        write('nonstatement-refs.tsv','from target on_route',((x,y,int(x in active)) for x,y in sorted(self.unowned)))
        write('edges.tsv','from requires cited_in_content cited_in_uses',((x,y,int(y in r[x]['content']),int(y in r[x]['uses'])) for x in r for y in sorted(g[x])))
        write('markers.tsv','label source line on_route issue',((x,v['f'],v['line']+v['body'][:m.start()].count('\n'),int(x in active),m[0]) for x,v in r.items() for m in re.finditer(r'\\(?:removedref\{[^}]*\}|openpoint)',v['body'])))
        topo=list(graphlib.TopologicalSorter({x:sorted(g[x]) for x in r if x in active}).static_order())
        depth={}
        for x in topo:
            depth[x]=max([depth[y]+1 for y in g[x]] or [0])
        low=['st:xt-208:preparation-exists','st:main:a-priori']
        regular=low+['st:zp-s208:prefix-estimate']
        single=regular+['st:fe001-1:local','st:fe001-1:cuts','st:fe001-1:integrals','st:ff001-1:exact','st:ff001-1:observer','st:classical-assembly:leaf-data','st:fb206-1:completed-volume','st:a21-intrinsic-recovery:interval','st:fe001-1:background']
        stages=[('low',low),('finite_prefix',regular),('single_order_inputs',single),('assembly',['st:a21-main:assembly']),('full',['thm:main'])]
        reach={a:closure(g,b) for a,b in stages}
        for a,b in reach.items():
            print(a,len(b),self.total(b),'omitted',len(active-b),'added',len(b-active))
        write('targets.tsv','target units bytes missing_from_full extras_vs_full roots',((a,len(reach[a]),self.total(reach[a]),len(active-reach[a]),len(reach[a]-active),' '.join(b)) for a,b in stages))
        write('order.tsv','depth label file start end bytes kind proof direct_inputs '+' '.join(reach)+' title',((depth.get(x,''),x,r[x]['f'],r[x]['line'],r[x]['end'],r[x]['size'],r[x]['kind'],int(bool(r[x]['proof'])),len(g[x]),*(int(x in b) for b in reach.values()),meta[x]['title']) for x in sorted(r,key=lambda x:(depth.get(x,10**6),r[x]['f'],r[x]['line']))))
        print('longest',max(depth.values()))
        print('missed metadata edges',[(x,len(g[x])-1) for x in r if len(g[x])>100][:8])
        print('proof depth',depth['thm:main'])
        write('by-section.tsv','section total '+' '.join(reach)+' active_bytes',((f,len(nodes),*(len(nodes & c) for c in reach.values()),self.total(nodes&active)) for f in sorted({s[:4] for s in self.text}) for nodes in [{x for x,v in r.items() if v['f'][:4]==f}]))
        write('mathlib.tsv','name mentions active_mentions first_active',((k,len(v),len([x for x in v if x in active]),next((x for x in v if x in active),'')) for k,v in sorted(self.names.items())))
if __name__=='__main__':
    verify()
    Corpus().report()
