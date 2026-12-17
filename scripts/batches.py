"""Plan whole-argument excerpts in dependency order, charging repeated declarations.

The objectives are actual bytes printed by extract.py --inputs, then the
number of batches. Compare several orders. For each fixed order find an
optimal contiguous segmentation under the two declared limits. Also move
whole units between groups when direct inputs overlap. This last step is
a local search inside each stage, not a proof of global optimality.
"""
from route import ROOT, out, BLOCK, MATH, LAB, rows, write, clean
from collections import defaultdict, Counter
import heapq
import re
import json
from functools import lru_cache

BODY=24576
TOTAL=98304
def excerpt(row,lines,decl=False):
    a,b=int(row['start']),int(row['end'])
    s='\n'.join(lines[a-1:b])
    m=BLOCK.search(s)
    assert m and row['label'] in LAB.findall(m.group())
    head=f"% {row['label']}  {row['file']}.tex  lines {a}--{b}\n"
    text=m.group() if decl else s
    # Two referenced identities are proved inside a longer proof, and one
    # constraint display lives in the introduction. Preserve these in context.
    eq=re.compile(r'\\begin\{equation\}.*?\\end\{equation\}',re.S)
    if row['label']=='def:maximal-data' and not decl:
        extra=next(e[0] for e in eq.finditer('\n'.join(lines)) if 'KRS:const' in LAB.findall(e[0]))
        text='% Vacuum constraints from the introduction\n'+extra+'\n'+text
    if decl and row['label'] in ('st:initial-error-trace:H2-operator','st:low:pieces'):
        key='st:fm146-1:radial-integral' if row['label']!='st:low:pieces' else 'st:fm153-1:low-moments'
        e=next(e for e in eq.finditer(s) if key in LAB.findall(e[0]))
        left=e.start() if row['label']!='st:low:pieces' else s.rindex('For $m=1,2$',0,e.start())
        text+='\n% Cited identity inside this proof\n'+s[left:e.end()]
    return head+text+'\n\n'

def plan():
    units={v['label']:v for v in rows(out/'working-order.tsv')}
    graph={x:set() for x in units}
    users=defaultdict(set)
    for r in rows(out/'working-edges.tsv'):
        graph[r['from']].add(r['requires'])
        users[r['requires']].add(r['from'])
    # Reconstruct each milestone set independently of any previous local reordering.
    template={v['label']:v for v in rows(out/'completion-order.tsv')}
    stages={v['stage']:[] for v in rows(out/'completion-cost.tsv')}
    assert template.keys()==units.keys()
    for x in units:stages[template[x]['stage']].append(x)
    body,dep={},{}
    @lru_cache(maxsize=24)
    def lines(name):
        return (ROOT/'manuscript'/(name+'.tex')).read_text().splitlines()
    def source(x):
        return units[x]['file'],int(units[x]['start'])
    mrefs=[]
    provided={}
    referenced={}
    for x in sorted(units,key=source):
        r=units[x]
        full=excerpt(r,lines(r['file']))
        body[x]=len(full.encode())
        decl=excerpt(r,lines(r['file']),True)
        dep[x]=len(decl.encode())
        from route import REF
        provided[x]=set(LAB.findall(clean(decl)))
        referenced[x]=set(REF.findall(clean(full)))-set(LAB.findall(clean(full)))
        for s,q in sorted(Counter(MATH.findall(clean(full))).items()):mrefs.append((x,s,q))
    for x in units:
        missing=referenced[x]-set().union(*(provided[y] for y in graph[x]))
        assert not missing,(x,missing)
    count=Counter()
    for x,s,q in mrefs:count[s]+=q
    assert count==Counter({v['name']:int(v['mentions']) for v in rows(out/'working-mathlib.tsv')}),count
    write('library-uses.tsv','label name mentions',mrefs)

    def alternative(order,mode):
        if mode=='depth':return order
        group=set(order)
        if mode=='source':
            need={x:len(graph[x]&group) for x in order}
            available=[(source(x),x) for x in order if not need[x]]
            heapq.heapify(available)
            result=[]
            while available:
                _,x=heapq.heappop(available)
                result.append(x)
                for y in users[x]&group:
                    need[y]-=1
                    if not need[y]:heapq.heappush(available,(source(y),y))
        else:
            visited=set()
            result=[]
            def visit(x):
                if x in visited:return
                visited.add(x)
                for y in sorted(graph[x]&group,key=source,reverse=mode=='reverse'):visit(y)
                result.append(x)
            for x in reversed(order):visit(x)
        assert set(result)==group and len(result)==len(group)
        return result

    def segment(order):
        # dp[i] stores bytes, number of batches and the preceding cut for the first i units.
        dp=[(0,0,None)]
        for end in range(1,len(order)+1):
            best=None
            volume=cost=0
            refs=set()
            for a in range(end-1,-1,-1):
                x=order[a]
                volume+=body[x]
                if x in refs:
                    refs.remove(x)
                    cost-=dep[x]
                for y in graph[x]-refs:
                    # Each input precedes x, so none can lie strictly to its right.
                    refs.add(y)
                    cost+=dep[y]
                if a<end-1 and (volume>BODY or volume+cost>TOTAL):break
                step=(dp[a][0]+volume+cost,dp[a][1]+1,a)
                if best is None or step<best:best=step
            dp.append(best)
        end=len(order)
        parts=[]
        while end>0:
            a=dp[end][2]
            parts.append(order[a:end])
            end=a
        return dp[-1][:2],list(reversed(parts))

    def regroup(initial):
        # Move one entire unit within a milestone. Arriving in an earlier
        # group it goes last, so every supplier can be in that group or
        # earlier. Going later, put it first, before any users there.
        score,parts=initial
        for sweep in range(8):
            direction=1 if sweep%2==0 else -1
            groups=[list(v) for v in parts]
            place={x:i for i,group in enumerate(groups) for x in group}
            def price(group):
                size=sum(body[t] for t in group)
                outside=set().union(*(graph[t] for t in group))-set(group)
                return size,sum(dep[t] for t in outside),outside
            costs=[price(group) for group in groups]
            for x in list(place)[::direction]:
                i=place[x]
                if body[x]>BODY:continue
                lo=max([0]+[place[y] for y in graph[x] if y in place])
                hi=min([len(groups)-1]+[place[y] for y in users[x] if y in place])
                if lo==hi:continue
                after=groups[i].copy()
                after.remove(x)
                left=price(after)
                assert not after or len(after)==1 or sum(left[:2])<=TOTAL
                saved=costs[i][1]-left[1]
                best=(0,0,0,i)
                for j in range(lo,hi+1):
                    if i==j or not groups[j] or costs[j][0]+body[x]>BODY:continue
                    size,charged,external=costs[j]
                    extra=sum(dep[y] for y in graph[x] if y not in external and y not in groups[j])
                    if x in external:extra-=dep[x]
                    if size+body[x]+charged+extra>TOTAL:continue
                    candidate=(saved-extra,int(not after),-abs(i-j),j)
                    if candidate>best:best=candidate
                j=best[-1]
                if i==j:continue
                place[x]=j
                groups[i]=after
                costs[i]=left
                if j<i:groups[j].append(x)
                else:groups[j].insert(0,x)
                costs[j]=price(groups[j])
            order=[x for group in groups for x in group]
            current,parts=segment(order)
            assert current<=score
            if current==score:break
            score=current
        return score,parts

    result=[]
    seq=[]
    pos={}
    comparisons=[]
    for stage,order in stages.items():
        modes=['depth'] if stage=='sphere' else ['depth','source','forward','reverse']
        choices={mode:segment(alternative(order,mode)) for mode in modes}
        how=min(modes,key=lambda mode:choices[mode][0])
        if stage!='sphere':
            choices['regroup']=min((regroup(choices[k]) for k in modes), key=lambda v:v[0])
            modes.append('regroup')
            how=min(modes,key=lambda mode:choices[mode][0])
        score,groups=choices[how]
        comparisons.append((stage,how,*[choices.get(m,[['']])[0][0] for m in ['depth','source','forward','reverse','regroup']],score[0]))
        sofar=0
        for group in groups:
            n=len(result)+1
            first=len(seq)+1
            volume=sum(body[x] for x in group)
            external=set().union(*(graph[x] for x in group))-set(group)
            pre=sorted({pos[x] for x in external})
            added=sum(dep[x] for x in external)
            oversized=int(volume>BODY or volume+added>TOTAL)
            assert not oversized or len(group)==1
            for x in group:
                assert x not in pos and graph[x]<=pos.keys(),x
                pos[x]=n
                seq.append((len(pos),stage,x,*(template[x][k] for k in ('file','start','end','main_page','reader_page','bytes'))))
            sofar+=volume+added
            result.append((n,stage,first,len(seq),len(group),len(external),volume,added,volume+added,oversized,' '.join(map(str,pre)),' '.join(group)))
        assert sofar==score[0]
    assert pos.keys()==units.keys()
    write('completion-order.tsv','order stage label file start end main_page reader_page bytes',seq)
    write('batches.tsv','batch stage first last units inputs body_bytes input_bytes total_bytes oversize earlier_batches labels',result)
    write('batch-cost.tsv','stage chosen depth_bytes source_bytes forward_bytes reverse_bytes regroup_bytes chosen_bytes',comparisons)
    solo=sum(body.values())+sum(sum(dep[y] for y in g) for g in graph.values())
    stats=dict(body_limit=BODY,with_inputs_limit=TOTAL,batches=len(result),units=len(pos),
               oversize=sum(r[9] for r in result),body_bytes=sum(body.values()),
               single_with_inputs_bytes=solo,batched_with_inputs_bytes=sum(r[8] for r in result),
               largest_with_inputs_bytes=max(r[8] for r in result))
    plain=sum(min(k for k in row[2:6] if isinstance(k,int)) for row in comparisons)
    stats['fixed_order_bytes']=plain
    stats['saved_by_regrouping']=plain-stats['batched_with_inputs_bytes']
    assert stats['saved_by_regrouping']>=0
    print(stats)
    (out/'batch-summary.json').write_text(json.dumps(stats,indent=2)+'\n')
if __name__=='__main__':plan()
