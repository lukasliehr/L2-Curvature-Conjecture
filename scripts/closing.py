"""Reconcile the reviewed changes, retained library anchors and schedules for the full book."""
from route import *
from collections import defaultdict, Counter
import json

def table(name,folder=out):
    return {r['label']:r for r in rows(folder/name)}
def compare():
    old=out/'before-completion'
    before=table('working-order.tsv',old)
    after=table('working-order.tsv')
    earlier=table('review-all.tsv',old)
    checked=table('review-all.tsv')
    queue=table('remaining-order.tsv',old)
    decisions=table('closing-pass.tsv')
    notes=table('closing-review.tsv')
    todo=table('remaining-order.tsv')
    assert set(before)==set(queue)|set(earlier)
    assert not set(queue)&set(earlier)
    assert set(after)==set(checked) and set(decisions)==set(queue)
    given=table('given-review.tsv')
    assert not set(given)&set(before)
    assert set(notes)==set(after)-set(earlier)-set(given)
    assert not todo
    assert {x for x,v in decisions.items()if v['status']=='retired'}==queue.keys()-after.keys()
    assert {x for x,v in decisions.items()if v['status']=='pending'}==set()
    retired={v['label']:v for p in list(out.glob('finish-*.tsv'))+[out/p for p in {v['report'] for v in earlier.values()}]
                for v in rows(p) if v['status']=='retired'}
    for v in rows(ROOT/'repairs/readiness/retired.tsv'):
        assert v['label'] not in retired and v['label'] not in after
        retired[v['label']]=dict(v,status='retired')
    assert before.keys()-after.keys()<=retired.keys()
    def differences():
        for x in dict.fromkeys([*before,*after]):
            a=before.get(x,{});b=after.get(x,{})
            flag='added' if not a else 'retired' if not b else 'retained'
            sizes=(int(a.get('bytes',0)),int(b.get('bytes',0)))
            if x in queue:prev='queue'
            elif x in earlier:prev='reviewed'
            else:prev='new'
            v=(checked if b else retired)[x]
            yield (x,prev,flag,*sizes,sizes[0]-sizes[1],v['status'],b.get('file',''),b.get('start',''),v['evidence'])
    write('completion-delta.tsv','label previously outcome before_bytes now_bytes saved_bytes status file start evidence',differences())
    def breakdown():
        for stage in dict.fromkeys(v['stage'] for v in decisions.values()):
            xs=[x for x,v in decisions.items() if v['stage']==stage]
            c=Counter(decisions[x]['status']for x in xs)
            yield (stage,len(xs),c['conditional'],c['repaired'],c['retired'],
                    sum(int(before[x]['bytes'])for x in xs),sum(int(after[x]['bytes'])for x in xs if x in after))
    write('closing-stages.tsv','original_stage queued conditional repaired retired before_bytes retained_bytes',breakdown())
    print('Original queue',Counter(r['status'] for r in decisions.values()),'prior reviews retired',len(earlier.keys()-after.keys()),'new',len(after.keys()-before.keys()))
    return set(notes)
def library(active):
    loc={v['name']:v for v in rows(out/'library-locations.tsv')}
    assert loc.keys()=={v['name'] for v in rows(out/'working-mathlib.tsv')}
    use=defaultdict(list)
    for r in rows(out/'library-uses.tsv'):
        if r['label'] in active:use[r['name']].append(r['label'])
    matches={}
    keys=set()
    for p in sorted(out.glob('fit-*.tsv')):
        for v in rows(p):
            k=v['name']
            i=int(v['id'])
            assert k not in matches and i not in keys and v['evidence'].strip()
            matches[k]=v['evidence']
            keys.add(i)
    assert keys==set(range(1,837))
    modules={v['name']:v for v in rows(out/'module-notes.tsv')}
    assert modules.keys()=={k for k in use if loc[k]['method']=='module'},(modules.keys()^{k for k in use if loc[k]['method']=='module'})
    # Some earlier uses were removed or narrowed in response to the source checks.
    matches['MeasureTheory.Measure.smul_apply']=matches['smul_apply']
    matches['MeasureTheory.NullMeasurable.aemeasurable']='The Borel structure on the extended nonnegative reals is countably generated. A completion-measurable function is null measurable and therefore has a product-measurable version.'
    matches['MeasureTheory.Measure.map_prod_map']='Both original measures must be s-finite. This is now explicit, and the label construction supplies this property together with both measurable maps.'
    matches['MeasureTheory.MemLp.indicator']='Use the stated measurability of E for the indicator at exponent two. The norm bound and equivalence of representatives are separate steps.'
    matches['ContDiffAt.localInverse']='The derivative is a continuous linear equivalence at a positive smoothness order on a complete source. For the symmetric matrix root the local neighbourhood result is now invoked directly via the smooth local inverse lemma.'
    matches['ChartedSpace']='The union atlas covers the space. The quotient and gluing constructions both choose a chart at every point and verify its source and atlas membership.'
    matches['Matrix.IsHermitian.det_eq_prod_eigenvalues']='Use a real symmetric finite matrix. This yields the spatial density formula and, on the Gram matrix of a three-dimensional inverse derivative, det(A)² ≤ L⁶.'
    matches['Real.sum_mul_le_sqrt_mul_sqrt']='Apply the finite sum rule on the full finite index set. For signed dot products apply it to both signs. For complex entries first pass to the two lists of nonnegative moduli.'
    check=[]
    for k in sorted(use):
        v=loc[k]
        method=v['method']
        i=v['line']
        if method=='lexical':
            method='signature'
            note=matches[k]
        elif method=='module':
            i=modules[k]['line']
            note=modules[k]['evidence']
        else:note=v['note']
        src=v['source'].split('#L')[0]+'#L'+str(i)
        check.append((k,method,v['module'],i,src,len(use[k]),' '.join(sorted(use[k])),note))
    write('closing-library.tsv','name evidence_type module line source distinct_callers callers evidence',check)
    print('Library inputs',len(check),Counter(a[1] for a in check),'direct caller/name pairs',sum(map(len,use.values())))
    assert all(v[-1].strip() for v in check)
    print('Distinct statements with direct library references',len({x for p in use.values()for x in p}))
if __name__=='__main__':library(compare())
