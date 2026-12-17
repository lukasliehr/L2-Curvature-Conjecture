"""Reconcile local mathematical reviews with active statements and page destinations.
A row is the record of a human-readable argument. No typechecking is performed.
"""
from route import *
from collections import Counter, defaultdict

data={v['label']:v for v in rows(out/'working-order.tsv')}
where={v['label']:v for v in rows(out/'page-index.tsv')}
pages={v['label']:v for v in rows(out/'angular-reader.tsv')}
assert data.keys()==where.keys()
g={x:set() for x in data}
for e in rows(out/'working-edges.tsv'):g[e['from']].add(e['requires'])
def requires(x):return closure(g,[x])
domain=requires('st:p1-pullback:domain')
sphere=requires('st:p1-sphere:upper')
signed=requires('st:p1-signed:theorem')
local=signed-domain-sphere
assert local|sphere<=pages.keys()
assert not {'st:normal-lapse:localized-main','st:fm135-2:localized-data',
            'st:normal-lapse:physical-radial:pairing'} & (signed|requires('st:fd147-3:domain'))
assert {'st:normal-lapse:localized-main','st:normal-lapse:physical-radial:pairing'}<=requires('st:zp-s180:errors')
assert not {'st:a18-weak-bands:scalar-transfer','st:fm025-3:scalar-input','st:a18-lapse-transport:main',
            'st:fd025-2:heat-coefficient','st:fd135-2:heat-family','st:fd135-4:heat-split',
            'st:fm136-1:mixed-integral','sc:heat:real-powers'}&data.keys()
assert {x for x in data if data[x]['file'].startswith(('S058-','S108-','S129-','S142-','S147-03'))}==set()
updated={v['label']:v for v in rows(ROOT/'repairs/readiness/changes.tsv')}
pruned={v['label']:v for v in rows(ROOT/'repairs/readiness/retired.tsv')}
assert not (pruned.keys()&data.keys()) and updated.keys()<=data.keys()
proofs={}
retired={}
def gather(paths):
    for p in paths:
        for v in rows(p):
            x=v['label']
            assert x not in proofs and x not in retired,(p,x)
            assert v['status'] in {'conditional','repaired','unresolved','retired'},(x,v)
            assert None not in v and v['evidence'].strip(),(x,v)
            assert v['status']!='retired' or x not in data,(p,x)
            if x in pruned:
                assert x not in data and v['status']!='retired'
                retired[x]=(pruned[x]['evidence'],'readiness-changes.tsv')
                continue
            if x not in data:
                assert v['status']=='retired',(p,x,v['status'])
                retired[x]=(v['evidence'],p.name)
                continue
            if x in updated:
                proofs[x]=('repaired',updated[x]['evidence'],'readiness-changes.tsv')
            else:
                proofs[x]=(v['status'],v['evidence'],p.name)
gather(sorted(out.glob('final-*.tsv')))
assert proofs.keys()==local|sphere,(proofs.keys()-(local|sphere),(local|sphere)-proofs.keys())
tested=local|sphere
def add_rows(nodes):
    for x,v in data.items():
        if x not in nodes:continue
        status,evidence,report=proofs[x]
        yield (x,status,v['file'],v['start'],v['end'],where[x]['number'],where[x]['page'],pages.get(x,{}).get('reader_page',''),report,evidence)
head='label status file start end number main_page reader_page report evidence'
write('signed-review.tsv',head,add_rows(tested))
def frontier(target,filename):
    outside=defaultdict(set)
    for x in target:
        for y in g[x]-target:outside[y].add(x)
    write(filename,'input file start end page citations callers',
          ((x,v['file'],v['start'],v['end'],where[x]['page'],len(outside[x]),' '.join(sorted(outside[x]))) for x,v in data.items() if x in outside))
    return set(outside)
import re
assert set(v['name'] for v in rows(out/'sphere-library.tsv'))==set(n for p in (ROOT/'reader/sphere/chapters').glob('*.tex') for n in MATH.findall(clean(p.read_text())))
assert all(set(g[x])<=sphere for x in sphere)
boundary=frontier(tested,'signed-inputs.tsv')
assert boundary<=domain
print('Signed',len(local),'plus',len(sphere),'sphere,',len(boundary),'direct inputs in the earlier preparation graph.')
if '--signed' not in sys.argv:
    gather(sorted(out.glob('optical-*.tsv')))
    scope={x for x,v in data.items() if v['file'].startswith(('S147-','S119-','S152-','S180-06'))}
    scope.update({'st:ff208-1:one-cap','st:ff208-1:bases','st:ff208-1:angular'})
    assert scope==proofs.keys()-tested,(scope-proofs.keys(),proofs.keys()-tested-scope)
    write('preparation-review.tsv',head,add_rows(scope))
    print('Optical applications',len(scope))
    gather(sorted(out.glob('support-*.tsv')))
    assert pages.keys()==proofs.keys(),(pages.keys()-proofs.keys(),proofs.keys()-pages.keys())
    write('reader-review.tsv',head,add_rows(proofs.keys()))
    combined=frontier(proofs.keys(),'review-inputs.tsv')
    assert combined=={v['input'] for v in rows(out/'angular-inputs.tsv')}
    earlier=closure(g,combined)
    write('review-dependencies.tsv','label file start end page direct_to_reviewed bytes',
          ((x,v['file'],v['start'],v['end'],where[x]['page'],int(x in combined),v['bytes'])
           for x,v in data.items() if x in earlier-proofs.keys()))
    print('Distinct suppliers',len(combined),'Other transitive inputs',len(earlier-proofs.keys()))
    def totals():
        for root in ['st:p1-sphere:upper','st:fd152-4:bootstrap','st:a28-optical-prefix:main',
                     'st:p1-pullback:domain','st:fd147-3:domain','st:p1-signed:theorem',
                     'st:normal-lapse:localized-main','st:normal-lapse:physical-radial:pairing',
                     'st:zp-s147:prepared-prefix','st:a20-physical-error:estimate','st:zp-s180:errors',
                     'st:ff208-1:angular','thm:main','thm:given-development']:
            all_deps=requires(root)
            here=all_deps&proofs.keys()
            prior=all_deps-here
            border=set().union(*(g[x] for x in here))-here
            assert border<=prior
            yield (root,len(all_deps),len(here),len(border),len(prior),sum(int(data[x]['bytes']) for x in prior))
    write('review-coverage.tsv','root total in_reader direct_from_reader outside_reader outside_bytes',totals())
    if '--reader-only' not in sys.argv:
        # The entire first layer of inputs is separate from the reader itself.
        expect=combined
        gather(sorted(out.glob('input-*.tsv')))
        gather(sorted(out.glob('boundary-*.tsv')))
        actual=proofs.keys()-pages.keys()
        assert expect<=actual,expect-actual
        assert all(x in data for x in actual)
        write('signed-suppliers.tsv',head,add_rows(boundary))
        write('reader-suppliers.tsv',head,add_rows(combined))
        gather(p for p in sorted(out.glob('chapter-*.tsv')) if p.name!='chapter-review.tsv')
        sections=set(range(93,97))|{98,121,123,152}|set(range(109,120))|set(range(131,149))
        central={x for x,v in data.items() if int(v['file'][1:4]) in sections}
        assert central<=proofs.keys(),central-proofs.keys()
        write('chapter-review.tsv',head,add_rows(central))
        print('Complete chapter coverage',len(central),'in',len({data[x]['file'][:4] for x in central}),'active sections')
        focus=closure(g,['st:p1-signed:theorem','st:a28-optical-prefix:main','st:fd147-3:domain'])
        upstream=[out/('upstream-'+part+'.tsv') for part in ('aux','charts','core','graphs','harmonic','seed','lastflow','lastelliptic','lastconnection','lastwave','lastapp')]
        gather(p for p in upstream if p.exists())
        write('focus-review.tsv',head,add_rows(focus&proofs.keys()))
        write('focus-remaining.tsv','label file start end page bytes direct_callers',
            ((x,v['file'],v['start'],v['end'],where[x]['page'],v['bytes'],
               ' '.join(sorted(y for y in focus if x in g[y]))) for x,v in data.items()
             if x in focus-proofs.keys()))
        print('Combined signed and optical graph',len(focus),'remaining local checks',len(focus-proofs.keys()))
        before=set(proofs)
        gather(sorted(out.glob('finish-*.tsv')))
        pending0={v['label']:v for v in rows(out/'before-completion/remaining-order.tsv')}
        newchecks=proofs.keys()-before
        assert not before&pending0.keys()
        write('closing-review.tsv',head,add_rows(newchecks))
        def closing_pass():
            for x,v in pending0.items():
                status,reason,origin=proofs.get(x,('pending','',''))
                if x in retired: status,reason,origin='retired',*retired[x]
                w=where.get(x,{})
                yield (v['order'],v['stage'],x,status,w.get('number',''),w.get('page',''),
                       w.get('file',''),w.get('start',''),w.get('end',''),origin,reason)
        write('closing-pass.tsv','initial_order stage label status number page file start end source evidence',closing_pass())
        gather([out/'given-assessments.tsv'])
        extra=requires('thm:given-development')-requires('thm:main')
        assert extra=={v['label'] for v in rows(out/'given-assessments.tsv')}
        assert updated.keys()<=proofs.keys()
        if (out/'given-development.tsv').exists():
            given_pages={v['label']:v for v in rows(out/'given-development.tsv')}
            assert extra<=given_pages.keys()
            pages={**pages,**{x:given_pages[x] for x in extra}}
        write('given-review.tsv',head,add_rows(extra))
        write('review-all.tsv',head,add_rows(proofs.keys()))
        write('open-inferences.tsv',head,add_rows({x for x,v in proofs.items() if v[0]=='unresolved'}))
        if '--complete' in sys.argv:
            assert pending0.keys()<=retired.keys()|newchecks
            assert proofs.keys()==data.keys(),data.keys()-proofs.keys()
        print('Last pass',len(newchecks),'active,',len(retired.keys()&pending0.keys()),'retired.')
        assert set().union(*(g[x] for x in pages))<=proofs.keys()
        print('Additional source checks',len(actual),'including all direct reader citations.')
        # Completion is a claim about recorded citations and review notes only.
        app=requires('st:zp-s180:errors')
        assert focus<=app and app<=proofs.keys(),(focus-app,app-proofs.keys())
        assert all(proofs[x][0] in {'conditional','repaired'} for x in app)
        outside=frontier(proofs.keys(),'outside-review.tsv')
        assert not outside & app
        # Keep the as-yet unreviewed claims separate from the full schedule.
        # A reviewed node outside app can itself cite a node in this list.
        # Traverse its inputs as well, even though its own row is omitted.
        milestones=[
            ('harmonic_compactness','sc:harmonic:compactness-theorem'),
            ('harmonic_radius','sc:harmonic:radius-theorem'),
            ('extension','repair:classical-extension:theorem'),
            ('common_spacetime','st:registration:common-vacuum:embedding'),
            ('atlas_development','st:a15-common:development'),
            ('reference_buffers','st:a20-reference-buffer:main'),
            ('reference_budgets','st:a20-reference-budgets:main'),
            ('reference_improvement','st:a20-reference-improve:main'),
            ('reference_units','st:a20-reference-unit:existence'),
            ('registered_windows','st:a2-registered-family:windows'),
            ('signed_units','st:ff208-1:angular'),
            ('common_preparation','st:xt-208:preparation-exists'),
            ('low_estimates','st:main:a-priori'),
            ('prefix_estimate','st:zp-s208:prefix-estimate'),
            ('assembly','st:a21-main:assembly'),
            ('main','thm:main'),
            ('given_development','thm:given-development')]
        seen=set(app)
        order=[]
        costs=[]
        for stage,root in milestones:
            more=requires(root)-seen
            left=more-proofs.keys()
            for x,v in data.items():
                if x not in more:continue
                assert g[x]<=seen,(x,g[x]-seen)
                seen.add(x)
                if x in left:
                    order.append((len(order)+1,stage,x,v['file'],v['start'],v['end'],
                                  where[x]['page'],v['bytes'],int(x in outside),where[x]['title']))
            costs.append((stage,root,len(more),len(more-left),len(left),len(order),
                          sum(int(data[x]['bytes']) for x in left)))
        assert seen==data.keys() and {v[2] for v in order}==data.keys()-proofs.keys()
        write('remaining-order.tsv','order stage label file start end main_page bytes direct_to_reviewed title',order)
        write('remaining-cost.tsv','stage root additional locally_reviewed to_review cumulative bytes_to_review',costs)
        print('Application',len(app),'local reviews. Other reviewed units',len(proofs)-len(app),
              'Remaining full book',len(order))
        summary=[]
        for root in ['st:p1-sphere:upper','st:fd152-4:bootstrap','st:a28-optical-prefix:main',
                     'st:fd147-3:domain','st:p1-signed:theorem','st:zp-s147:prepared-prefix',
                     'st:zp-s180:errors','thm:main','thm:given-development']:
            deps=requires(root)
            here=deps&proofs.keys()
            rest=deps-here
            summary.append((root,len(deps),len(here),len(rest),sum(int(data[x]['bytes']) for x in rest)))
        write('total-coverage.tsv','root total reviewed_here outside_local_reviews outside_bytes',summary)
print('Local assessments',Counter(v[0] for v in proofs.values()))
for x,(status,_,p) in proofs.items():
    if status=='unresolved':print('Open',x,p)
