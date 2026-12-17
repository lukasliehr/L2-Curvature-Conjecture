"""Read a proof, a dependency closure or a range of the cumulative TeX schedule."""
import argparse, sys
from functools import lru_cache
from route import ROOT, out, rows, closure
from batches import excerpt
args=argparse.ArgumentParser(description=__doc__)
args.add_argument('label',nargs='?')
selection=args.add_mutually_exclusive_group()
selection.add_argument('--batch',type=int,help='one whole-argument group from audit/batches.tsv')
selection.add_argument('--stage',help='a stage in audit/completion-cost.tsv')
selection.add_argument('--steps',nargs=2,type=int,metavar=('FIRST','LAST'),
                       help='inclusive row numbers in audit/completion-order.tsv')
mode=args.add_mutually_exclusive_group()
mode.add_argument('--inputs',action='store_true',help='include declarations of all direct labelled inputs')
mode.add_argument('--closure',action='store_true',help='include all transitive labelled inputs once, with proofs, in dependency order')
args.add_argument('--after',action='append',default=[],metavar='LABEL',help='with --closure, skip a previously read root and its entire dependency set')
args.add_argument('--library',action='store_true',help='append source locations of library citations in the excerpt')
args.add_argument('--hypotheses',action='store_true',help='include pinned source locations and the local review notes for cited names')
opt=args.parse_args()
if opt.hypotheses:opt.library=True
seen=set()
units={x['label']:x for x in rows(out/'working-order.tsv')}
if (opt.label is not None)==(opt.stage is not None or opt.steps is not None or opt.batch is not None):
    args.error('choose exactly one label, --stage, --batch or --steps')
if opt.label is not None and opt.label not in units:sys.exit('Unknown working label. See audit/working-order.tsv or audit/excluded.tsv.')
if opt.closure and not opt.label:args.error('--closure needs a single label')
if opt.after and not opt.closure:args.error('--after requires --closure')
@lru_cache(maxsize=32)
def source_lines(f):
    return f.read_text().splitlines()
def read_unit(label,decl):
    row=units[label]
    f=ROOT/'manuscript'/(row['file']+'.tex')
    lines=source_lines(f)
    s=excerpt(row,lines,decl)
    if opt.library:
        from route import MATH,clean
        seen.update(MATH.findall(clean(s)))
    sys.stdout.write(s)
def library():
    if not opt.library:return
    loc={v['name']:v for v in rows(out/'library-locations.tsv')}
    notes={v['name']:v for v in rows(out/'foundation-review.tsv')} if opt.hypotheses else {}
    for k in sorted(seen):
        row=loc[k]
        url=notes[k]['source'] if notes else row['source']
        print(f"% library {k}  {row['method']}  {url}")
        if notes:print(f"% source note  {notes[k]['evidence']}")
if opt.closure:
    g={x:set() for x in units}
    for r in rows(out/'working-edges.tsv'):g[r['from']].add(r['requires'])
    if set(opt.after)-units.keys():args.error('unknown prior label')
    new=closure(g,[opt.label])-closure(g,opt.after)
    for x in units:
        if x in new:read_unit(x,False)
    library()
    sys.exit(0)
if opt.label:
    selected=[opt.label]
else:
    schedule=list(rows(out/'completion-order.tsv'))
    assert {v['label'] for v in schedule}==units.keys() and len(schedule)==len(units)
    if opt.batch is not None:
        batches=list(rows(out/'batches.tsv'))
        if not 1<=opt.batch<=len(batches):args.error(f'require 1 <= BATCH <= {len(batches)}')
        b=batches[opt.batch-1]
        selected=b['labels'].split()
        assert selected==[v['label'] for v in schedule[int(b['first'])-1:int(b['last'])]]
    elif opt.steps:
        first,last=opt.steps
        if not 1<=first<=last<=len(schedule):args.error(f'require 1 <= FIRST <= LAST <= {len(schedule)}')
        selected=[v['label'] for v in schedule[first-1:last]]
    else:
        selected=[v['label'] for v in schedule if v['stage']==opt.stage]
        if not selected:args.error('unknown or empty stage, see audit/completion-cost.tsv')
if opt.inputs:
    picked=set(selected)
    deps={e['requires'] for e in rows(out/'working-edges.tsv') if e['from'] in picked}-picked
    for x in units:
        if x in deps:read_unit(x,True)
for x in selected:read_unit(x,False)
library()
