"""Conservative source-text checks. No typechecking. Read a compressed mathlib snapshot directly."""
from pathlib import Path
import sys, tarfile, re, collections
from route import out, rows, write
wanted={r['name']:r for r in rows(out/'mathlib.tsv')}
current={r['name']:r for r in rows(out/'working-mathlib.tsv')}
names=collections.defaultdict(list)
review=set((out/'upstream-mathlib-review.txt').read_text().split())
where=collections.defaultdict(list)
for n in sorted(wanted.keys() | current.keys()): names[n.split('.')[-1]].append(n)
tokens=set()
modules=set()
pattern=re.compile(r"(?<![\w'])[\w']+")
decs=re.compile(r"\b(?:theorem|lemma|def|abbrev|structure|class|alias|instance|inductive)\s+([\w'.]+)")
with tarfile.open(sys.argv[1],'r|gz') as archive:
    for m in archive:
        if not m.name.split('/')[0].endswith('520045a'): raise ValueError('Expected source archive for revision 520045a')
        if not m.name.endswith('.lean') or not m.isfile():continue
        rel=m.name.split('/',1)[1]
        if not rel.startswith('Mathlib/'):continue
        modules.add(rel[:-5].replace('/','.'))
        s=archive.extractfile(m).read().decode()
        tokens.update(names.keys() & set(pattern.findall(s)))
        for match in decs.finditer(s):
            decl=match[1]
            for n in names.get(decl.split('.')[-1],()):
                if n.endswith(decl) or decl.endswith(n):
                    if len(where[n]) < 4: where[n].append(f'{rel}:{s.count(chr(10),0,match.start())+1} {decl}')
def state(n):
    if n in modules:return 'module'
    if where[n]:return 'declaration-candidate'
    if n.split('.')[-1] in tokens:return 'token-only'
    return 'token-missing'
write('pin-check.tsv','name active_mentions upstream_review status candidate_locations',((n,wanted[n]['active_mentions'],int(n in review),state(n),' | '.join(where[n])) for n in sorted(wanted)))
print(collections.Counter(state(n) for n in wanted))
write('working-pin-check.tsv','name mentions first upstream_review status candidate_locations',((n,current[n]['mentions'],current[n]['first'],int(n in review),state(n),' | '.join(where[n])) for n in sorted(current)))
print('working',collections.Counter(state(n) for n in current))
generated={v['name'] for v in rows(out/'generated-names.tsv')}
nonliteral={n for n in current if state(n)=='token-missing'}
print('No literal token, with generator or instance note',len(generated&nonliteral))
print('No literal token and no generator note',sorted(nonliteral-generated))
