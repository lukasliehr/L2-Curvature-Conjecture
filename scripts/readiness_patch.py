"""Apply the later, statement-specific review on top of the original line edits.

Each replacement must match the preceding edition by digest. No bare line
numbers in regenerated chapter files are used to apply these corrections.
"""
from route import *
def digest(t):
    return hashlib.sha256(t.encode()).hexdigest()

def changes():
    directory=ROOT/'repairs/readiness'
    entries=collections.defaultdict(dict)
    for v in rows(directory/'changes.tsv'):
        label=v['label']
        assert label not in entries[v['parent']] and v['evidence'].strip()
        text=(directory/v['file']).read_text().strip()
        assert digest(text)==v['new_hash'],label
        entries[v['parent']][label]=(v,text)
    return entries

def replace_units(s,required):
    if not required:return s
    replacements=[]
    for a,b,decl,args,proof in units(s):
        labels=LAB.findall(clean(decl))
        if not labels or labels[0] not in required:continue
        label=labels[0]
        v,text=required.pop(label)
        before=re.sub(r'\n{3,}','\n\n',s[a:b]).strip()
        assert digest(before)==v['old_hash'],(label,'preceding text mismatch',digest(before),v['old_hash'])
        current=list(units(text))
        assert len(current)==1 and current[0][:2]==(0,len(text)),label
        assert LAB.findall(clean(current[0][2]))[0]==label
        replacements.append((a,b,text))
    assert not required,required.keys()
    for a,b,text in reversed(replacements):s=s[:a]+text+s[b:]
    return s
