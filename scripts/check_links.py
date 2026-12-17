"""Check actual PDF destinations and the local TeX reading copies with Poppler."""
import re, os, shutil, subprocess, zlib
from route import ROOT, out, rows, write

pdfinfo=os.getenv('PDFINFO') or shutil.which('pdfinfo')
if not pdfinfo:raise SystemExit('Install Poppler pdfinfo or set PDFINFO to its path.')
def inspect(name):
    f=ROOT/'output/pdf'/(name+'.pdf')
    s=subprocess.check_output([pdfinfo,'-dests',str(f)],text=True)
    locs={k:v for v,k in re.findall(r'^\s*(\d+) \[.*\] "([^"]+)"',s,re.M)}
    assert locs
    data=f.read_bytes()
    # pdfTeX stores action dictionaries in compressed object streams or directly.
    blocks=[data]
    for m in re.finditer(rb'\bstream\r?\n',data):
        try:blob=zlib.decompress(data[m.end():data.index(b'endstream',m.end())])
        except (ValueError,zlib.error):continue
        if b'/GoTo' in blob or b'/Dest' in blob:blocks.append(blob)
    remote=[(k.decode(),a.decode()) for b in blocks for k,a in re.findall(rb'/F\(([^()]*)\)/S/GoToR/D\(([^()]*)\)',b)]
    local=[a.decode() for b in blocks for a in re.findall(rb'/S\s*/GoTo\s*/D\s*\(([^()]*)\)',b)]
    assert not set(local)-locs.keys(),(name,set(local)-locs.keys())
    assert len(local)>0
    print(name,len(locs),'destinations',len(local),'internal actions',len(remote),'remote actions')
    return locs,remote
main,distant=inspect('curvature-working')
assert not distant
for name in ['sphere','angular-reader','given-development']:
    own,remote=inspect(name)
    if name=='sphere':
        assert not remote
        continue
    directory=ROOT/('reader/given' if name=='given-development' else 'reader')
    labels=directory/'volume-references.tex'
    items=re.findall(r'^\\newlabel\{([^}]+)\}\{\{([^{}]*)\}\{(\d+)\}\{\}\{([^}]*)\}\{curvature-working\.pdf\}\}',labels.read_text(),re.M)
    assert len(items)==labels.read_text().count('\\newlabel{')
    targets={d for x,n,p,d in items}
    assert targets<=main.keys(),targets-main.keys()
    assert {file for file,d in remote}=={'curvature-working.pdf'}
    assert {d for file,d in remote}==targets,targets-{d for file,d in remote}
    write(('given-' if name=='given-development' else '')+'companion-links.tsv','label number destination page',((x,n,d,main[d]) for x,n,p,d in items))
    print(len(items),'external labels land on',len(targets),'distinct named destinations.')
