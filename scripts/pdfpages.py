"""Follow pdfTeX named anchors when a theorem label is written just before a page break."""
import hashlib, os, re, shutil, subprocess
from route import out, rows, write

def align_pages(labels,aux,pdf,selected,prefix=''):
    pattern=r'^\\newlabel\{([^}]+)\}\{\{[^{}]*\}\{\d+\}\{.*\}\{([^{}]*)\}\{\}\}$'
    anchors=dict(re.findall(pattern,aux,re.M))
    assert selected.keys()<=anchors.keys()
    key=hashlib.sha256(aux.encode()).hexdigest()
    corrections=out/(prefix+'page-adjustments.tsv')
    stamp=out/(prefix+'page-adjustments.sha256')
    program=os.getenv('PDFINFO') or shutil.which('pdfinfo')
    if program:
        s=subprocess.check_output([program,'-dests',str(pdf)],text=True)
        page={k:v for v,k in re.findall(r'^\s*(\d+) \[.*\] "([^"]+)"',s,re.M)}
        assert all(anchors[x] in page for x in selected)
        changes=[(x,anchors[x],labels[x][1],page[anchors[x]]) for x in selected if labels[x][1]!=page[anchors[x]]]
        write(corrections.name,'label destination aux_page pdf_page',sorted(changes,key=lambda a:int(a[3])))
        stamp.write_text(key+'\n')
    elif not (corrections.exists() and stamp.exists() and stamp.read_text().strip()==key):
        raise SystemExit('For this new TeX layout install Poppler pdfinfo or set PDFINFO to its path. Run validate.py again.')
    for v in rows(corrections):
        x=v['label']
        assert anchors[x]==v['destination'] and labels[x][1]==v['aux_page']
        labels[x]=(labels[x][0],v['pdf_page'],*labels[x][2:])
