"""Generate a focused TeX reading copy. Preserve the numbering and proofs in the master."""
from route import ROOT, out, rows, write, clean, LAB, REF, BLOCK
from pathlib import Path
import re, subprocess, shutil, json, hashlib, argparse
from route import closure
from pdfpages import align_pages
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--sphere', action='store_true',help='include every labelled dependency of the round-sphere inequality')
parser.add_argument('--given',action='store_true',help='the second main theorem and its single-order argument')
opts=parser.parse_args()
if opts.sphere and opts.given:parser.error('choose one reader')
sphere,given=opts.sphere,opts.given
stem='sphere' if sphere else 'angular-reader'
title='The one-sided sphere inequality' if sphere else 'Signed angular estimate and optical preparation' 
book=ROOT/'manuscript'
dest=ROOT/('reader/sphere' if sphere else 'reader')
temp=ROOT/('tmp/sphere' if sphere else 'tmp/reader')
for d in (dest,temp):d.mkdir(parents=True,exist_ok=True)
if given:
    stem='given-development'
    title='Estimates on a given development'
    dest=ROOT/'reader/given'
    temp=ROOT/'tmp/given'
    for d in (dest,temp):d.mkdir(parents=True,exist_ok=True)
target=dest/(stem+'.tex')
index={r['label']:r for r in rows(out/'page-index.tsv')}
sections=[]
def chapter(name,items):
    group=[]
    for t in items.split():
        if t.startswith('S'):
            labels=[x for x,v in index.items() if v['file'].startswith(t)]
        else:
            labels=[t if t.startswith(('sc:','thm:','def:')) else 'st:'+t]
        assert labels and set(labels)<=index.keys(),t
        group+=labels
    sections.append((name,group))

chapter("The estimate and its domain","""
    zp-s136:signed-prefix aggregation:caps aggregation:master aggregation:schur-remainder
    fm136-4:face-input angular:choices angular:sectors angular:faces angular:single
    angular:products p1-pullback:domain angular:pair-bounds""")
chapter("The common initial phase","""
    fm096-2:cap-data fm096-2:cap-seed fg057-1:selection
    strip:smooth-start strip:graph-overlap initial-local:maximal x3-055:strip-identity
    initial-phase:angular-third initial-third:variations initial-third:parabolic initial-third:polarization
    initial-angular:physical-def fd062-3:cap-defects initial-angular:selected-physical-chords
    fd152-1:cap-angular""")
chapter("Incoming weights and endpoint traces","""
    fm109-2:planar-one fm096-1:ray-sup fm109-2:mixed-magnitudes
    ordinary:current fd109-1:energy-initial
    fm109-4:reference-data fd109-6:cap-weight fd109-6:incoming-weight fd113-1:cap-testing""")
chapter("Initial coordinates and transport of the chart","""
    fm119-1:bounded-flow fd119-1:phase fd119-1:prefix-flow fd119-1:uniqueness
    fd119-1:ray-equations fd119-1:gram-equation fd119-1:prefix-integral
    fd119-1:scalar-gram fd119-1:ray-bounds fd119-1:slice-transport
    fm119-1:sphere-length fm119-1:sphere-inverse fd119-1:chords fd119-1:slice-metric
    active-optical:ray-chart:quantitative fm152-1:speed-flow fd152-3:flow""")
chapter("The scalar Hessian and sharp ray estimates","""
    S134-01 S134-02 closure-frame:curl fd112-2:prefix fd112-2:ray-coefficients
    fd112-2:ray-lists fd112-2:weak-ray fd112-2:d-gradient fd112-2:scalar a16-sharp:main""")
chapter("Optical improvement before the wave estimates","""
    fd152-2:inputs fd152-2:normal-data fd152-2:broad fd152-2:angular-data
    fd152-2:angular-charts fd152-2:labels fd152-2:cap-bounds fd152-2:ordinary-bounds
    fd152-2:ordinary fd152-2:frame fd152-2:sharp-bounds fd152-2:sharp fd152-2:improvement
    S152-04b S152-04c""")
chapter("Angular derivatives and alignment","""
    S152-04d fd114-1:normal fd114-1:shear fd114-1:torsion first-angular:broad-transfer:main
    fd152-2:angular fd152-4:angular fd115-3:data a16-alignment:rotation
    fd115-3:gradients fd115-3:residual fd115-3:core angular:pointwise-alignment fd115-3:isometries
    a16-alignment:actual fd152-4:alignment a28-optical-prefix:main""")
chapter("Shear and transfer between faces","""
    analytic-shear:line a19-massive-shear:estimates a19-shear-sector:time
    fd116-3:angular-second fd116-3:trace-second fd116-3:nearby-second
    fd116-3:volume-second a19-shear-sector:comparison a19-shear-sector:powers
    a19-angular-assembly:main""")
chapter("Numerical choices and the two signs","""
    ff208-1:one-cap ff208-1:bases ff208-1:angular S147-04""")
chapter("The full faces and the exterior","fd133-2:energy-trace a17-local-family:bounds S147-05")
chapter("Separated products and verification of the domain","S147-06 fd147-3:physical zp-s147:prepared-prefix")
chapter("A one-sided inequality on the round sphere","fm115-1:density xb-115:schur S115-05e S115-05f S115-05g")
chapter("The two boundary slices","""
    fm136-2:tensor-cap x3-136:fixed-cap-input aggregation:fixed-boundary:tensor
    aggregation:fixed-boundary:series fd136-1:flux-data fd136-1:flux-separation
    fd136-1:flux-adjoint fd136-1:flux-cap-norms fd136-1:flux-estimate
    aggregation:first-flux-bound S136-05e S136-05f""")
chapter("Full caps along the centre rays","""
    fm136-3:ray-data fm136-3:cap-majorant fm136-3:heat-data fd136-2:coarea
    fd136-2:separated fd136-2:static-scalar fd136-2:static-rank fd136-2:centre-equation
    fd136-2:ray-norms fd136-2:scalar-source fd136-2:linear-source
    fd136-2:quadratic-source a17-physical-ray:full""")
chapter("Change to any comparison ray","""
    compact-rays:data compact-rays:geometry compact-rays:slots compact-rays:transverse
    compact-rays:energy a17-physical-ray:change""")
chapter("Compact scalar and normal estimates","""
    fm137-1:physical-cap-input a17-full-gradient:cap-bounds fm137-2:separated-data
    fd137-1:data fd137-1:compact fd140-2:compact-estimates fm144-1:scalar-cap-input
    a29-s144:scalar-slots fm144-1:geometry-cap-input fd144-1:single-slots
    a17-b2-geometry:coefficient fm144-2:normal-input fm144-3:compact-normal""")
chapter("The two orders of integration by parts","""
    p1-adjoint:identity fd144-2:pair fd144-2:scales fd144-2:transport-record
    fd144-2:lapse-record fd144-2:rows fd144-2:compact fd144-2:paired-compact
    fd144-2:paired-flux fd144-2:directed-compact fd144-2:kernels p1-first:full
    p1-source:tests p1-geometry:rows""")
chapter("Summing the error terms","S136-05g S136-05h")
chapter("The change of sphere and the signed bound","S136-05i S136-05j S136-05k S136-05l")
chapter("From a single cell to the physical errors","""
    angular-prefix:cell-sum fd147-1:scalar-annulus angular-prefix:signed-test
    a20-physical-error:estimate a28-physical-prefix:main zp-s180:errors""")
chapter("Continuation of the initial strip","""
    paracont-b:setting fm023-2:norms paracont-b:sobolev-identification
    strip:slope-product strip:forcing-five paracont-b:threshold
    sc:paracont:continuation zero-strip:barrier zero-strip:jets sc:paracont:weighted
    fd023-1:parameter-data fd023-1:restart-windows sc:paracont:parameters x3-067:weighted-jets""")
chapter("Planar products and the mass and lapse bounds","""
    fm025-3:partitions fd025-2:coefficient-size fd025-2:coefficient-slices
    foundation-heat:coefficient-window a18-weak-bands:scalar-product
    a18-first-transverse:coefficients fd118-2:cap-block
    fd118-3:scalar-bands a18-MZ-closure:main x3-118:lapse-density""")
chapter("Reconstructing the second normal derivative","S135-03")
chapter("The projected radial pairing","S135-02 fd147-1:localized-pairing")

graph={x:set() for x in index}
for r in rows(out/'working-edges.tsv'):graph[r['from']].add(r['requires'])
if given:
    sections=[]
    chapter('The second main theorem','thm:given-development')
    chapter('Initial data and observer norms','''
        def:maximal-data def:af-data def:volume-radius zp-s001:initial-size
        zp-s208:observer-norms ff001-1:observer ff001-1:exact''')
    chapter('The time interval and the low bounds','''
        zp-s208:intervals main:development main:admissible
        xt-208:low-record main:a-priori''')
    chapter('The conditional estimate on a closed interval','''
        xt-208:higher-choice zp-s208:prefix-estimate''')
    chapter('Wave metrics on increasing annuli','fe001-1:background fe001-1:waves')
    chapter('Uniform charts on the given spacetime','fe001-1:graphs')
    chapter('Local finiteness on a noncompact leaf','''
        fe001-1:integrals fe001-1:cuts fe001-1:graph-observer fe001-1:local''')
    chapter('Propagation and restart','''
        fe001-1:first-loss a21-intrinsic-recovery:interval
        classical-assembly:leaf-data fe001-1:propagation''')
    chosen={x for _,g in sections for x in g}
    target_set=closure(graph,['thm:given-development'])
    assert (target_set-closure(graph,['thm:main']))<=chosen<=target_set
if not sphere and not given:
    extra=closure(graph,['st:p1-signed:theorem'])-closure(graph,['st:p1-pullback:domain'])
    extra.difference_update(x for _,g in sections for x in g)
    for prefixes,heading in [
            (('S131','S136','S145'),'Auxiliary cap, tensor and boundary identities'),
            (('S137-01','S137-02'),'Lapse derivatives and compact cap products'),
            (('S137-03',),'Spatial derivatives in the second comparison'),
            (('S139',),'The source on the opposite cap'),
            (('S140-01',),'The derivatives of the transport source'),
            (('S140-02',),'Paired transport and nonaffinity'),
            (('S144',),'The scalar and geometric contributions')]:
        group=[x for x,v in index.items() if x in extra and v['file'].startswith(prefixes)]
        if group: sections.append((heading,group))
        extra.difference_update(group)
    assert not extra,extra
    kept={x for _,g in sections for x in g}
    for prefixes,heading in [
            (('S119','S152-01'),'The optical charts and fixed bands'),
            (('S152-02',),'From the provisional data to the optical bounds'),
            (('S152-03',),'The cap, exterior and transported flow'),
            (('S152-04',),'Completion of the optical prefix'),
            (('S147-04','S147-05','S147-06','S147-07'),'Additional preparation data'),
            (('S147-01','S147-02'),'Passing from annular tests to the weighted spaces'),
            (('S180-06',),'Both multipliers on the reference prefix')]:
        group=[x for x,v in index.items() if x not in kept and v['file'].startswith(prefixes)]
        if group: sections.append((heading,group))
        kept.update(group)

if sphere:
    required=closure(graph,['st:p1-sphere:upper'])
    sections=[]
    for prefixes,heading in [
      (('S115-01',),'Borel representatives and a product estimate'),
      (('S115-05e',),'The sphere measure and the signed form'),
      (('S115-05f',),'Polynomial rotations and the energy estimate'),
      (('S115-05g',),'The separation mask and the one-sided bound')]:
        group=sorted((x for x in required if index[x]['file'].startswith(prefixes)),
                      key=lambda x:tuple(map(int,index[x]['number'].split('.'))))
        if group:sections.append((heading,group))
    assert {x for _,g in sections for x in g}==required

def read_aux(file):
    s=file.read_text(errors='replace')
    return {x:(n,p,d) for x,n,p,d in re.findall(
        r'^\\newlabel\{([^}]+)\}\{\{([^{}]*)\}\{(\d+)\}\{.*\}\{([^{}]*)\}\{\}\}$',s,re.M)}
master=read_aux(ROOT/'tmp/pdfs/main.aux')
for k,v in index.items():
    num,page,anchor=master[k]
    master[k]=(num,v['page'],anchor)
allkeys=[x for _,g in sections for x in g]
assert len(set(allkeys))==len(allkeys)
unit={}
for x in allkeys:
    v=index[x]
    f=book/(v['file']+'.tex')
    text='\n'.join(f.read_text().splitlines()[int(v['start'])-1:int(v['end'])])
    assert x in LAB.findall(BLOCK.search(text).group())
    assert master[x][:2]==(v['number'],v['page'])
    unit[x]=text
combined=clean('\n'.join(unit.values()))
local=set(LAB.findall(combined))
outside=set(REF.findall(combined))-local
if sphere:assert not outside,outside
assert (local|outside)<=master.keys(),(local|outside)-master.keys()
assert not re.search(r'\\(openpoint|cite)\{',combined)
preamble=(book/'main.tex').read_text().split(r'\begin{document}')[0]
preamble=preamble.replace('The bounded L2 curvature theorem',title)
links='% Cross-references to the companion volume by its named destinations.\n'
for k in sorted(outside):
    num,page,anchor=master[k]
    links+=r'\newlabel{'+k+'}{{'+num+'}{'+page+'}{}{'+anchor+'}{curvature-working.pdf}}\n'
if outside:
    (dest/'volume-references.tex').write_text(links)
    preamble+=r'\input{volume-references}'+'\n'
intro=r"""
\begin{document}
\thispagestyle{empty}
\begin{center}
{\Large\bfseries Signed angular estimate and optical preparation\par}
\medskip
{\large The bounded $L^2$ curvature theorem\par}
\medskip
{\small Working selection, December 2026}
\end{center}
\bigskip

\noindent\textbf{The question.}
An annular datum is partitioned into small angular caps.
For well-separated caps, a sum of absolute values would discard
a needed sign. Theorem~\ref{st:p1-signed:theorem} bounds the
sum of the real parts for the same datum in both slots. It holds
for a prepared prefix. Lemma~\ref{st:fd147-3:domain} is the
separate verification of its geometric hypotheses.

\bigskip
\noindent\textbf{The signed comparison.}
Write $o$ for an ordered pair, $\bar o$ for its reversal and
$P$ for the underlying unordered pair. The first comparison
leaves the two directed integrals $Z_o,Z_{\bar o}$.
The second leaves $X_o$, with one tangential derivative on
each cap. For the common weight $W_o=W_{\bar o}$ we prove
\[
 \begin{aligned}
 2\operatorname{Re}\langle V_\nu,V_{\nu'}\rangle
 &\le\operatorname{Re}(Z_o+Z_{\bar o})+K_FW_o,\\
 \operatorname{Re} Z_o
 &\le\operatorname{Re} X_o+(2K_S+4K_G)W_o .
 \end{aligned}
\]
The first error is paid once per $P$ and the second once
per $o$. Only the first coefficient is divided by two
in the ordered sum. With the notation of
Lemma~\ref{st:ff136-1:comparison} this gives
\[
 C_{\rm TP}=56\pi^2 C_P^2+C_{RK}(K_F/2+2K_S+4K_G).
\]

\bigskip
\noindent\textbf{Reading the proof.}
For the cancellation alone, begin with the round sphere.
The three rotation fields give the mixed estimate by an energy
identity on polynomials. A finite polynomial with degree adapted
to the mask gives a nonnegative kernel of row mass $4\pi$.
The substitution of the physical normal for the angular
variable uses one inverse area Jacobian in each slot.
Lemma~\ref{st:angular:sign} identifies the negative kernel.
The resulting angular term has coefficient at most
$56\pi^2 C_P^2$. The full constant also includes the two boundary
slices and the summable errors.

\medskip
\noindent\textbf{Scope.}
This selection of the working manuscript retains complete
statements and their accompanying proofs. Results keep their
numbers in the full volume. References outside the selection
point to the companion \texttt{curvature-working.pdf} when both
files are kept together and the viewer supports external links.
The arguments rely on these inputs. Verification against the
pinned revision of mathlib remains open.

\medskip
\noindent\textbf{Guide to the construction.}
Chapters 2--8 follow the common seed through the two phase
conventions and the improvement on a time interval. Chapters
9--11 choose the cap parameters and verify the four fields on
that interval. For the estimate conditional on these fields,
read chapters 12--19 after chapter 1. Chapter 20 returns to the
physical errors. Chapters 21--24 supply details of the initial
strip and the radial estimate used for distinct shells. Chapters
25--31 include the remaining labelled arguments in the signed
theorem beyond the dependencies of its preparation hypothesis.
The final chapters give the additional optical and spectral
arguments, including the two choices of size on a single prefix.
Throughout, the pair integral is linear in
the first slot. The two orientations of each unordered pair
are counted separately until the real parts are added.

\clearpage
\noindent\textbf{Two normalizations.}
In the angular calculation $f=\chi_0\tau(b-1)^p$.
For the localized radial pairing the scalar $ba_p$ is its
negative. The normal derivative estimates in chapter 24
are unchanged by this sign. In transported chart coordinates,
passing from $u$ to the negative optical function $U=-u$
reverses the level and keeps the two planar labels fixed.
The planar Fourier projection acts in those labels.

\medskip
\tableofcontents
\clearpage
"""
if sphere:
    intro=r"""
\begin{document}
\thispagestyle{empty}
\begin{center}
{\Large\bfseries The one-sided sphere inequality\par}
\medskip
{\large A component of the signed angular estimate\par}
\medskip
{\small Working selection, December 2026}
\end{center}
\bigskip
\noindent\textbf{Where to start.}
Theorem~\ref{st:p1-sphere:upper} bounds a masked quadratic form
on the sphere. The mask can be discontinuous. The estimate
is uniform in the separation scale. This volume contains every
labelled input of the theorem in the working manuscript and
keeps the original numbering of that edition. It uses the sphere
measure defined by volume of cones. No optical estimates are
needed.

\bigskip
\noindent\textbf{The finite calculation.}
For a pair of unit vectors let $x=(1+z\cdot w)/2$. At the
degree chosen in Lemma~\ref{st:p1-sphere:comparison}, write
\[
 F_N(x)=\sum_{k=1}^N \frac{x^k}{k},\qquad
 A_zF_N(x)=(N+1)x^N-1 .
\]
Here $A_z$ is the negative sum of the squares of the three
rotation derivatives. The positive kernel $(N+1)x^N$ has
row mass $4\pi$. The rotation derivative removes the constant.
The energy estimate in Lemma~\ref{st:p1-sphere:density} follows
without taking a limit in $N$.

\medskip
\noindent\textbf{The sign.}
The mixed derivative of $F_N$ contains two terms. One is a
nonnegative form by induction on the power of $x$. Subtracting it
leaves the desired pair of projections with a polynomial weight.
The error from replacing this weight by the true masked kernel
has bounded row and column integrals. The conclusion is an
upper bound on the signed form. Taking absolute values before
the subtraction would lose this argument.

\medskip
\noindent\textbf{Scope.}
The text uses elementary real algebra, finite sums and the
measure and integration facts identified in each proof. The
library references pertain to the manuscript's mathlib revision.
No formal verification is asserted.

\bigskip
\tableofcontents
\clearpage
"""
if given:
    intro=r"""
\begin{document}
\thispagestyle{empty}
\begin{center}
{\Large\bfseries Estimates on a given maximal development\par}
\medskip
{\large The bounded $L^2$ curvature theorem\par}
\medskip
{\small Second main theorem \quad December 2026}
\end{center}
\bigskip

\noindent\textbf{The quantifiers.}
Fix an upper bound $M$ for the sum of the initial $L^2$ sizes of
$\operatorname{Ric}$ and $\nabla k$, and a positive lower bound
$\nu$ for the initial volume radius at scales at most one.
The time $T$ depends only on these bounds. On a given smooth
admissible solution with clock interval $J$, the estimates apply
on $J\cap[0,T]$. No bound at a higher order is needed for the
low estimates. For any one $m\ge1$ assume only $P_m<\infty$ in
addition. The common time stays fixed.

\medskip
\noindent\textbf{Why finiteness needs a proof.}
Smoothness gives control on compact sets. A complete leaf can
be noncompact. The conditional estimate of
Lemma~\ref{st:zp-s208:prefix-estimate} requires a finite
supremum of the observer sum $H_m$ on a closed interval.
The purpose of Chapters 5--8 is to discharge that premise.
The key implications on the given solution are
\[
 \begin{aligned}
 P_m<\infty &\ \Longrightarrow\
      \sup_{[0,a]}H_m<\infty\quad\text{for some }a>0,\\
 \sup_{[0,a]}H_m<\infty &\ \Longrightarrow\
      \sup_{[0,a]}H_m\le B_m P_m\quad (a\le T).
 \end{aligned}
\]
Here $B_m$ is the prefix coefficient, and the intervals must
lie in $J$. At a possible first loss, lower semicontinuity gives
the same estimate on the limiting leaf. Intrinsic recovery then
allows another application of local finiteness in new leaf labels.

\medskip
\noindent\textbf{Scope.}
Theorem~\ref{thm:given-development} and the supporting arguments
are reproduced with the numbering of the full working manuscript.
References outside this selection point to
\texttt{curvature-working.pdf} when the two files are together
and the viewer supports links between documents.
The statement concerns an existing solution. The separate
existence theorem uses higher initial sizes at every order.
These arguments have not been formally verified.

\medskip
\tableofcontents
\clearpage
"""
base={}
def emit():
    content=[preamble,intro]
    for i,(name,group) in enumerate(sections,1):
        namefile=f'{i:02d}-'+re.sub('[^a-z0-9]+','-',name.lower()).strip('-')+'.tex'
        content.append(r'\input{chapters/'+namefile+'}%')
        piece=[r'\clearpage',r'\section*{'+str(i)+'. '+name+'}',
            r'\markboth{'+title+'}{'+name+'}']
        for x in group:
            v=index[x]
            a,b=map(int,v['number'].split('.'))
            piece+=[f"% {x}  {v['file']}.tex  {v['start']}--{v['end']}",
                      r'\setcounter{section}{%d}\setcounter{theorem}{%d}\setcounter{equation}{%d}'%(a,b-1,base.get(x,0)),
                      unit[x]]
        folder=dest/'chapters'
        folder.mkdir(exist_ok=True)
        (folder/namefile).write_text('\n\n'.join(piece)+'\n')
    target.write_text('\n\n'.join(content)+'\n\\end{document}\n')

def build(i):
    p=subprocess.run(['pdflatex','-interaction=nonstopmode','-halt-on-error','-file-line-error',
        '-output-directory='+str(temp),target.name],cwd=dest,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (temp/('pass%d.txt'%i)).write_bytes(p.stdout)
    if p.returncode:raise RuntimeError(p.stdout[-1800:])
    return read_aux(temp/(stem+'.aux'))
emit()
first=build(1)
assert first.keys()>=local,local-first.keys()
for x in allkeys:
    for k in LAB.findall(clean(unit[x])):
        if first[k][0]!=master[k][0]:
            assert first[k][2].startswith(('equation.','Item.')),(x,k,first[k],master[k])
            firstnum=int(first[k][0].split('.')[-1])
            base[x]=int(master[k][0].split('.')[-1])-firstnum
            break
if base:emit()
for i in [2,3,4,5]:
    labels=build(i)
    log=(temp/(stem+'.log')).read_text(errors='replace')
    if not re.search(r'Warning:|Rerun to get|Label\(s\) may have changed',log):break
assert not re.search(r'Warning:|Missing character|Overfull|Rerun to get|Label\(s\) may have changed|LaTeX Error|^!',log,re.M)
assert (temp/(stem+'.toc')).read_text().count(r'\contentsline {section}')==len(sections)
for k in local:assert labels[k][0]==master[k][0],(k,labels[k],master[k])
pages=int(re.search(r'Output written on .*?\((\d+) pages',log.replace('\n',''))[1])
pdf=ROOT/'output/pdf'/(stem+'.pdf')
shutil.copyfile(temp/(stem+'.pdf'),pdf)
align_pages(labels,(temp/(stem+'.aux')).read_text(errors='replace'),pdf,unit,stem+'-')
write(stem+'.tsv','chapter heading label number reader_page main_page file start end',
     ((i,h,x,v['number'],labels[x][1],v['page'],v['file'],v['start'],v['end'])
       for i,(h,group) in enumerate(sections,1) for x in group for v in [index[x]]))
s=dict(chapters=len(sections),units=len(unit),local_labels=len(local),external_labels=len(outside),pages=pages,
       sha256=hashlib.sha256(pdf.read_bytes()).hexdigest())
(out/(stem+'.json')).write_text(json.dumps(s,indent=2)+'\n')
print(s)
