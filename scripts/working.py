"""Generate a separate dependency-pruned TeX working edition from the verified split."""
from route import *
from angular_split import split_angular
from tempfile import TemporaryDirectory
import itertools, shutil
work=ROOT/'manuscript'
pin_names={
 'Mathlib.Analysis.MeanInequalities':'Real.sum_mul_le_sqrt_mul_sqrt',
 'smul_apply':'MeasureTheory.Measure.smul_apply',
 'Euclidean.isCompact_closedBall':r'FiniteDimensional.proper_real} and \mathlib{ProperSpace.isCompact_closedBall',
 'Mathlib.Basic.ENNReal.Real':'Mathlib.Data.ENNReal.Real',
 'Mathlib.MeasureTheory.Measure.Continuity':'MeasureTheory.tendsto_measure_iInter_atTop',
 'Measurable.of_eval':'measurable_pi_lambda',
 'Pi.isTopologicalAddGroup':'Pi.topologicalAddGroup',
 'Submodule.isTopologicalAddGroup':'Submodule.topologicalAddGroup',
 'PseudoMetricSpace.toIsCompletelyPseudoMetrizableSpace':'PseudoMetricSpace.toIsCompletelPseudoMetrizableSpace',
 'FiniteDimensional.completeSpace':'FiniteDimensional.complete',
 'Submodule.instHasOrthogonalProjectionOfCompleteSpace':'Submodule.HasOrthogonalProjection.ofCompleteSpace',
 'MeasureTheory.NullMeasurableSet.const_smul':'MeasureTheory.Measure.NullMeasurableSet.const_smul',
 'tsum_le_tsum':'ENNReal.tsum_le_tsum',
 'tsum_eq_iSup_sum':'ENNReal.tsum_eq_iSup_sum',
 'ContinuousLinearMap.comp_hasFDerivAt':r'ContinuousLinearMap.hasFDerivAt} and \mathlib{HasFDerivAt.comp',
 'ContinuousLinearMap.comp_hasFDerivWithinAt':r'ContinuousLinearMap.hasFDerivAt} and \mathlib{HasFDerivAt.comp_hasFDerivWithinAt',
 'Real.exp_natCast_mul':'Real.exp_nat_mul',
 'MeasurableEmbedding.subtypeVal':'MeasurableEmbedding.subtype_coe',
 'ContinuousLinearEquiv.ofContinuousLinearMap':'ContinuousLinearEquiv.equivOfInverse',
 'IsUnit.one_sub_of_norm_lt_one':'isUnit_one_sub_of_norm_lt_one',
 'Submodule.isClosed_of_finiteDimensional':'Submodule.closed_of_finiteDimensional',
 'measurable_subtypeVal':'measurable_subtype_coe',
 'comap_subtypeVal_apply':'comap_subtype_coe_apply',
 'Real.log_one_add_le_self':'Real.log_le_sub_one_of_pos',
 'Metric.isCompact_closure_ball':r'Metric.isBounded_ball} and \mathlib{Bornology.IsBounded.isCompact_closure',
 'ContinuousMap.nnNorm_eq_iSup_nnNorm':'ContinuousMap.nnnorm_eq_iSup_nnnorm',
}
for x in ('coeFn_fourierLp','fourierBasis','fourierBasis_repr','fourierCoeff','fourierCoeff_eq_intervalIntegral','fourierLp','fourier_coe_apply','fourier_neg','hasSum_fourier_series_L2','orthonormal_fourier','span_fourierLp_closure_eq_top'):
    pin_names['AddCircle.'+x]=x
for x in ('Measurable.eNorm','AEMeasurable.eNorm','eNorm_eq_self','Real.eNorm_eq_ofReal_abs','MeasureTheory.eLpNormEssSup_eq_essSup_eNorm','MeasureTheory.eLpNorm_eq_lintegral_rpow_eNorm_toReal','MeasureTheory.eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top','MeasureTheory.eLpNorm_mono_eNorm_ae','MeasureTheory.eLpNorm_one_eq_lintegral_eNorm','MeasureTheory.eNorm_ae_le_eLpNormEssSup','MeasureTheory.hasFiniteIntegral_iff_eNorm','MeasureTheory.integral_norm_eq_lintegral_eNorm','MeasureTheory.meas_ge_le_mul_pow_eLpNorm_eNorm'):
    pin_names[x]=x.replace('eNorm','enorm')
for x in ('Convex.lipschitzOnWith_of_nnNorm_deriv_le','Convex.lipschitzOnWith_of_nnNorm_fderivWithin_le','Convex.lipschitzOnWith_of_nnNorm_fderiv_le','lipschitzWith_of_nnNorm_fderiv_le'):
    pin_names[x]=x.replace('nnNorm','nnnorm')
for x in ('eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm','eLpNorm_le_eLpNorm_mul_eLpNorm_of_eNorm','eLpNorm_le_eNorm_mul_eLpNorm_mul_eLpNorm','eLpNorm_le_eLpNorm_mul_eLpNorm'):
    pin_names['MeasureTheory.'+x]="MeasureTheory.eLpNorm_le_eLpNorm_mul_eLpNorm'_of_norm"
pin_names['MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos']='MeasureTheory.eLpNorm_le_eLpNorm_mul_rpow_measure_univ'
def typography(s):
    # Literal words in displays are read as products of variables by TeX.
    s=re.sub(r',(q?quad)\b',r',\\\1',s)
    s=re.sub(r'\{(\\[a-z]+(?:_i)?)\\choose(\\[a-z]+(?:_i)?)\}',r'\\binom{\1}{\2}',s)
    s=re.sub(r'\\refstepcounter\{subsection\}\\label\{PIII:sec:gowinda\d+\}', '',s)
    s=s.replace('The status of each part is recorded in','The scope of this working edition is described in')
    # Keep formula typesetting in the table of contents and give PDF outlines plain text.
    short={r'\nabla_N a':'the normal derivative of a',r'\nabla_N^2a':'its second normal derivative',
           r'\square B':'the wave operator applied to B',r'P_{t,u}':'P(t,u)',r'\mathcal{H}_u':'H(u)',
           r'\Sigma_t':'Sigma(t)',r'P_u':'P(u)',r'\underline{L}\underline{L}\operatorname{tr}\chi':'the second transverse derivative of the expansion',
           r'\snabla_{\underline{L}}(\zeta)':'the torsion derivative',r'\underline{L}\underline{L}(b)':'the second transverse derivative of b'}
    def section(m):
        a,b=m[1],m[2]
        return a+re.sub(r'\$([^$]+)\$',lambda u:r'\texorpdfstring{'+u[0]+'}{'+short.get(u[1],u[1].replace('^',''))+'}',b)
    return re.sub(r'^(\\section\{)(.*)$',section,s,flags=re.M)
def apply(folder):
    from readiness_patch import changes as read_changes, replace_units
    corrections=read_changes()
    changes=collections.defaultdict(list)
    redirects={v['old']:v['new'] for v in rows(ROOT/'repairs/foundations/redirect.tsv')}
    for recipe in sorted((ROOT/'repairs').glob('*/apply.tsv')):
        for v in rows(recipe):
            name=v['replacement']
            patch='' if name=='-' else (recipe.parent/name).read_text().rstrip('\n')+'\n'
            changes[v['file']].append((int(v['start']),int(v['end']),patch,recipe.parent.name,name))
    for f,s in files():
        lines=s.splitlines(keepends=True)
        stop=len(lines)+1
        for a,b,patch,group,name in sorted(changes.pop(f,[]),reverse=True):
            assert 5<=a<=b<stop,(f,a,b,stop)
            lines[a-1:b]=[patch]
            stop=a
        s=''.join(lines[4:])
        for old in ('eLpNorm_le_eLpNorm_mul_eLpNorm_ennreal','eLpNorm_const_mul_ennreal'):
            s=s.replace(r'\mathlib{MeasureTheory.'+old+'}',r'{}Lemma~\ref{st:common:extended-holder}')
        for x,y in redirects.items():
            s=s.replace(r'\ref{'+x+'}',r'\ref{'+y+'}')
        # RSFS has uppercase glyphs only. Keep the acceleration family distinct from the scalar a.
        s=s.replace(r'\mathscr a',r'\mathfrak a')
        s=s.replace(r'{k\choose j}',r'\binom{k}{j}').replace(r'\sum_{l_1+l_2+l_3=l\atop r_1+r_2+r_3=r}',r'\sum_{\substack{l_1+l_2+l_3=l\\ r_1+r_2+r_3=r}}')
        s=re.sub(r'(\\begin\{(?:aligned|gathered)\}\s*)(?=\[)',r'\1\\relax ',s)
        s=s.replace(r'{r_*\over 192 C_1e^K}',r'\frac{r_*}{192 C_1 e^K}').replace(r'{2\over R^2}',r'\frac{2}{R^2}')
        if f=='S148-01':
            # The separate ST definition is outside both closures. Its two
            # old display names must not be used by the retained introduction.
            a=s.index('This section defines the half-wave parametrix')
            b=s.index(r'\begin{definition}',a)
            s=s[:a]+r'''This section defines the half-wave parametrix, its amplitude
operators and its frequency pieces on a framed maximal slab.
Theorem~\ref{ST:cor:strichl4} gives the annular $L^4(\mathcal M)$
estimates for the first and second spatial frame derivatives.
For the high bands and the separate low-frequency estimate on
the same window see Theorem~\ref{st:a20-fixed-bands:estimates}.

'''+s[b:]
            a=s.index(r'By Definition~\ref{st:strichartz:setting}(4)--(5), each such')
            b=s.index(r'\begin{',a)
            assert '(ST2)' in s[a:b] and r'\end{' not in s[a:b]
            s=s[:a]+s[b:]
        if f=='S172-01':
            old=r'''Use the energy identity
of that lemma for $h\in L^{6/5}$ and part (1) of
Theorem~\ref{st:a25-leaf-inverse:hessians} for $h\in L^{3/2}$.'''
            assert s.count(old)==1
            s=s.replace(old,r'''For $h\in L^{6/5}$, the last assertion of
Lemma~\ref{st:a25-leaf-inverse:sobolev} applies to this weak
equation and gives the global energy identity. Independently,
for $h\in L^{3/2}$ apply part (1) of
Theorem~\ref{st:a25-leaf-inverse:hessians}.''')
            old=r'''on open subsets. The scalar wave operator therefore gives
\[
 \|\square B\|_{L^2_tL^6}'''
            assert s.count(old)==1
            s=s.replace(old,r'''on open subsets. For each independent scalar entry $B_c$,
the forcing theorem therefore gives
\[
 \|\square B_c\|_{L^2_tL^6}''')
        if f=='S028-03':
            old=r'\subsection{The single-branch inverse and the fixed homogeneous target}'
            assert s.count(old)==1
            s=s.replace(old,r'\subsection{The fixed homogeneous target}')
        if f=='S053-01':
            old=r'For smooth maximal vacuum data on $B_1$ with small $H^2\times H^1$ norm the section constructs'
            assert s.count(old)==1
            s=s.replace(old,r"""Suppose the data are smooth near $\overline B_1$, satisfy the maximal
vacuum constraints on $B_1$, and have small
$\|\bar g-e\|_{H^2(B_1)}+\|\bar k\|_{H^1(B_1)}$.
This section constructs""")
        s=typography(s)
        # A few background statements supply all their sources inline.
        s=re.sub(r'(?m)^\\uses\{[ \t]*\}[ \t]*\n','',s)
        s=MATH.sub(lambda m: r'\mathlib{'+pin_names.get(m[1],m[1])+'}',s)
        (folder/(f+'.tex')).write_text(replace_units(s,corrections.pop(f,{})))
    assert not changes,changes
    assert not corrections,corrections.keys()
    write('name-changes.tsv','original replacement', ((n,v.replace(r'} and \mathlib{',' + ')) for n,v in sorted(pin_names.items())))
def main_tex(kept):
    t=(src/'main.tex').read_text().split('\n',1)[1]
    t=re.sub(r'\\input\{(S\d+-\d+)\}%\n',lambda m: m[0] if m[1] in kept else '',t)
    t=t.replace('Limiting developments at low regularity','Uniqueness of normalized maximal foliations')
    t=t.replace('A detailed proof on the foundation of mathlib,','Smooth maximal developments and uniform estimates,').replace('prepared as a basis for formalization','with explicit dependencies for formalization')
    t=t.replace('Working draft, December 2026','Revised working draft, December 2026')
    t=t.replace('This text presents the theorem and its proof on the foundation of the library mathlib. The proofs in this draft have not yet been verified.', 'This draft aims to use only the results of a fixed revision of mathlib as background. The argument and its library dependencies are still under review.')
    t=t.replace(r'\texttt{\detokenize{#1}}',r'\ifmmode\text{\texttt{\detokenize{#1}}}\else\nolinkurl{#1}\fi')
    t=re.sub(r'(?m)^% a reference to a statement that was moved.*\n\\newcommand\{\\removedref\}.*\n','',t)
    t=t.replace(r'\newcommand{\uses}[1]{\par\smallskip\noindent\textit{Uses.} #1\par}',r'\newcommand{\uses}[1]{\par\smallskip\begingroup\small\raggedright\noindent\textit{Uses.} #1\par\endgroup}')
    t=re.sub(r'(?m)^\\(?:newcounter\{openpoint\}|newcommand\{\\(?:proofsource|openpoint)\}).*\n','',t)
    t=re.sub(r'(?m)^% Annotations of the skeleton pass:.*$', '% Dependencies and pinned library references.',t)
    return t
THEOREMS=('thm:main','thm:given-development')
def order(c):
    active=closure(c.edges,THEOREMS)
    topo=list(graphlib.TopologicalSorter({x:sorted(c.edges[x]) for x in c.rec if x in active}).static_order())
    depth={}
    for x in topo:
        depth[x]=max([depth[y]+1 for y in c.edges[x]] or [0])
    return active,depth
heading=re.compile(r'^\\((?:sub)*section|paragraph)\*?\{',re.M)
def blocks(s):
    # Do not split heading arguments at nested TeX braces.
    j=0
    for m in heading.finditer(s):
        if j>m.start(): continue
        a=m.start()
        b=balanced(s,m.end())
        labels=re.match(r'(?:\s*\\label\{[^}]+\})*',s[b:])[0]
        if a>j:yield '',s[j:a]
        j=b+len(labels)
        yield m[1],s[a:j]
    if j<len(s):yield '',s[j:]
def prune(c,folder):
    active,depth=order(c)
    lives={x for x in c.owner if c.owner[x] in active}
    known= lives | set(LAB.findall(main_tex(set(c.text)))) | {'KRS:const','KRS:EVE'}
    for f,s in c.text.items():
        for k,t in blocks(s):
            if k: known.update(LAB.findall(t))
    kept={}
    removed=[]
    def extras(f,s,i):
        if f[:4] in ['S001','S002','S003']:
            return s
        acc=[]
        for kind,t in blocks(s):
            if kind:
                acc.append(t)
                continue
            t=clean(t).strip()
            if not t: continue
            bad=set(REF.findall(t))-known
            if bad or r'\removedref{' in t or r'\openpoint{' in t:
                removed.append((f,i,','.join(sorted(bad)),t[:130].replace('\n',' ')))
            else:acc.append(t)
        return '\n\n'.join(acc)
    for section,group in itertools.groupby(c.text,key=lambda x:x[:4]):
        if section in {'S058','S108','S129','S142'}:
            # Checked introductions to retired sections. Never drop a live argument.
            assert not any(c.rec[x]['f'][:4]==section for x in active)
            for f in group:
                removed.append((f,0,'retired section',clean(c.text[f]).strip()[:130].replace('\n',' ')))
            continue
        pieces=[]
        for f in group:
            s=c.text[f]
            j=0
            txt=[]
            for a,b,d,args,p in units(s):
                txt.append(extras(f,s[j:a],j))
                labels=LAB.findall(d)
                if labels and labels[0] in active:
                    txt.append(s[a:b])
                j=b
            txt.append(extras(f,s[j:],j))
            for k,t in blocks('\n\n'.join(txt)):
                t=t.strip()
                if t:pieces.append((f,k,t))
        # A heading is kept if content precedes the next heading at its level or above.
        levels={'section':1,'subsection':2,'subsubsection':3,'paragraph':4}
        need=0
        outpieces=[]
        for f,k,t in reversed(pieces):
            if k and levels[k]>=need:continue
            if k:need=levels[k]
            else:need=5
            outpieces.append((f,t))
        for f,g in itertools.groupby(reversed(outpieces),key=lambda p:p[0]):
            content='\n\n'.join(t for _,t in g)
            content=re.sub(r'\n{3,}','\n\n',content).strip()
            if content:kept[f]=content+'\n'
    kept,master=split_angular(kept,main_tex(kept))
    for f,s in kept.items():
        (folder/(f+'.tex')).write_text(s)
    (folder/'BIBLIOGRAPHY.tex').write_text('\n'.join((src/'BIBLIOGRAPHY.tex').read_text().splitlines()[4:])+'\n')
    (folder/'main.tex').write_text(master)
    write('excluded-prose.tsv','file patched_offset unresolved_targets initial_text',removed)
    return active
def check(folder,active):
    c=Corpus(folder)
    g=c.edges
    r=c.rec
    act,depth=order(c)
    assert active==act==set(r),(act-active,active-act,set(r)-act)
    assert not c.unnamed
    whole=clean('\n'.join(p.read_text() for p in sorted(folder.glob('*.tex'))))
    names=collections.Counter(LAB.findall(whole))
    missing=set(REF.findall(whole))-set(names)
    assert not missing,missing
    assert max(names.values())==1,[k for k in names if names[k]>1]
    for f,s in c.text.items():
        assert not re.search(r'\\(?:openpoint|removedref)\{',s),f
        stack=[]
        for m in re.finditer(r'\\(begin|end)\{([^}]+)\}',clean(s)):
            if m[1]=='begin':stack.append(m[2])
            else:assert stack and stack.pop()==m[2],(f,m[2],s[m.start()-80:m.end()+40])
        assert not stack,(f,stack)
    assert all(v['proof'] or v['kind'] in ['definition','remark'] for v in r.values())
    original=(src/'S001-01.tex').read_text()
    assert r['thm:main']['decl'] in original
    assert c.unowned==[('def:maximal-data','KRS:const')],c.unowned
    construction=closure(g,[THEOREMS[0]])
    given=closure(g,[THEOREMS[1]])
    assert not {'thm:main','st:a21-main:assembly','st:fd208-2:reach',
                'st:main:continuation','st:fd208-2:data','st:xt-208:regular-seed'}&given
    assert {'st:main:a-priori','st:zp-s208:prefix-estimate','st:fe001-1:local',
            'st:fe001-1:propagation','st:fe001-1:graphs','st:fe001-1:waves'}<=given
    assert given-construction=={x for x in r if x.startswith('st:fe001-1:')}|{THEOREMS[1]}
    assert not {'st:fe001-1:propagation','st:zp-s208:prefix-estimate',
                'st:xt-208:higher-choice','st:fd208-1:branch-observer',
                'st:zp-s208:regular-prefix',*THEOREMS} & closure(g,['st:fe001-1:local'])
    meta={x['label']:x for x in rows(out/'order.tsv')}
    write('working-order.tsv','depth label file start end bytes kind proof direct_inputs upstream_file upstream_start',((depth[x],x,r[x]['f'],r[x]['line'],r[x]['end'],r[x]['size'],r[x]['kind'],int(bool(r[x]['proof'])),len(g[x]),meta.get(x,{}).get('file',''),meta.get(x,{}).get('start','')) for x in sorted(r,key=lambda x:(depth[x],r[x]['f'],r[x]['line']))))
    write('working-edges.tsv','from requires cited_in_content cited_in_uses',((x,y,int(y in r[x]['content']),int(y in r[x]['uses'])) for x in r for y in sorted(g[x])))
    write('excluded.tsv','label source start on_original_route title',((x,v['file'],v['start'],v['full'],v['title']) for x,v in meta.items() if x not in r))
    write('working-mathlib.tsv','name mentions first',((k,len(v),v[0]) for k,v in sorted(c.names.items())))
    print('working:',len(c.text),'files,',len(act),'units,',len(names),'labels,',sum(map(len,g.values())),'edges, depth',max(depth.values()),'names',len(c.names),'body bytes',c.total(r),'TeX bytes',sum(f.stat().st_size for f in folder.glob('*.tex')))
def build():
    verify()
    with TemporaryDirectory() as t, TemporaryDirectory() as u:
        fold=Path(t)
        apply(fold)
        c=Corpus(fold)
        a=prune(c,Path(u))
        del c
        check(Path(u),a)
        work.mkdir(exist_ok=True)
        # Only clean generated pieces known to the previous master.
        prior=set(re.findall(r'\\input\{(S\d+-\d+[a-z0-9-]*)\}',(work/'main.tex').read_text())) if (work/'main.tex').exists() else set()
        for f in work.glob('S[0-9]*.tex'):
            if not (Path(u)/f.name).is_file() and f.stem in prior:f.unlink()
        for f in Path(u).glob('*.tex'):shutil.copyfile(f,work/f.name)
if __name__=='__main__':build()
