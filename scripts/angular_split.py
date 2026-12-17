"""Reflow the working book at complete, labelled proof boundaries."""
from route import units, LAB, clean, write, re
from collections import Counter

# Each new file retains its upstream section and parent filename prefix.
# A name ending in ':' matches no result: use unique label suffixes only.
BREAKS={
    'S001-01': [('initial-size','initial-size'),('st:ff001-1:background','background'),
                ('thm:main','main'),('thm:given-development','given-development'),
                ('st:fe001-1:background','waves'),('st:fe001-1:graphs','graphs'),
                ('st:fe001-1:integrals','observer-integrals'),('st:fe001-1:graph-observer','local'),
                ('st:fe001-1:first-loss','propagation')],
    'S115-04': [('cap-frame','frames'),('massive','shear'),('ray-measure','heat'),
        ('operator-input','cap-operators'),('restriction','angular-assembly')],
    'S115-05': [('face','section-fields'),('shear-equation','angular-shear'),('gradients','alignment'),
        ('forms','sphere-forms'),('rotations','rotations'),('positive','mask')],
    'S136-04': [('signed-prefix','signed-prefix')],
    'S136-05': [('sectors','angular-faces'),('single','caps-products'),('domain','prepared-domain'),
        ('background','weights'),('adjoint','ordered-comparison'),('theorem','signed-estimate'),
        ('cross-data','sphere-map'),('cross-radial','synthesis'),('cross-coarea','face-control'),
        ('cut-cap','cap-bounds'),('flux','flux')],
    'S147-04': [('prefix-fields','five-fields'),('face-magnitude','numerical-choices'),
                ('optical','optical-charts')],
    'S147-05': [('broad-norms','angular-assembly'),('split','absorption'),
        ('normal-sector','normal-shear'),('weak','transverse-inputs')],
    'S147-06': [('separation','separation'),('scalar-pair','scalar-pair'),
        ('transport-pair','transport'),('geometry-pair','geometry'),('domain','domain-verification')],
    'S147-07': [('prepared-prefix','preparation'),('signed-test','cap-tests')],
    'S152-04': [('paths','qualitative-paths'),('rows','first-contact'),
        ('face-records','improved-geometry'),('angular','alignment'),('scalar','wave-data'),
        ('main','optical-output')],
    'S180-06': [('transverse-data','transverse-data'),('prepared','two-sizes'),
         ('pre-error','pre-error'),('errors','spectral-errors')],
    'S208-04': [('bases','ray-bases'),('units','unit-witnesses'),('registration','registration')],
}
# These families also belong to the optical argument. In each, preserve the
# authored proof order and prefer an existing subsection break.
MORE=set('022 023 024 025 055 056 057 058 059 060 061 062 063 064 065 066 067 068 069 070 071 074 089 091 093 094 095 096 098 099 100 101 102 108 109 110 111 112 113 114 115 116 117 118 119 121 123 129 131 132 133 134 135 136 137 139 140 142 143 144 145 146 147 152'.split())
def labels(s):
    return [(LAB.search(d)[1],i,j) for i,j,d,args,p in units(s) if LAB.search(d)]
def slug(x):
    return re.sub(r'[^a-z0-9]+','-',x.rsplit(':',1)[-1].lower()).strip('-')[:32] or 'lemmas'
def split_one(f,s):
    data=labels(s)
    if f not in BREAKS and (len(s)<34000 or len(data)<2):
        return [(f,s)]
    limits=[(0,'first')]
    if f in BREAKS:
        for suff,name in BREAKS[f]:
            options=[k for k,(x,i,j) in enumerate(data) if x==suff or x.endswith(':'+suff)]
            assert len(options)==1,(f,suff,options)
            if options[0]>0:limits.append((options[0],name))
    else:
        start=0
        for k,(x,i,j) in enumerate(data):
            if k<=start: continue
            prev=data[k-1][2]
            cut=s[data[start][1]:prev]
            big=j-data[start][1]>28500 or s[data[start][1]:j].count('\n')>555
            seam='\\subsection' in s[prev:i] and len(cut)>9000
            if big or seam:
                limits.append((k,slug(x)))
                start=k
    assert limits==sorted(limits) and len(limits)<27, (f,limits)
    pieces=[]
    for (a,name),(b,_) in zip(limits,limits[1:]+[(len(data),'')]):
        start=0 if a==0 else data[a-1][2]
        stop=len(s) if b==len(data) else data[b-1][2]
        t=s[start:stop].strip()+'\n'
        pieces.append((name,t))
    assert ''.join(t.strip() for n,t in pieces).replace('\n','').replace(' ','')==s.replace('\n','').replace(' ',''),(f,limits)
    if f=='S001-01':
        # The paragraph after the first theorem belongs to that theorem.
        d=dict(pieces)
        note,sep,second=d['given-development'].partition(r'\clearpage')
        assert sep
        d['main']+=note
        d['given-development']=sep+second
        pieces=[(k,d[k]) for k,_ in pieces]
    if f=='S136-05':
        # No cycle through a forward theorem. Supply the individual cap bounds,
        # then both reductions, then the final signed theorem.
        byname=dict(pieces)
        sequence=['first','angular-faces','caps-products','prepared-domain',
                  'cap-bounds','flux','weights','ordered-comparison','sphere-map',
                  'synthesis','face-control','signed-estimate']
        assert set(sequence)==byname.keys()
        pieces=[(name,byname[name]) for name in sequence]
        intro={
          'cap-bounds':r'\subsection{Single caps and the two boundary slices}',
          'sphere-map':r'\subsection{Changing from angles to the sphere of normals}',
          'face-control':r'\subsection{Coarea and the uniform angular bound}',
          'signed-estimate':r'\subsection{Conclusion of the signed estimate}',
        }
        pieces=[(n,(intro[n]+'\n\n' if n in intro else '')+t) for n,t in pieces]
    assert Counter(x for _,p in pieces for x in LAB.findall(clean(p)))==Counter(LAB.findall(clean(s)))
    return [(f if k==0 else f+chr(ord('a')+k)+'-'+n,t) for k,(n,t) in enumerate(pieces)]
def split_angular(kept,master):
    result={}; log=[]
    for f,s in kept.items():
        parts=split_one(f,s)
        if len(parts)>1:
            line='\\input{'+f+'}%\n'
            assert master.count(line)==1,f
            master=master.replace(line,''.join('\\input{'+name+'}%\n' for name,_ in parts))
        for name,body in parts:
            assert name not in result
            result[name]=body
            if body:
                ns=labels(body)
                log.append((f,name,body.count('\n'),len(body.encode()),len(ns),ns[0][0] if ns else '',ns[-1][0] if ns else ''))
    write('split-files.tsv','parent file lines bytes statements first last',log)
    write('angular-files.tsv','parent file lines bytes statements first last',
          (r for r in log if r[0][1:4] in MORE or r[0] in BREAKS))
    return result,master
