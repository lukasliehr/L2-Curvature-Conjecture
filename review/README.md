# Section and review index

Read the [theorem scopes and instructions](../README.md) first. Each PDF link goes to the first page of a section. Each source link goes to its heading. The packet column lists consecutive excerpts of that part, including its introductory prose.

The 472 part packets follow the printed text. The 459 batches in [dependency order](order.tsv) put each recorded input before its users. The two systems cover the same labelled arguments. A single batch can draw from several parts.

Run these commands from the repository root. The first example lists the packets for Part 8. The last one prints a batch in dependency order.

~~~sh
python3 review/review.py part 8
python3 review/review.py packet 08.01
python3 review/review.py batch 1
~~~

Later citations count distinct pairs of labelled arguments. Prose outside those arguments and implicit mathematical assumptions require separate review.

## Part 1 · The main theorems and Fourier analysis

[part01.tex](../part01.tex) · [PDF pp. 6–86](../main.pdf#page=6) · 91 arguments · 22 packets · 177 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 1 | [Introduction and main theorems](../part01.tex#L5) | [6](../main.pdf#page=6) | 01.01–01.11 |
| 2 | [Organization of the proof](../part01.tex#L3116) | [35](../main.pdf#page=35) | 01.11 |
| 3 | [Foundation, conventions and status](../part01.tex#L3258) | [36](../main.pdf#page=36) | 01.11 |
| 4 | [Fourier transform, Sobolev spaces and traces on Euclidean space](../part01.tex#L3448) | [38](../main.pdf#page=38) | 01.11–01.20 |
| 5 | [Weighted Sobolev spaces and asymptotically flat data](../part01.tex#L7390) | [77](../main.pdf#page=77) | 01.20–01.22 |

## Part 2 · Energy spaces, operators and geometric identities

[part02.tex](../part02.tex) · [PDF pp. 87–193](../main.pdf#page=87) · 164 arguments · 25 packets · 55 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 6 | [Coercive energy equations and their parameter derivatives](../part02.tex#L5) | [87](../main.pdf#page=87) | 02.01–02.06 |
| 7 | [Homogeneous estimates, rotations and scalar potentials](../part02.tex#L2302) | [109](../main.pdf#page=109) | 02.06–02.10 |
| 8 | [Interpolation, localization, and the closure of regional energies](../part02.tex#L4327) | [129](../main.pdf#page=129) | 02.10–02.13 |
| 9 | [Operator estimates and completion](../part02.tex#L5690) | [142](../main.pdf#page=142) | 02.13–02.15 |
| 10 | [Geometric identities and conventions](../part02.tex#L6363) | [149](../main.pdf#page=149) | 02.15–02.25 |

## Part 3 · Elliptic regularity and the harmonic radius

[part03.tex](../part03.tex) · [PDF pp. 194–297](../main.pdf#page=194) · 165 arguments · 25 packets · 38 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 11 | [Singular integrals, Lorentz spaces and local elliptic regularity](../part03.tex#L5) | [194](../main.pdf#page=194) | 03.01–03.05 |
| 12 | [Euclidean volume and the cube estimate](../part03.tex#L1942) | [213](../main.pdf#page=213) | 03.05–03.06 |
| 13 | [Global energy normalization and scalar potentials](../part03.tex#L2280) | [216](../main.pdf#page=216) | 03.06–03.08 |
| 14 | [Coordinate calculus and radial integration](../part03.tex#L3345) | [227](../main.pdf#page=227) | 03.08–03.09 |
| 15 | [A coordinate differentiability criterion](../part03.tex#L3491) | [229](../main.pdf#page=229) | 03.09 |
| 16 | [Weighted scalar inverses on Euclidean ends](../part03.tex#L3529) | [230](../main.pdf#page=230) | 03.09–03.15 |
| 17 | [The harmonic radius under $L^2$ curvature and volume bounds](../part03.tex#L6193) | [255](../main.pdf#page=255) | 03.15–03.25 |

## Part 4 · Wave energy and the parabolic graph equation

[part04.tex](../part04.tex) · [PDF pp. 298–375](../main.pdf#page=298) · 116 arguments · 17 packets · 10 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 18 | [Linear wave equations: energy, domain of dependence and existence](../part04.tex#L5) | [298](../main.pdf#page=298) | 04.01–04.05 |
| 19 | [The Bel–Robinson tensor and the curvature energy current](../part04.tex#L1848) | [316](../main.pdf#page=316) | 04.05–04.11 |
| 20 | [Heat equations and local construction of the initial phase](../part04.tex#L4867) | [345](../main.pdf#page=345) | 04.11–04.15 |
| 21 | [Continuation of the initial graph](../part04.tex#L6728) | [363](../main.pdf#page=363) | 04.15–04.17 |

## Part 5 · Heat flow, trace estimates and local existence

[part05.tex](../part05.tex) · [PDF pp. 376–486](../main.pdf#page=376) · 150 arguments · 26 packets · 30 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 22 | [Connection forms, heat profiles and spectral bands](../part05.tex#L5) | [376](../main.pdf#page=376) | 05.01–05.06 |
| 23 | [Product estimates on planes and the sharp trace theorem](../part05.tex#L2132) | [397](../main.pdf#page=397) | 05.06–05.13 |
| 24 | [A smooth extension operator from the ball](../part05.tex#L5503) | [430](../main.pdf#page=430) | 05.13–05.14 |
| 25 | [Exterior inverses by integration in cones](../part05.tex#L5852) | [434](../main.pdf#page=434) | 05.14–05.15 |
| 26 | [The initial Cauchy map by frequency cutoff](../part05.tex#L6390) | [439](../main.pdf#page=439) | 05.15–05.17 |
| 27 | [Local existence for the reduced Einstein equations](../part05.tex#L7387) | [448](../main.pdf#page=448) | 05.17–05.26 |

## Part 6 · Maximal graphs, null measures and registration

[part06.tex](../part06.tex) · [PDF pp. 487–590](../main.pdf#page=487) · 143 arguments · 25 packets · 47 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 28 | [Maximal graphs](../part06.tex#L5) | [487](../main.pdf#page=487) | 06.01–06.07 |
| 29 | [Characteristics of the eikonal equation and a global chart criterion](../part06.tex#L2795) | [513](../main.pdf#page=513) | 06.07–06.12 |
| 30 | [Volume densities, the coarea formula and measures on null hypersurfaces](../part06.tex#L4774) | [531](../main.pdf#page=531) | 06.12–06.17 |
| 31 | [Fractional integration, interpolation and an abstract Strichartz estimate](../part06.tex#L7033) | [554](../main.pdf#page=554) | 06.17–06.20 |
| 32 | [A registration map and compact comparison domains](../part06.tex#L8362) | [568](../main.pdf#page=568) | 06.20–06.25 |

## Part 7 · Small data and the Coulomb frame

[part07.tex](../part07.tex) · [PDF pp. 591–702](../main.pdf#page=591) · 169 arguments · 27 packets · 48 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 33 | [Geometric norms and small initial data](../part07.tex#L5) | [591](../main.pdf#page=591) | 07.01–07.02 |
| 34 | [Small data in rescaled harmonic coordinates](../part07.tex#L471) | [595](../main.pdf#page=595) | 07.02–07.03 |
| 35 | [Preliminaries for the small-data theorem](../part07.tex#L956) | [599](../main.pdf#page=599) | 07.03–07.05 |
| 36 | [Strategy of the proof](../part07.tex#L2249) | [611](../main.pdf#page=611) | 07.05–07.12 |
| 37 | [Connection conventions and the resulting equations](../part07.tex#L4999) | [637](../main.pdf#page=637) | 07.12–07.20 |
| 38 | [The sign of the curvature source in the wave equation](../part07.tex#L8611) | [670](../main.pdf#page=670) | 07.20 |
| 39 | [The initial Coulomb frame](../part07.tex#L8903) | [673](../main.pdf#page=673) | 07.20–07.23 |
| 40 | [The Coulomb frame on later slices](../part07.tex#L10342) | [686](../main.pdf#page=686) | 07.23–07.27 |

## Part 8 · Constraint extension and the initial optical function

[part08.tex](../part08.tex) · [PDF pp. 703–813](../main.pdf#page=703) · 134 arguments · 27 packets · 21 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 41 | [Preliminaries for the constraint extension](../part08.tex#L6) | [703](../main.pdf#page=703) | 08.01 |
| 42 | [A regularity-preserving choice of the extension](../part08.tex#L53) | [703](../main.pdf#page=703) | 08.01–08.04 |
| 43 | [Estimates for the extension on an annulus and an auxiliary cutoff](../part08.tex#L1411) | [716](../main.pdf#page=716) | 08.04 |
| 44 | [Local existence of the initial foliation](../part08.tex#L1784) | [719](../main.pdf#page=719) | 08.04–08.05 |
| 45 | [Continuation of the initial phase and the chart bootstrap](../part08.tex#L2182) | [723](../main.pdf#page=723) | 08.05–08.08 |
| 46 | [Constraint defects in the auxiliary initial-phase construction](../part08.tex#L3227) | [733](../main.pdf#page=733) | 08.08–08.09 |
| 47 | [Plane estimates for the initial strip](../part08.tex#L3848) | [738](../main.pdf#page=738) | 08.09 |
| 48 | [Graph estimates for the initial phase](../part08.tex#L3898) | [739](../main.pdf#page=739) | 08.09–08.10 |
| 49 | [Angular derivatives of the initial phase and their traces](../part08.tex#L4097) | [741](../main.pdf#page=741) | 08.10–08.19 |
| 50 | [Differentiation on a closed slab](../part08.tex#L8545) | [781](../main.pdf#page=781) | 08.19–08.20 |
| 51 | [A radial cutoff](../part08.tex#L8911) | [784](../main.pdf#page=784) | 08.20 |
| 52 | [Calculus inequalities on the initial slice](../part08.tex#L8963) | [785](../main.pdf#page=785) | 08.20 |
| 53 | [Construction of the foliation and regularity with respect to $x$](../part08.tex#L9006) | [785](../main.pdf#page=785) | 08.20–08.25 |
| 54 | [Littlewood-Paley theory on $P_u$ and consequences](../part08.tex#L11464) | [807](../main.pdf#page=807) | 08.25–08.26 |
| 55 | [Estimates for $\nabla _N a$ and $\nabla _N^2a$](../part08.tex#L11532) | [808](../main.pdf#page=808) | 08.26–08.27 |

## Part 9 · Fourier integral operators and the initial inverse

[part09.tex](../part09.tex) · [PDF pp. 814–876](../main.pdf#page=814) · 75 arguments · 19 packets · 7 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 56 | [Angular frequency and Lebesgue measure](../part09.tex#L5) | [814](../main.pdf#page=814) | 09.01 |
| 57 | [Segment estimates in Cartesian coordinates](../part09.tex#L138) | [815](../main.pdf#page=815) | 09.01 |
| 58 | [Area and distance on an angular cap](../part09.tex#L217) | [816](../main.pdf#page=816) | 09.01 |
| 59 | [The diagonal term of the lower bound in a common chart](../part09.tex#L262) | [816](../main.pdf#page=816) | 09.01–09.02 |
| 60 | [Almost orthogonality in the radial frequency](../part09.tex#L502) | [818](../main.pdf#page=818) | 09.02 |
| 61 | [Products and oscillatory factors](../part09.tex#L728) | [820](../main.pdf#page=820) | 09.02 |
| 62 | [Tangential adjoints and the double-divergence identities](../part09.tex#L832) | [822](../main.pdf#page=822) | 09.02–09.05 |
| 63 | [Global upper and lower bounds from the frequency-localized estimates](../part09.tex#L2342) | [836](../main.pdf#page=836) | 09.05–09.09 |
| 64 | [Products and interpolation in Lebesgue spaces](../part09.tex#L4209) | [853](../main.pdf#page=853) | 09.09–09.10 |
| 65 | [The initial inverse for an asymptotically flat metric](../part09.tex#L4258) | [853](../main.pdf#page=853) | 09.10 |
| 66 | [Upper and lower bounds for the initial operators](../part09.tex#L4488) | [855](../main.pdf#page=855) | 09.10–09.16 |
| 67 | [Inversion of the initial data map](../part09.tex#L5724) | [866](../main.pdf#page=866) | 09.16 |
| 68 | [The form of the initial inverse used in the sequel](../part09.tex#L5908) | [868](../main.pdf#page=868) | 09.16–09.19 |

## Part 10 · Exterior geometry, transported frames and cap traces

[part10.tex](../part10.tex) · [PDF pp. 877–963](../main.pdf#page=877) · 125 arguments · 21 packets · 36 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 69 | [Normalization and exterior estimates for the optical functions](../part10.tex#L5) | [877](../main.pdf#page=877) | 10.01–10.05 |
| 70 | [Exterior geometry of the optical functions](../part10.tex#L2209) | [897](../main.pdf#page=897) | 10.05–10.10 |
| 71 | [Component energies and products on planes](../part10.tex#L4551) | [918](../main.pdf#page=918) | 10.10–10.12 |
| 72 | [Parallel frames and physical cap traces](../part10.tex#L5517) | [927](../main.pdf#page=927) | 10.12–10.18 |
| 73 | [Main results on the space-time phase](../part10.tex#L7970) | [949](../main.pdf#page=949) | 10.18–10.21 |
| 74 | [Induced connections on optical sections](../part10.tex#L9418) | [962](../main.pdf#page=962) | 10.21 |

## Part 11 · Optical estimates and curvature potentials

[part11.tex](../part11.tex) · [PDF pp. 964–1060](../main.pdf#page=964) · 131 arguments · 23 packets · 17 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 75 | [First-order optical geometry under the bootstrap assumptions](../part11.tex#L5) | [964](../main.pdf#page=964) | 11.01–11.09 |
| 76 | [The Hodge decomposition on complete planes](../part11.tex#L3808) | [999](../main.pdf#page=999) | 11.09–11.14 |
| 77 | [The sharp bound for the expansion](../part11.tex#L6301) | [1023](../main.pdf#page=1023) | 11.14–11.19 |
| 78 | [Transported coordinates and curvature potentials](../part11.tex#L8441) | [1042](../main.pdf#page=1042) | 11.19–11.20 |
| 79 | [First angular derivatives: proofs](../part11.tex#L8914) | [1046](../main.pdf#page=1046) | 11.20–11.23 |

## Part 12 · Angular alignment and the optical bootstrap

[part12.tex](../part12.tex) · [PDF pp. 1061–1145](../main.pdf#page=1061) · 109 arguments · 23 packets · 33 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 80 | [Angular alignment and the cap estimates](../part12.tex#L5) | [1061](../main.pdf#page=1061) | 12.01–12.14 |
| 81 | [Splitting the shear and estimating its square](../part12.tex#L5455) | [1110](../main.pdf#page=1110) | 12.14–12.18 |
| 82 | [Angular comparison for cutoff torsion](../part12.tex#L7295) | [1127](../main.pdf#page=1127) | 12.18–12.20 |
| 83 | [Exterior geometry of the normal product](../part12.tex#L8075) | [1134](../main.pdf#page=1134) | 12.20 |
| 84 | [Order of the optical bootstrap and the first global chart](../part12.tex#L8117) | [1134](../main.pdf#page=1134) | 12.20–12.23 |

## Part 13 · Signed angular sums and shear

[part13.tex](../part13.tex) · [PDF pp. 1146–1215](../main.pdf#page=1146) · 93 arguments · 17 packets · 66 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 85 | [Phase and frame conventions for the error estimates](../part13.tex#L5) | [1146](../main.pdf#page=1146) | 13.01 |
| 86 | [Radial Plancherel on an angular cap](../part13.tex#L131) | [1147](../main.pdf#page=1147) | 13.01 |
| 87 | [Distance in a global Euclidean chart](../part13.tex#L252) | [1148](../main.pdf#page=1148) | 13.01 |
| 88 | [The exterior operator for the lapse powers](../part13.tex#L312) | [1149](../main.pdf#page=1149) | 13.01–13.02 |
| 89 | [The scalar length of a smooth section](../part13.tex#L931) | [1155](../main.pdf#page=1155) | 13.02–13.03 |
| 90 | [Summation over angles for the scalar lapse family](../part13.tex#L976) | [1155](../main.pdf#page=1155) | 13.03–13.11 |
| 91 | [Physical cap pairs and the second null adjoint](../part13.tex#L4697) | [1190](../main.pdf#page=1190) | 13.11–13.13 |
| 92 | [The shear cross term](../part13.tex#L5333) | [1195](../main.pdf#page=1195) | 13.13–13.16 |
| 93 | [The transport part of the Gram kernel](../part13.tex#L6840) | [1209](../main.pdf#page=1209) | 13.16–13.17 |

## Part 14 · Quadratic contractions and the scalar error

[part14.tex](../part14.tex) · [PDF pp. 1216–1300](../main.pdf#page=1216) · 105 arguments · 23 packets · 55 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 94 | [Contractions in the $A$ terms](../part14.tex#L5) | [1216](../main.pdf#page=1216) | 14.01–14.03 |
| 95 | [Contractions in the $B^2$ terms](../part14.tex#L1307) | [1228](../main.pdf#page=1228) | 14.03–14.09 |
| 96 | [Uniform Sobolev estimates on short null slabs](../part14.tex#L3772) | [1250](../main.pdf#page=1250) | 14.09–14.12 |
| 97 | [Volumes of Euclidean balls](../part14.tex#L5274) | [1264](../main.pdf#page=1264) | 14.12 |
| 98 | [The bound for the differentiated scalar error](../part14.tex#L5308) | [1264](../main.pdf#page=1264) | 14.12–14.23 |

## Part 15 · Strichartz estimates for the parametrix

[part15.tex](../part15.tex) · [PDF pp. 1301–1379](../main.pdf#page=1301) · 115 arguments · 21 packets · 74 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 99 | [The Strichartz estimates used in the proof](../part15.tex#L5) | [1301](../main.pdf#page=1301) | 15.01 |
| 100 | [Energy bounds for the amplitudes in the Strichartz estimate](../part15.tex#L417) | [1304](../main.pdf#page=1304) | 15.01–15.06 |
| 101 | [Geometry of rays and the dispersive kernel bound](../part15.tex#L2529) | [1325](../main.pdf#page=1325) | 15.06–15.08 |
| 102 | [Sublevel estimates for the phase](../part15.tex#L3287) | [1332](../main.pdf#page=1332) | 15.08 |
| 103 | [The sharp $L^4$ Strichartz estimate for the parametrix](../part15.tex#L3558) | [1334](../main.pdf#page=1334) | 15.08–15.21 |

## Part 16 · Wave representation and bilinear estimates

[part16.tex](../part16.tex) · [PDF pp. 1380–1481](../main.pdf#page=1380) · 137 arguments · 24 packets · 52 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 104 | [Leaf energy, the lapse and the connection potential](../part16.tex#L5) | [1380](../main.pdf#page=1380) | 16.01–16.06 |
| 105 | [Energy estimate for the wave equation on a curved background with bounded $L^2$ curvature](../part16.tex#L2421) | [1401](../main.pdf#page=1401) | 16.06–16.10 |
| 106 | [The temporal connection and curvature on the reference product](../part16.tex#L4274) | [1419](../main.pdf#page=1419) | 16.10–16.13 |
| 107 | [Parametrix for the wave equation](../part16.tex#L5420) | [1430](../main.pdf#page=1430) | 16.13 |
| 108 | [The parametrix representation at later times](../part16.tex#L5466) | [1430](../main.pdf#page=1430) | 16.13–16.17 |
| 109 | [Derivative forcing and the homogeneous inverse at later times](../part16.tex#L7357) | [1448](../main.pdf#page=1448) | 16.17–16.22 |
| 110 | [Fixed-phase bilinear and trilinear estimates (part 1)](../part16.tex#L9498) | [1468](../main.pdf#page=1468) | 16.22 |
| 111 | [Strichartz and bilinear estimates](../part16.tex#L9702) | [1470](../main.pdf#page=1470) | 16.22–16.24 |

## Part 17 · Elliptic recovery and higher derivatives

[part17.tex](../part17.tex) · [PDF pp. 1482–1570](../main.pdf#page=1482) · 138 arguments · 21 packets · 31 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 112 | [Derivative estimates for the connection potential](../part17.tex#L5) | [1482](../main.pdf#page=1482) | 17.01–17.04 |
| 113 | [Scalar inverses on the reference leaves](../part17.tex#L1763) | [1498](../main.pdf#page=1498) | 17.04–17.06 |
| 114 | [Spatial recovery and the temporal curl remainder](../part17.tex#L2579) | [1506](../main.pdf#page=1506) | 17.06–17.10 |
| 115 | [The temporal elliptic hierarchy at a fixed finite order](../part17.tex#L4605) | [1525](../main.pdf#page=1525) | 17.10–17.11 |
| 116 | [Finite-order elliptic recovery and the initial potential data](../part17.tex#L5239) | [1531](../main.pdf#page=1531) | 17.11–17.13 |
| 117 | [Induction on the order for the forcing of the potential](../part17.tex#L6193) | [1540](../main.pdf#page=1540) | 17.13–17.16 |
| 118 | [A common smallness threshold for all orders](../part17.tex#L7864) | [1556](../main.pdf#page=1556) | 17.16–17.21 |

## Part 18 · The bootstrap argument and transfer of the bounds

[part18.tex](../part18.tex) · [PDF pp. 1571–1681](../main.pdf#page=1571) · 138 arguments · 35 packets · 101 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 119 | [The bootstrap for the reference developments and its continuation](../part18.tex#L6) | [1571](../main.pdf#page=1571) | 18.01–18.21 |
| 120 | [Transfer of the estimates to the given maximal foliation](../part18.tex#L5992) | [1622](../main.pdf#page=1622) | 18.21–18.26 |
| 121 | [Initial curvature data and comparison of observers](../part18.tex#L8177) | [1642](../main.pdf#page=1642) | 18.26 |
| 122 | [The source of the curvature wave equation in Cartan form](../part18.tex#L8293) | [1644](../main.pdf#page=1644) | 18.26–18.29 |
| 123 | [A weak-$L^3$ bound for the temporal remainder](../part18.tex#L9432) | [1654](../main.pdf#page=1654) | 18.29 |
| 124 | [Regional scalar energy for curvature components](../part18.tex#L9810) | [1658](../main.pdf#page=1658) | 18.29–18.31 |
| 125 | [Registered windows and the curvature flux](../part18.tex#L10587) | [1665](../main.pdf#page=1665) | 18.31–18.35 |

## Part 19 · Higher-order energy and local continuation

[part19.tex](../part19.tex) · [PDF pp. 1682–1772](../main.pdf#page=1682) · 112 arguments · 23 packets · 86 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 126 | [Space-time jets on the initial slice in terms of intrinsic data](../part19.tex#L5) | [1682](../main.pdf#page=1682) | 19.01–19.02 |
| 127 | [Tame coordinate estimates at every order](../part19.tex#L862) | [1690](../main.pdf#page=1690) | 19.02–19.06 |
| 128 | [Data on past caps and traces on moving balls](../part19.tex#L2363) | [1703](../main.pdf#page=1703) | 19.06 |
| 129 | [Null divergence and the reference bounds](../part19.tex#L2579) | [1706](../main.pdf#page=1706) | 19.06 |
| 130 | [Regional energy estimates at all orders](../part19.tex#L2743) | [1707](../main.pdf#page=1707) | 19.06–19.11 |
| 131 | [Uniform local continuation for the reference developments](../part19.tex#L4897) | [1727](../main.pdf#page=1727) | 19.11–19.19 |
| 132 | [Uniform local developments and a collar of maximal graphs](../part19.tex#L7713) | [1752](../main.pdf#page=1752) | 19.19–19.23 |

## Part 20 · Continuation, proof of the main theorem and uniqueness

[part20.tex](../part20.tex) · [PDF pp. 1773–1860](../main.pdf#page=1773) · 123 arguments · 28 packets · 0 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 133 | [Coordinates on the initial end and at restart](../part20.tex#L6) | [1773](../main.pdf#page=1773) | 20.01–20.04 |
| 134 | [Classical continuation with finite higher-order data](../part20.tex#L1464) | [1786](../main.pdf#page=1786) | 20.04–20.06 |
| 135 | [Div–curl estimates on maximal slices](../part20.tex#L2344) | [1794](../main.pdf#page=1794) | 20.06–20.08 |
| 136 | [The normalized lapse and normal evolution](../part20.tex#L3388) | [1803](../main.pdf#page=1803) | 20.08–20.11 |
| 137 | [Proof of the main theorem](../part20.tex#L4420) | [1814](../main.pdf#page=1814) | 20.11–20.27 |
| 138 | [Uniqueness of normalized maximal foliations](../part20.tex#L8993) | [1854](../main.pdf#page=1854) | 20.27–20.28 |

[References](../main.pdf#page=1861) are in [main.tex](../main.tex).
