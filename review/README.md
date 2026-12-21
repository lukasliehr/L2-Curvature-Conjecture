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

[part01.tex](../part01.tex) · [PDF pp. 6–85](../main.pdf#page=6) · 91 arguments · 22 packets · 177 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 1 | [Introduction and main theorems](../part01.tex#L5) | [6](../main.pdf#page=6) | 01.01–01.11 |
| 2 | [Organization of the proof](../part01.tex#L3116) | [35](../main.pdf#page=35) | 01.11 |
| 3 | [Foundation, conventions and status](../part01.tex#L3258) | [36](../main.pdf#page=36) | 01.11 |
| 4 | [Fourier transform, Sobolev spaces and traces on Euclidean space](../part01.tex#L3448) | [38](../main.pdf#page=38) | 01.11–01.20 |
| 5 | [Weighted Sobolev spaces and asymptotically flat data](../part01.tex#L7377) | [77](../main.pdf#page=77) | 01.20–01.22 |

## Part 2 · Energy spaces, operators and geometric identities

[part02.tex](../part02.tex) · [PDF pp. 86–192](../main.pdf#page=86) · 164 arguments · 25 packets · 55 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 6 | [Coercive energy equations and their parameter derivatives](../part02.tex#L5) | [86](../main.pdf#page=86) | 02.01–02.06 |
| 7 | [Homogeneous estimates, rotations and scalar potentials](../part02.tex#L2301) | [108](../main.pdf#page=108) | 02.06–02.10 |
| 8 | [Interpolation, localization, and the closure of regional energies](../part02.tex#L4326) | [128](../main.pdf#page=128) | 02.10–02.13 |
| 9 | [Operator estimates and completion](../part02.tex#L5689) | [141](../main.pdf#page=141) | 02.13–02.15 |
| 10 | [Geometric identities and conventions](../part02.tex#L6362) | [148](../main.pdf#page=148) | 02.15–02.25 |

## Part 3 · Elliptic regularity and the harmonic radius

[part03.tex](../part03.tex) · [PDF pp. 193–296](../main.pdf#page=193) · 165 arguments · 25 packets · 38 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 11 | [Singular integrals, Lorentz spaces and local elliptic regularity](../part03.tex#L5) | [193](../main.pdf#page=193) | 03.01–03.05 |
| 12 | [Euclidean volume and the cube estimate](../part03.tex#L1939) | [212](../main.pdf#page=212) | 03.05–03.06 |
| 13 | [Global energy normalization and scalar potentials](../part03.tex#L2277) | [215](../main.pdf#page=215) | 03.06–03.08 |
| 14 | [Coordinate calculus and radial integration](../part03.tex#L3342) | [226](../main.pdf#page=226) | 03.08–03.09 |
| 15 | [A coordinate differentiability criterion](../part03.tex#L3488) | [228](../main.pdf#page=228) | 03.09 |
| 16 | [Weighted scalar inverses on Euclidean ends](../part03.tex#L3526) | [229](../main.pdf#page=229) | 03.09–03.15 |
| 17 | [The harmonic radius under $L^2$ curvature and volume bounds](../part03.tex#L6205) | [254](../main.pdf#page=254) | 03.15–03.25 |

## Part 4 · Wave energy and the parabolic graph equation

[part04.tex](../part04.tex) · [PDF pp. 297–374](../main.pdf#page=297) · 116 arguments · 17 packets · 10 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 18 | [Linear wave equations: energy, domain of dependence and existence](../part04.tex#L5) | [297](../main.pdf#page=297) | 04.01–04.05 |
| 19 | [The Bel–Robinson tensor and the curvature energy current](../part04.tex#L1848) | [315](../main.pdf#page=315) | 04.05–04.11 |
| 20 | [Heat equations and local construction of the initial phase](../part04.tex#L4867) | [344](../main.pdf#page=344) | 04.11–04.15 |
| 21 | [Continuation of the initial graph](../part04.tex#L6728) | [361](../main.pdf#page=361) | 04.15–04.17 |

## Part 5 · Heat flow, trace estimates and local existence

[part05.tex](../part05.tex) · [PDF pp. 375–485](../main.pdf#page=375) · 150 arguments · 26 packets · 30 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 22 | [Connection forms, heat profiles and spectral bands](../part05.tex#L5) | [375](../main.pdf#page=375) | 05.01–05.06 |
| 23 | [Product estimates on planes and the sharp trace theorem](../part05.tex#L2132) | [396](../main.pdf#page=396) | 05.06–05.13 |
| 24 | [A smooth extension operator from the ball](../part05.tex#L5505) | [429](../main.pdf#page=429) | 05.13–05.14 |
| 25 | [Exterior inverses by integration in cones](../part05.tex#L5854) | [433](../main.pdf#page=433) | 05.14–05.15 |
| 26 | [The initial Cauchy map by frequency cutoff](../part05.tex#L6392) | [438](../main.pdf#page=438) | 05.15–05.17 |
| 27 | [Local existence for the reduced Einstein equations](../part05.tex#L7389) | [447](../main.pdf#page=447) | 05.17–05.26 |

## Part 6 · Maximal graphs, null measures and registration

[part06.tex](../part06.tex) · [PDF pp. 486–589](../main.pdf#page=486) · 143 arguments · 25 packets · 48 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 28 | [Maximal graphs](../part06.tex#L5) | [486](../main.pdf#page=486) | 06.01–06.07 |
| 29 | [Characteristics of the eikonal equation and a global chart criterion](../part06.tex#L2789) | [512](../main.pdf#page=512) | 06.07–06.12 |
| 30 | [Volume densities, the coarea formula and measures on null hypersurfaces](../part06.tex#L4768) | [530](../main.pdf#page=530) | 06.12–06.17 |
| 31 | [Fractional integration, interpolation and an abstract Strichartz estimate](../part06.tex#L7027) | [553](../main.pdf#page=553) | 06.17–06.20 |
| 32 | [A registration map and compact comparison domains](../part06.tex#L8356) | [567](../main.pdf#page=567) | 06.20–06.25 |

## Part 7 · Small data and the Coulomb frame

[part07.tex](../part07.tex) · [PDF pp. 590–701](../main.pdf#page=590) · 169 arguments · 27 packets · 48 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 33 | [Geometric norms and small initial data](../part07.tex#L5) | [590](../main.pdf#page=590) | 07.01–07.02 |
| 34 | [Small data in rescaled harmonic coordinates](../part07.tex#L471) | [594](../main.pdf#page=594) | 07.02–07.03 |
| 35 | [Preliminaries for the small-data theorem](../part07.tex#L956) | [598](../main.pdf#page=598) | 07.03–07.05 |
| 36 | [Strategy of the proof](../part07.tex#L2249) | [610](../main.pdf#page=610) | 07.05–07.12 |
| 37 | [Connection conventions and the resulting equations](../part07.tex#L4999) | [636](../main.pdf#page=636) | 07.12–07.20 |
| 38 | [The sign of the curvature source in the wave equation](../part07.tex#L8611) | [669](../main.pdf#page=669) | 07.20 |
| 39 | [The initial Coulomb frame](../part07.tex#L8903) | [672](../main.pdf#page=672) | 07.20–07.23 |
| 40 | [The Coulomb frame on later slices](../part07.tex#L10342) | [685](../main.pdf#page=685) | 07.23–07.27 |

## Part 8 · Constraint extension and the initial optical function

[part08.tex](../part08.tex) · [PDF pp. 702–812](../main.pdf#page=702) · 134 arguments · 27 packets · 21 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 41 | [Preliminaries for the constraint extension](../part08.tex#L6) | [702](../main.pdf#page=702) | 08.01 |
| 42 | [A regularity-preserving choice of the extension](../part08.tex#L53) | [702](../main.pdf#page=702) | 08.01–08.04 |
| 43 | [Estimates for the extension on an annulus and an auxiliary cutoff](../part08.tex#L1411) | [715](../main.pdf#page=715) | 08.04 |
| 44 | [Local existence of the initial foliation](../part08.tex#L1784) | [718](../main.pdf#page=718) | 08.04–08.05 |
| 45 | [Continuation of the initial phase and the chart bootstrap](../part08.tex#L2182) | [722](../main.pdf#page=722) | 08.05–08.08 |
| 46 | [Constraint defects in the auxiliary initial-phase construction](../part08.tex#L3227) | [732](../main.pdf#page=732) | 08.08–08.09 |
| 47 | [Plane estimates for the initial strip](../part08.tex#L3848) | [737](../main.pdf#page=737) | 08.09 |
| 48 | [Graph estimates for the initial phase](../part08.tex#L3898) | [738](../main.pdf#page=738) | 08.09–08.10 |
| 49 | [Angular derivatives of the initial phase and their traces](../part08.tex#L4097) | [740](../main.pdf#page=740) | 08.10–08.19 |
| 50 | [Differentiation on a closed slab](../part08.tex#L8545) | [780](../main.pdf#page=780) | 08.19–08.20 |
| 51 | [A radial cutoff](../part08.tex#L8911) | [783](../main.pdf#page=783) | 08.20 |
| 52 | [Calculus inequalities on the initial slice](../part08.tex#L8963) | [784](../main.pdf#page=784) | 08.20 |
| 53 | [Construction of the foliation and regularity with respect to $x$](../part08.tex#L9006) | [784](../main.pdf#page=784) | 08.20–08.25 |
| 54 | [Littlewood-Paley theory on $P_u$ and consequences](../part08.tex#L11464) | [806](../main.pdf#page=806) | 08.25–08.26 |
| 55 | [Estimates for $\nabla _N a$ and $\nabla _N^2a$](../part08.tex#L11532) | [807](../main.pdf#page=807) | 08.26–08.27 |

## Part 9 · Fourier integral operators and the initial inverse

[part09.tex](../part09.tex) · [PDF pp. 813–875](../main.pdf#page=813) · 75 arguments · 19 packets · 7 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 56 | [Angular frequency and Lebesgue measure](../part09.tex#L5) | [813](../main.pdf#page=813) | 09.01 |
| 57 | [Segment estimates in Cartesian coordinates](../part09.tex#L138) | [814](../main.pdf#page=814) | 09.01 |
| 58 | [Area and distance on an angular cap](../part09.tex#L217) | [815](../main.pdf#page=815) | 09.01 |
| 59 | [The diagonal term of the lower bound in a common chart](../part09.tex#L262) | [815](../main.pdf#page=815) | 09.01–09.02 |
| 60 | [Almost orthogonality in the radial frequency](../part09.tex#L502) | [817](../main.pdf#page=817) | 09.02 |
| 61 | [Products and oscillatory factors](../part09.tex#L728) | [819](../main.pdf#page=819) | 09.02 |
| 62 | [Tangential adjoints and the double-divergence identities](../part09.tex#L832) | [821](../main.pdf#page=821) | 09.02–09.05 |
| 63 | [Global upper and lower bounds from the frequency-localized estimates](../part09.tex#L2342) | [835](../main.pdf#page=835) | 09.05–09.09 |
| 64 | [Products and interpolation in Lebesgue spaces](../part09.tex#L4209) | [852](../main.pdf#page=852) | 09.09–09.10 |
| 65 | [The initial inverse for an asymptotically flat metric](../part09.tex#L4258) | [852](../main.pdf#page=852) | 09.10 |
| 66 | [Upper and lower bounds for the initial operators](../part09.tex#L4488) | [854](../main.pdf#page=854) | 09.10–09.16 |
| 67 | [Inversion of the initial data map](../part09.tex#L5724) | [865](../main.pdf#page=865) | 09.16 |
| 68 | [The form of the initial inverse used in the sequel](../part09.tex#L5908) | [867](../main.pdf#page=867) | 09.16–09.19 |

## Part 10 · Exterior geometry, transported frames and cap traces

[part10.tex](../part10.tex) · [PDF pp. 876–962](../main.pdf#page=876) · 125 arguments · 21 packets · 36 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 69 | [Normalization and exterior estimates for the optical functions](../part10.tex#L5) | [876](../main.pdf#page=876) | 10.01–10.05 |
| 70 | [Exterior geometry of the optical functions](../part10.tex#L2209) | [896](../main.pdf#page=896) | 10.05–10.10 |
| 71 | [Component energies and products on planes](../part10.tex#L4551) | [917](../main.pdf#page=917) | 10.10–10.12 |
| 72 | [Parallel frames and physical cap traces](../part10.tex#L5517) | [926](../main.pdf#page=926) | 10.12–10.18 |
| 73 | [Main results on the space-time phase](../part10.tex#L7970) | [948](../main.pdf#page=948) | 10.18–10.21 |
| 74 | [Induced connections on optical sections](../part10.tex#L9418) | [961](../main.pdf#page=961) | 10.21 |

## Part 11 · Optical estimates and curvature potentials

[part11.tex](../part11.tex) · [PDF pp. 963–1059](../main.pdf#page=963) · 131 arguments · 23 packets · 17 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 75 | [First-order optical geometry under the bootstrap assumptions](../part11.tex#L5) | [963](../main.pdf#page=963) | 11.01–11.09 |
| 76 | [The Hodge decomposition on complete planes](../part11.tex#L3808) | [998](../main.pdf#page=998) | 11.09–11.14 |
| 77 | [The sharp bound for the expansion](../part11.tex#L6301) | [1022](../main.pdf#page=1022) | 11.14–11.19 |
| 78 | [Transported coordinates and curvature potentials](../part11.tex#L8441) | [1041](../main.pdf#page=1041) | 11.19–11.20 |
| 79 | [First angular derivatives: proofs](../part11.tex#L8914) | [1045](../main.pdf#page=1045) | 11.20–11.23 |

## Part 12 · Angular alignment and the optical bootstrap

[part12.tex](../part12.tex) · [PDF pp. 1060–1144](../main.pdf#page=1060) · 109 arguments · 23 packets · 33 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 80 | [Angular alignment and the cap estimates](../part12.tex#L5) | [1060](../main.pdf#page=1060) | 12.01–12.14 |
| 81 | [Splitting the shear and estimating its square](../part12.tex#L5455) | [1109](../main.pdf#page=1109) | 12.14–12.18 |
| 82 | [Angular comparison for cutoff torsion](../part12.tex#L7295) | [1126](../main.pdf#page=1126) | 12.18–12.20 |
| 83 | [Exterior geometry of the normal product](../part12.tex#L8075) | [1133](../main.pdf#page=1133) | 12.20 |
| 84 | [Order of the optical bootstrap and the first global chart](../part12.tex#L8117) | [1133](../main.pdf#page=1133) | 12.20–12.23 |

## Part 13 · Signed angular sums and shear

[part13.tex](../part13.tex) · [PDF pp. 1145–1214](../main.pdf#page=1145) · 93 arguments · 17 packets · 66 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 85 | [Phase and frame conventions for the error estimates](../part13.tex#L5) | [1145](../main.pdf#page=1145) | 13.01 |
| 86 | [Radial Plancherel on an angular cap](../part13.tex#L131) | [1146](../main.pdf#page=1146) | 13.01 |
| 87 | [Distance in a global Euclidean chart](../part13.tex#L252) | [1147](../main.pdf#page=1147) | 13.01 |
| 88 | [The exterior operator for the lapse powers](../part13.tex#L312) | [1148](../main.pdf#page=1148) | 13.01–13.02 |
| 89 | [The scalar length of a smooth section](../part13.tex#L931) | [1154](../main.pdf#page=1154) | 13.02–13.03 |
| 90 | [Summation over angles for the scalar lapse family](../part13.tex#L976) | [1154](../main.pdf#page=1154) | 13.03–13.11 |
| 91 | [Physical cap pairs and the second null adjoint](../part13.tex#L4697) | [1189](../main.pdf#page=1189) | 13.11–13.13 |
| 92 | [The shear cross term](../part13.tex#L5333) | [1194](../main.pdf#page=1194) | 13.13–13.16 |
| 93 | [The transport part of the Gram kernel](../part13.tex#L6840) | [1208](../main.pdf#page=1208) | 13.16–13.17 |

## Part 14 · Quadratic contractions and the scalar error

[part14.tex](../part14.tex) · [PDF pp. 1215–1299](../main.pdf#page=1215) · 105 arguments · 23 packets · 55 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 94 | [Contractions in the $A$ terms](../part14.tex#L5) | [1215](../main.pdf#page=1215) | 14.01–14.03 |
| 95 | [Contractions in the $B^2$ terms](../part14.tex#L1307) | [1227](../main.pdf#page=1227) | 14.03–14.09 |
| 96 | [Uniform Sobolev estimates on short null slabs](../part14.tex#L3772) | [1249](../main.pdf#page=1249) | 14.09–14.12 |
| 97 | [Volumes of Euclidean balls](../part14.tex#L5274) | [1263](../main.pdf#page=1263) | 14.12 |
| 98 | [The bound for the differentiated scalar error](../part14.tex#L5308) | [1263](../main.pdf#page=1263) | 14.12–14.23 |

## Part 15 · Strichartz estimates for the parametrix

[part15.tex](../part15.tex) · [PDF pp. 1300–1378](../main.pdf#page=1300) · 115 arguments · 21 packets · 74 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 99 | [The Strichartz estimates used in the proof](../part15.tex#L5) | [1300](../main.pdf#page=1300) | 15.01 |
| 100 | [Energy bounds for the amplitudes in the Strichartz estimate](../part15.tex#L417) | [1303](../main.pdf#page=1303) | 15.01–15.06 |
| 101 | [Geometry of rays and the dispersive kernel bound](../part15.tex#L2529) | [1324](../main.pdf#page=1324) | 15.06–15.08 |
| 102 | [Sublevel estimates for the phase](../part15.tex#L3287) | [1331](../main.pdf#page=1331) | 15.08 |
| 103 | [The sharp $L^4$ Strichartz estimate for the parametrix](../part15.tex#L3558) | [1333](../main.pdf#page=1333) | 15.08–15.21 |

## Part 16 · Wave representation and bilinear estimates

[part16.tex](../part16.tex) · [PDF pp. 1379–1480](../main.pdf#page=1379) · 137 arguments · 24 packets · 52 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 104 | [Leaf energy, the lapse and the connection potential](../part16.tex#L5) | [1379](../main.pdf#page=1379) | 16.01–16.06 |
| 105 | [Energy estimate for the wave equation on a curved background with bounded $L^2$ curvature](../part16.tex#L2421) | [1400](../main.pdf#page=1400) | 16.06–16.10 |
| 106 | [The temporal connection and curvature on the reference product](../part16.tex#L4274) | [1418](../main.pdf#page=1418) | 16.10–16.13 |
| 107 | [Parametrix for the wave equation](../part16.tex#L5420) | [1429](../main.pdf#page=1429) | 16.13 |
| 108 | [The parametrix representation at later times](../part16.tex#L5466) | [1429](../main.pdf#page=1429) | 16.13–16.17 |
| 109 | [Derivative forcing and the homogeneous inverse at later times](../part16.tex#L7357) | [1447](../main.pdf#page=1447) | 16.17–16.22 |
| 110 | [Fixed-phase bilinear and trilinear estimates (part 1)](../part16.tex#L9498) | [1467](../main.pdf#page=1467) | 16.22 |
| 111 | [Strichartz and bilinear estimates](../part16.tex#L9702) | [1469](../main.pdf#page=1469) | 16.22–16.24 |

## Part 17 · Elliptic recovery and higher derivatives

[part17.tex](../part17.tex) · [PDF pp. 1481–1569](../main.pdf#page=1481) · 138 arguments · 21 packets · 31 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 112 | [Derivative estimates for the connection potential](../part17.tex#L5) | [1481](../main.pdf#page=1481) | 17.01–17.04 |
| 113 | [Scalar inverses on the reference leaves](../part17.tex#L1763) | [1497](../main.pdf#page=1497) | 17.04–17.06 |
| 114 | [Spatial recovery and the temporal curl remainder](../part17.tex#L2579) | [1505](../main.pdf#page=1505) | 17.06–17.10 |
| 115 | [The temporal elliptic hierarchy at a fixed finite order](../part17.tex#L4605) | [1524](../main.pdf#page=1524) | 17.10–17.11 |
| 116 | [Finite-order elliptic recovery and the initial potential data](../part17.tex#L5239) | [1530](../main.pdf#page=1530) | 17.11–17.13 |
| 117 | [Induction on the order for the forcing of the potential](../part17.tex#L6193) | [1539](../main.pdf#page=1539) | 17.13–17.16 |
| 118 | [A common smallness threshold for all orders](../part17.tex#L7864) | [1555](../main.pdf#page=1555) | 17.16–17.21 |

## Part 18 · The bootstrap argument and transfer of the bounds

[part18.tex](../part18.tex) · [PDF pp. 1570–1680](../main.pdf#page=1570) · 138 arguments · 35 packets · 101 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 119 | [The bootstrap for the reference developments and its continuation](../part18.tex#L6) | [1570](../main.pdf#page=1570) | 18.01–18.21 |
| 120 | [Transfer of the estimates to the given maximal foliation](../part18.tex#L5992) | [1621](../main.pdf#page=1621) | 18.21–18.26 |
| 121 | [Initial curvature data and comparison of observers](../part18.tex#L8177) | [1642](../main.pdf#page=1642) | 18.26 |
| 122 | [The source of the curvature wave equation in Cartan form](../part18.tex#L8293) | [1643](../main.pdf#page=1643) | 18.26–18.29 |
| 123 | [A weak-$L^3$ bound for the temporal remainder](../part18.tex#L9432) | [1654](../main.pdf#page=1654) | 18.29 |
| 124 | [Regional scalar energy for curvature components](../part18.tex#L9810) | [1657](../main.pdf#page=1657) | 18.29–18.31 |
| 125 | [Registered windows and the curvature flux](../part18.tex#L10587) | [1664](../main.pdf#page=1664) | 18.31–18.35 |

## Part 19 · Higher-order energy and local continuation

[part19.tex](../part19.tex) · [PDF pp. 1681–1771](../main.pdf#page=1681) · 112 arguments · 23 packets · 86 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 126 | [Space-time jets on the initial slice in terms of intrinsic data](../part19.tex#L5) | [1681](../main.pdf#page=1681) | 19.01–19.02 |
| 127 | [Tame coordinate estimates at every order](../part19.tex#L862) | [1689](../main.pdf#page=1689) | 19.02–19.06 |
| 128 | [Data on past caps and traces on moving balls](../part19.tex#L2363) | [1702](../main.pdf#page=1702) | 19.06 |
| 129 | [Null divergence and the reference bounds](../part19.tex#L2579) | [1705](../main.pdf#page=1705) | 19.06 |
| 130 | [Regional energy estimates at all orders](../part19.tex#L2743) | [1706](../main.pdf#page=1706) | 19.06–19.11 |
| 131 | [Uniform local continuation for the reference developments](../part19.tex#L4897) | [1726](../main.pdf#page=1726) | 19.11–19.19 |
| 132 | [Uniform local developments and a collar of maximal graphs](../part19.tex#L7713) | [1751](../main.pdf#page=1751) | 19.19–19.23 |

## Part 20 · Continuation, proof of the main theorem and uniqueness

[part20.tex](../part20.tex) · [PDF pp. 1772–1859](../main.pdf#page=1772) · 123 arguments · 28 packets · 0 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 133 | [Coordinates on the initial end and at restart](../part20.tex#L6) | [1772](../main.pdf#page=1772) | 20.01–20.04 |
| 134 | [Classical continuation with finite higher-order data](../part20.tex#L1462) | [1785](../main.pdf#page=1785) | 20.04–20.06 |
| 135 | [Div–curl estimates on maximal slices](../part20.tex#L2342) | [1793](../main.pdf#page=1793) | 20.06–20.08 |
| 136 | [The normalized lapse and normal evolution](../part20.tex#L3386) | [1802](../main.pdf#page=1802) | 20.08–20.11 |
| 137 | [Proof of the main theorem](../part20.tex#L4418) | [1813](../main.pdf#page=1813) | 20.11–20.27 |
| 138 | [Uniqueness of normalized maximal foliations](../part20.tex#L8991) | [1853](../main.pdf#page=1853) | 20.27–20.28 |

[References](../main.pdf#page=1860) are in [main.tex](../main.tex).
