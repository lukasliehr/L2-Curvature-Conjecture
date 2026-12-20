# Section and review index

Read the [theorem scopes and instructions](../README.md) first. Each PDF link goes to the first page of a section. Each source link goes to its heading. The packet column lists consecutive excerpts of that part, including its introductory prose.

The 458 part packets follow the printed text. The 467 batches in [dependency order](order.tsv) put each recorded input before its users. The two systems cover the same labelled arguments. A single batch can draw from several parts.

Run these commands from the repository root. The first example lists the packets for Part 8. The last one prints a batch in dependency order.

~~~sh
python3 review/review.py part 8
python3 review/review.py packet 08.01
python3 review/review.py batch 1
~~~

Later citations count distinct pairs of labelled arguments. Prose outside those arguments and implicit mathematical assumptions require separate review.

## Part 1 · The main theorems and Fourier analysis

[part01.tex](../part01.tex) · [PDF pp. 6–83](../main.pdf#page=6) · 91 arguments · 20 packets · 173 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 1 | [Introduction and main theorems](../part01.tex#L5) | [6](../main.pdf#page=6) | 01.01–01.09 |
| 2 | [Organization of the proof](../part01.tex#L3003) | [34](../main.pdf#page=34) | 01.09 |
| 3 | [Foundation, conventions and status](../part01.tex#L3145) | [35](../main.pdf#page=35) | 01.09 |
| 4 | [Fourier transform, Sobolev spaces and traces on Euclidean space](../part01.tex#L3270) | [37](../main.pdf#page=37) | 01.09–01.18 |
| 5 | [Weighted Sobolev spaces and asymptotically flat data](../part01.tex#L7116) | [74](../main.pdf#page=74) | 01.18–01.20 |

## Part 2 · Energy spaces, operators and geometric identities

[part02.tex](../part02.tex) · [PDF pp. 84–190](../main.pdf#page=84) · 164 arguments · 24 packets · 56 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 6 | [Coercive energy equations and their parameter derivatives](../part02.tex#L5) | [84](../main.pdf#page=84) | 02.01–02.06 |
| 7 | [Homogeneous estimates, rotations and scalar potentials](../part02.tex#L2288) | [106](../main.pdf#page=106) | 02.06–02.10 |
| 8 | [Interpolation, localization, and the closure of regional energies](../part02.tex#L4299) | [126](../main.pdf#page=126) | 02.10–02.13 |
| 9 | [Operator estimates and completion](../part02.tex#L5649) | [139](../main.pdf#page=139) | 02.13–02.15 |
| 10 | [Geometric identities and conventions](../part02.tex#L6346) | [146](../main.pdf#page=146) | 02.15–02.24 |

## Part 3 · Elliptic regularity and the harmonic radius

[part03.tex](../part03.tex) · [PDF pp. 191–294](../main.pdf#page=191) · 165 arguments · 24 packets · 39 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 11 | [Singular integrals, Lorentz spaces and local elliptic regularity](../part03.tex#L5) | [191](../main.pdf#page=191) | 03.01–03.05 |
| 12 | [Euclidean volume and the cube estimate](../part03.tex#L1973) | [210](../main.pdf#page=210) | 03.05–03.06 |
| 13 | [Global energy normalization and scalar potentials](../part03.tex#L2311) | [214](../main.pdf#page=214) | 03.06–03.08 |
| 14 | [Coordinate calculus and radial integration](../part03.tex#L3372) | [224](../main.pdf#page=224) | 03.08 |
| 15 | [A coordinate differentiability criterion](../part03.tex#L3518) | [227](../main.pdf#page=227) | 03.08–03.09 |
| 16 | [Weighted scalar inverses on Euclidean ends](../part03.tex#L3556) | [227](../main.pdf#page=227) | 03.09–03.15 |
| 17 | [The harmonic radius under $L^2$ curvature and volume bounds](../part03.tex#L6220) | [252](../main.pdf#page=252) | 03.15–03.24 |

## Part 4 · Wave energy and the parabolic graph equation

[part04.tex](../part04.tex) · [PDF pp. 295–371](../main.pdf#page=295) · 116 arguments · 17 packets · 10 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 18 | [Linear wave equations: energy, domain of dependence and existence](../part04.tex#L5) | [295](../main.pdf#page=295) | 04.01–04.04 |
| 19 | [The Bel–Robinson tensor and the curvature energy current](../part04.tex#L1810) | [313](../main.pdf#page=313) | 04.04–04.11 |
| 20 | [Heat equations and local construction of the initial phase](../part04.tex#L4800) | [341](../main.pdf#page=341) | 04.11–04.15 |
| 21 | [Continuation of the initial graph](../part04.tex#L6656) | [359](../main.pdf#page=359) | 04.15–04.17 |

## Part 5 · Heat flow, trace estimates and local existence

[part05.tex](../part05.tex) · [PDF pp. 372–479](../main.pdf#page=372) · 150 arguments · 25 packets · 31 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 22 | [Connection forms, heat profiles and spectral bands](../part05.tex#L5) | [372](../main.pdf#page=372) | 05.01–05.06 |
| 23 | [Product estimates on planes and the sharp trace theorem](../part05.tex#L2126) | [393](../main.pdf#page=393) | 05.06–05.13 |
| 24 | [A smooth extension operator from the ball](../part05.tex#L5479) | [426](../main.pdf#page=426) | 05.13–05.14 |
| 25 | [Exterior inverses by integration in cones](../part05.tex#L5833) | [429](../main.pdf#page=429) | 05.14–05.15 |
| 26 | [The initial Cauchy map by frequency cutoff](../part05.tex#L6215) | [433](../main.pdf#page=433) | 05.15–05.16 |
| 27 | [Local existence for the reduced Einstein equations](../part05.tex#L7101) | [441](../main.pdf#page=441) | 05.16–05.25 |

## Part 6 · Maximal graphs, null measures and registration

[part06.tex](../part06.tex) · [PDF pp. 480–581](../main.pdf#page=480) · 143 arguments · 24 packets · 47 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 28 | [Maximal graphs](../part06.tex#L5) | [480](../main.pdf#page=480) | 06.01–06.07 |
| 29 | [Characteristics of the eikonal equation and a global chart criterion](../part06.tex#L2745) | [505](../main.pdf#page=505) | 06.07–06.11 |
| 30 | [Volume densities, the coarea formula and measures on null hypersurfaces](../part06.tex#L4711) | [524](../main.pdf#page=524) | 06.11–06.16 |
| 31 | [Fractional integration, interpolation and an abstract Strichartz estimate](../part06.tex#L6868) | [546](../main.pdf#page=546) | 06.16–06.19 |
| 32 | [A registration map and compact comparison domains](../part06.tex#L8181) | [560](../main.pdf#page=560) | 06.19–06.24 |

## Part 7 · Small data and the Coulomb frame

[part07.tex](../part07.tex) · [PDF pp. 582–692](../main.pdf#page=582) · 169 arguments · 27 packets · 48 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 33 | [Geometric norms and small initial data](../part07.tex#L5) | [582](../main.pdf#page=582) | 07.01–07.02 |
| 34 | [Small data in rescaled harmonic coordinates](../part07.tex#L466) | [586](../main.pdf#page=586) | 07.02–07.03 |
| 35 | [Preliminaries for the small-data theorem](../part07.tex#L951) | [590](../main.pdf#page=590) | 07.03–07.05 |
| 36 | [Strategy of the proof](../part07.tex#L2230) | [602](../main.pdf#page=602) | 07.05–07.12 |
| 37 | [Connection conventions and the resulting equations](../part07.tex#L4948) | [628](../main.pdf#page=628) | 07.12–07.20 |
| 38 | [The sign of the curvature source in the wave equation](../part07.tex#L8535) | [661](../main.pdf#page=661) | 07.20 |
| 39 | [The initial Coulomb frame](../part07.tex#L8827) | [664](../main.pdf#page=664) | 07.20–07.23 |
| 40 | [The Coulomb frame on later slices](../part07.tex#L10260) | [677](../main.pdf#page=677) | 07.23–07.27 |

## Part 8 · Constraint extension and the initial optical function

[part08.tex](../part08.tex) · [PDF pp. 693–801](../main.pdf#page=693) · 134 arguments · 27 packets · 21 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 41 | [Preliminaries for the constraint extension](../part08.tex#L6) | [693](../main.pdf#page=693) | 08.01 |
| 42 | [A regularity-preserving choice of the extension](../part08.tex#L49) | [693](../main.pdf#page=693) | 08.01–08.04 |
| 43 | [Estimates for the extension on an annulus and an auxiliary cutoff](../part08.tex#L1265) | [704](../main.pdf#page=704) | 08.04 |
| 44 | [Local existence of the initial foliation](../part08.tex#L1632) | [708](../main.pdf#page=708) | 08.04–08.05 |
| 45 | [Continuation of the initial phase and the chart bootstrap](../part08.tex#L2030) | [711](../main.pdf#page=711) | 08.05–08.08 |
| 46 | [Constraint defects in the auxiliary initial-phase construction](../part08.tex#L3067) | [721](../main.pdf#page=721) | 08.08–08.09 |
| 47 | [Plane estimates for the initial strip](../part08.tex#L3688) | [727](../main.pdf#page=727) | 08.09 |
| 48 | [Graph estimates for the initial phase](../part08.tex#L3738) | [727](../main.pdf#page=727) | 08.09–08.10 |
| 49 | [Angular derivatives of the initial phase and their traces](../part08.tex#L3937) | [729](../main.pdf#page=729) | 08.10–08.19 |
| 50 | [Differentiation on a closed slab](../part08.tex#L8347) | [769](../main.pdf#page=769) | 08.19–08.20 |
| 51 | [A radial cutoff](../part08.tex#L8713) | [772](../main.pdf#page=772) | 08.20 |
| 52 | [Calculus inequalities on the initial slice](../part08.tex#L8765) | [773](../main.pdf#page=773) | 08.20 |
| 53 | [Construction of the foliation and regularity with respect to $x$](../part08.tex#L8808) | [773](../main.pdf#page=773) | 08.20–08.25 |
| 54 | [Littlewood-Paley theory on $P_u$ and consequences](../part08.tex#L11244) | [795](../main.pdf#page=795) | 08.25–08.26 |
| 55 | [Estimates for $\nabla _N a$ and $\nabla _N^2a$](../part08.tex#L11312) | [796](../main.pdf#page=796) | 08.26–08.27 |

## Part 9 · Fourier integral operators and the initial inverse

[part09.tex](../part09.tex) · [PDF pp. 802–863](../main.pdf#page=802) · 75 arguments · 17 packets · 6 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 56 | [Angular frequency and Lebesgue measure](../part09.tex#L5) | [802](../main.pdf#page=802) | 09.01 |
| 57 | [Segment estimates in Cartesian coordinates](../part09.tex#L136) | [803](../main.pdf#page=803) | 09.01 |
| 58 | [Area and distance on an angular cap](../part09.tex#L215) | [804](../main.pdf#page=804) | 09.01 |
| 59 | [The diagonal term of the lower bound in a common chart](../part09.tex#L261) | [804](../main.pdf#page=804) | 09.01–09.02 |
| 60 | [Almost orthogonality in the radial frequency](../part09.tex#L501) | [806](../main.pdf#page=806) | 09.02 |
| 61 | [Products and oscillatory factors](../part09.tex#L727) | [808](../main.pdf#page=808) | 09.02 |
| 62 | [Tangential adjoints and the double-divergence identities](../part09.tex#L849) | [810](../main.pdf#page=810) | 09.02–09.05 |
| 63 | [Global upper and lower bounds from the frequency-localized estimates](../part09.tex#L2326) | [824](../main.pdf#page=824) | 09.05–09.09 |
| 64 | [Products and interpolation in Lebesgue spaces](../part09.tex#L4107) | [840](../main.pdf#page=840) | 09.09 |
| 65 | [The initial inverse for an asymptotically flat metric](../part09.tex#L4177) | [841](../main.pdf#page=841) | 09.09–09.10 |
| 66 | [Upper and lower bounds for the initial operators](../part09.tex#L4407) | [843](../main.pdf#page=843) | 09.10–09.15 |
| 67 | [Inversion of the initial data map](../part09.tex#L5643) | [854](../main.pdf#page=854) | 09.15 |
| 68 | [The form of the initial inverse used in the sequel](../part09.tex#L5827) | [855](../main.pdf#page=855) | 09.15–09.17 |

## Part 10 · Exterior geometry, transported frames and cap traces

[part10.tex](../part10.tex) · [PDF pp. 864–948](../main.pdf#page=864) · 125 arguments · 21 packets · 36 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 69 | [Normalization and exterior estimates for the optical functions](../part10.tex#L5) | [864](../main.pdf#page=864) | 10.01–10.05 |
| 70 | [Exterior geometry of the optical functions](../part10.tex#L2097) | [883](../main.pdf#page=883) | 10.05–10.10 |
| 71 | [Component energies and products on planes](../part10.tex#L4430) | [904](../main.pdf#page=904) | 10.10–10.12 |
| 72 | [Parallel frames and physical cap traces](../part10.tex#L5396) | [913](../main.pdf#page=913) | 10.12–10.18 |
| 73 | [Main results on the space-time phase](../part10.tex#L7814) | [935](../main.pdf#page=935) | 10.18–10.21 |
| 74 | [Induced connections on optical sections](../part10.tex#L9262) | [948](../main.pdf#page=948) | 10.21 |

## Part 11 · Optical estimates and curvature potentials

[part11.tex](../part11.tex) · [PDF pp. 949–1043](../main.pdf#page=949) · 131 arguments · 22 packets · 17 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 75 | [First-order optical geometry under the bootstrap assumptions](../part11.tex#L5) | [949](../main.pdf#page=949) | 11.01–11.09 |
| 76 | [The Hodge decomposition on complete planes](../part11.tex#L3804) | [984](../main.pdf#page=984) | 11.09–11.14 |
| 77 | [The sharp bound for the expansion](../part11.tex#L6246) | [1007](../main.pdf#page=1007) | 11.14–11.19 |
| 78 | [Transported coordinates and curvature potentials](../part11.tex#L8210) | [1025](../main.pdf#page=1025) | 11.19–11.20 |
| 79 | [First angular derivatives: proofs](../part11.tex#L8678) | [1029](../main.pdf#page=1029) | 11.20–11.22 |

## Part 12 · Angular alignment and the optical bootstrap

[part12.tex](../part12.tex) · [PDF pp. 1044–1126](../main.pdf#page=1044) · 109 arguments · 21 packets · 32 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 80 | [Angular alignment and the cap estimates](../part12.tex#L5) | [1044](../main.pdf#page=1044) | 12.01–12.13 |
| 81 | [Splitting the shear and estimating its square](../part12.tex#L5449) | [1093](../main.pdf#page=1093) | 12.13–12.17 |
| 82 | [Angular comparison for cutoff torsion](../part12.tex#L7182) | [1108](../main.pdf#page=1108) | 12.17–12.19 |
| 83 | [Exterior geometry of the normal product](../part12.tex#L7958) | [1116](../main.pdf#page=1116) | 12.19 |
| 84 | [Order of the optical bootstrap and the first global chart](../part12.tex#L7994) | [1116](../main.pdf#page=1116) | 12.19–12.21 |

## Part 13 · Signed angular sums and shear

[part13.tex](../part13.tex) · [PDF pp. 1127–1195](../main.pdf#page=1127) · 93 arguments · 16 packets · 63 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 85 | [Phase and frame conventions for the error estimates](../part13.tex#L5) | [1127](../main.pdf#page=1127) | 13.01 |
| 86 | [Radial Plancherel on an angular cap](../part13.tex#L131) | [1128](../main.pdf#page=1128) | 13.01 |
| 87 | [Distance in a global Euclidean chart](../part13.tex#L223) | [1129](../main.pdf#page=1129) | 13.01 |
| 88 | [The exterior operator for the lapse powers](../part13.tex#L283) | [1129](../main.pdf#page=1129) | 13.01–13.02 |
| 89 | [The scalar length of a smooth section](../part13.tex#L900) | [1135](../main.pdf#page=1135) | 13.02 |
| 90 | [Summation over angles for the scalar lapse family](../part13.tex#L945) | [1136](../main.pdf#page=1136) | 13.02–13.11 |
| 91 | [Physical cap pairs and the second null adjoint](../part13.tex#L4569) | [1169](../main.pdf#page=1169) | 13.11–13.12 |
| 92 | [The shear cross term](../part13.tex#L5183) | [1175](../main.pdf#page=1175) | 13.12–13.15 |
| 93 | [The transport part of the Gram kernel](../part13.tex#L6710) | [1189](../main.pdf#page=1189) | 13.15–13.16 |

## Part 14 · Quadratic contractions and the scalar error

[part14.tex](../part14.tex) · [PDF pp. 1196–1278](../main.pdf#page=1196) · 105 arguments · 23 packets · 55 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 94 | [Contractions in the $A$ terms](../part14.tex#L5) | [1196](../main.pdf#page=1196) | 14.01–14.03 |
| 95 | [Contractions in the $B^2$ terms](../part14.tex#L1288) | [1208](../main.pdf#page=1208) | 14.03–14.09 |
| 96 | [Uniform Sobolev estimates on short null slabs](../part14.tex#L3703) | [1230](../main.pdf#page=1230) | 14.09–14.12 |
| 97 | [Volumes of Euclidean balls](../part14.tex#L5237) | [1244](../main.pdf#page=1244) | 14.12 |
| 98 | [The bound for the differentiated scalar error](../part14.tex#L5271) | [1244](../main.pdf#page=1244) | 14.12–14.23 |

## Part 15 · Strichartz estimates for the parametrix

[part15.tex](../part15.tex) · [PDF pp. 1279–1355](../main.pdf#page=1279) · 115 arguments · 20 packets · 74 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 99 | [The Strichartz estimates used in the proof](../part15.tex#L5) | [1279](../main.pdf#page=1279) | 15.01 |
| 100 | [Energy bounds for the amplitudes in the Strichartz estimate](../part15.tex#L417) | [1282](../main.pdf#page=1282) | 15.01–15.06 |
| 101 | [Geometry of rays and the dispersive kernel bound](../part15.tex#L2505) | [1302](../main.pdf#page=1302) | 15.06–15.07 |
| 102 | [Sublevel estimates for the phase](../part15.tex#L3254) | [1309](../main.pdf#page=1309) | 15.07–15.08 |
| 103 | [The sharp $L^4$ Strichartz estimate for the parametrix](../part15.tex#L3533) | [1312](../main.pdf#page=1312) | 15.08–15.20 |

## Part 16 · Wave representation and bilinear estimates

[part16.tex](../part16.tex) · [PDF pp. 1356–1453](../main.pdf#page=1356) · 137 arguments · 23 packets · 52 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 104 | [Leaf energy, the lapse and the connection potential](../part16.tex#L5) | [1356](../main.pdf#page=1356) | 16.01–16.06 |
| 105 | [Energy estimate for the wave equation on a curved background with bounded $L^2$ curvature](../part16.tex#L2421) | [1377](../main.pdf#page=1377) | 16.06–16.10 |
| 106 | [The temporal connection and curvature on the reference product](../part16.tex#L4252) | [1394](../main.pdf#page=1394) | 16.10–16.13 |
| 107 | [Parametrix for the wave equation](../part16.tex#L5398) | [1405](../main.pdf#page=1405) | 16.13 |
| 108 | [The parametrix representation at later times](../part16.tex#L5442) | [1406](../main.pdf#page=1406) | 16.13–16.17 |
| 109 | [Derivative forcing and the homogeneous inverse at later times](../part16.tex#L7209) | [1422](../main.pdf#page=1422) | 16.17–16.21 |
| 110 | [Fixed-phase bilinear and trilinear estimates (part 1)](../part16.tex#L9193) | [1441](../main.pdf#page=1441) | 16.21–16.22 |
| 111 | [Strichartz and bilinear estimates](../part16.tex#L9397) | [1443](../main.pdf#page=1443) | 16.22–16.23 |

## Part 17 · Elliptic recovery and higher derivatives

[part17.tex](../part17.tex) · [PDF pp. 1454–1540](../main.pdf#page=1454) · 138 arguments · 20 packets · 31 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 112 | [Derivative estimates for the connection potential](../part17.tex#L5) | [1454](../main.pdf#page=1454) | 17.01–17.04 |
| 113 | [Scalar inverses on the reference leaves](../part17.tex#L1760) | [1470](../main.pdf#page=1470) | 17.04–17.06 |
| 114 | [Spatial recovery and the temporal curl remainder](../part17.tex#L2576) | [1478](../main.pdf#page=1478) | 17.06–17.10 |
| 115 | [The temporal elliptic hierarchy at a fixed finite order](../part17.tex#L4600) | [1497](../main.pdf#page=1497) | 17.10–17.11 |
| 116 | [Finite-order elliptic recovery and the initial potential data](../part17.tex#L5201) | [1503](../main.pdf#page=1503) | 17.11–17.13 |
| 117 | [Induction on the order for the forcing of the potential](../part17.tex#L6155) | [1512](../main.pdf#page=1512) | 17.13–17.16 |
| 118 | [A common smallness threshold for all orders](../part17.tex#L7778) | [1528](../main.pdf#page=1528) | 17.16–17.20 |

## Part 18 · The bootstrap argument and transfer of the bounds

[part18.tex](../part18.tex) · [PDF pp. 1541–1648](../main.pdf#page=1541) · 138 arguments · 36 packets · 101 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 119 | [The bootstrap for the reference developments and its continuation](../part18.tex#L6) | [1541](../main.pdf#page=1541) | 18.01–18.21 |
| 120 | [Transfer of the estimates to the given maximal foliation](../part18.tex#L5942) | [1592](../main.pdf#page=1592) | 18.21–18.26 |
| 121 | [Initial curvature data and comparison of observers](../part18.tex#L8117) | [1612](../main.pdf#page=1612) | 18.26 |
| 122 | [The source of the curvature wave equation in Cartan form](../part18.tex#L8233) | [1613](../main.pdf#page=1613) | 18.26–18.29 |
| 123 | [A weak-$L^3$ bound for the temporal remainder](../part18.tex#L9219) | [1622](../main.pdf#page=1622) | 18.29 |
| 124 | [Regional scalar energy for curvature components](../part18.tex#L9587) | [1625](../main.pdf#page=1625) | 18.29–18.31 |
| 125 | [Registered windows and the curvature flux](../part18.tex#L10331) | [1632](../main.pdf#page=1632) | 18.31–18.36 |

## Part 19 · Higher-order energy and local continuation

[part19.tex](../part19.tex) · [PDF pp. 1649–1736](../main.pdf#page=1649) · 112 arguments · 23 packets · 80 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 126 | [Space-time jets on the initial slice in terms of intrinsic data](../part19.tex#L5) | [1649](../main.pdf#page=1649) | 19.01–19.02 |
| 127 | [Tame coordinate estimates at every order](../part19.tex#L863) | [1657](../main.pdf#page=1657) | 19.02–19.06 |
| 128 | [Data on past caps and traces on moving balls](../part19.tex#L2308) | [1670](../main.pdf#page=1670) | 19.06 |
| 129 | [Null divergence and the reference bounds](../part19.tex#L2524) | [1672](../main.pdf#page=1672) | 19.06 |
| 130 | [Regional energy estimates at all orders](../part19.tex#L2688) | [1674](../main.pdf#page=1674) | 19.06–19.11 |
| 131 | [Uniform local continuation for the reference developments](../part19.tex#L4780) | [1693](../main.pdf#page=1693) | 19.11–19.19 |
| 132 | [Uniform local developments and a collar of maximal graphs](../part19.tex#L7547) | [1717](../main.pdf#page=1717) | 19.19–19.23 |

## Part 20 · Continuation, proof of the main theorem and uniqueness

[part20.tex](../part20.tex) · [PDF pp. 1737–1823](../main.pdf#page=1737) · 123 arguments · 28 packets · 0 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 133 | [Coordinates on the initial end and at restart](../part20.tex#L6) | [1737](../main.pdf#page=1737) | 20.01–20.04 |
| 134 | [Classical continuation with finite higher-order data](../part20.tex#L1403) | [1749](../main.pdf#page=1749) | 20.04–20.06 |
| 135 | [Div–curl estimates on maximal slices](../part20.tex#L2282) | [1757](../main.pdf#page=1757) | 20.06–20.08 |
| 136 | [The normalized lapse and normal evolution](../part20.tex#L3332) | [1767](../main.pdf#page=1767) | 20.08–20.11 |
| 137 | [Proof of the main theorem](../part20.tex#L4347) | [1777](../main.pdf#page=1777) | 20.11–20.26 |
| 138 | [Uniqueness of normalized maximal foliations](../part20.tex#L8926) | [1817](../main.pdf#page=1817) | 20.26–20.28 |

[References](../main.pdf#page=1824) are in [main.tex](../main.tex).
