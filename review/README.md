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

[part01.tex](../part01.tex) · [PDF pp. 6–92](../main.pdf#page=6) · 91 arguments · 22 packets · 177 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 1 | [Introduction and main theorems](../part01.tex#L5) | [6](../main.pdf#page=6) | 01.01–01.11 |
| 2 | [Organization of the proof](../part01.tex#L3116) | [37](../main.pdf#page=37) | 01.11 |
| 3 | [Foundation, conventions and status](../part01.tex#L3258) | [38](../main.pdf#page=38) | 01.11 |
| 4 | [Fourier transform, Sobolev spaces and traces on Euclidean space](../part01.tex#L3448) | [40](../main.pdf#page=40) | 01.11–01.20 |
| 5 | [Weighted Sobolev spaces and asymptotically flat data](../part01.tex#L7390) | [82](../main.pdf#page=82) | 01.20–01.22 |

## Part 2 · Energy spaces, operators and geometric identities

[part02.tex](../part02.tex) · [PDF pp. 93–207](../main.pdf#page=93) · 164 arguments · 25 packets · 55 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 6 | [Coercive energy equations and their parameter derivatives](../part02.tex#L5) | [93](../main.pdf#page=93) | 02.01–02.06 |
| 7 | [Homogeneous estimates, rotations and scalar potentials](../part02.tex#L2302) | [117](../main.pdf#page=117) | 02.06–02.10 |
| 8 | [Interpolation, localization, and the closure of regional energies](../part02.tex#L4327) | [138](../main.pdf#page=138) | 02.10–02.13 |
| 9 | [Operator estimates and completion](../part02.tex#L5690) | [152](../main.pdf#page=152) | 02.13–02.15 |
| 10 | [Geometric identities and conventions](../part02.tex#L6363) | [160](../main.pdf#page=160) | 02.15–02.25 |

## Part 3 · Elliptic regularity and the harmonic radius

[part03.tex](../part03.tex) · [PDF pp. 208–319](../main.pdf#page=208) · 165 arguments · 25 packets · 38 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 11 | [Singular integrals, Lorentz spaces and local elliptic regularity](../part03.tex#L5) | [208](../main.pdf#page=208) | 03.01–03.05 |
| 12 | [Euclidean volume and the cube estimate](../part03.tex#L1942) | [228](../main.pdf#page=228) | 03.05–03.06 |
| 13 | [Global energy normalization and scalar potentials](../part03.tex#L2280) | [232](../main.pdf#page=232) | 03.06–03.08 |
| 14 | [Coordinate calculus and radial integration](../part03.tex#L3345) | [243](../main.pdf#page=243) | 03.08–03.09 |
| 15 | [A coordinate differentiability criterion](../part03.tex#L3491) | [246](../main.pdf#page=246) | 03.09 |
| 16 | [Weighted scalar inverses on Euclidean ends](../part03.tex#L3529) | [246](../main.pdf#page=246) | 03.09–03.15 |
| 17 | [The harmonic radius under $L^2$ curvature and volume bounds](../part03.tex#L6193) | [273](../main.pdf#page=273) | 03.15–03.25 |

## Part 4 · Wave energy and the parabolic graph equation

[part04.tex](../part04.tex) · [PDF pp. 320–403](../main.pdf#page=320) · 116 arguments · 17 packets · 10 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 18 | [Linear wave equations: energy, domain of dependence and existence](../part04.tex#L5) | [320](../main.pdf#page=320) | 04.01–04.05 |
| 19 | [The Bel–Robinson tensor and the curvature energy current](../part04.tex#L1848) | [339](../main.pdf#page=339) | 04.05–04.11 |
| 20 | [Heat equations and local construction of the initial phase](../part04.tex#L4867) | [370](../main.pdf#page=370) | 04.11–04.15 |
| 21 | [Continuation of the initial graph](../part04.tex#L6729) | [389](../main.pdf#page=389) | 04.15–04.17 |

## Part 5 · Heat flow, trace estimates and local existence

[part05.tex](../part05.tex) · [PDF pp. 404–523](../main.pdf#page=404) · 150 arguments · 26 packets · 30 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 22 | [Connection forms, heat profiles and spectral bands](../part05.tex#L5) | [404](../main.pdf#page=404) | 05.01–05.06 |
| 23 | [Product estimates on planes and the sharp trace theorem](../part05.tex#L2132) | [427](../main.pdf#page=427) | 05.06–05.13 |
| 24 | [A smooth extension operator from the ball](../part05.tex#L5503) | [462](../main.pdf#page=462) | 05.13–05.14 |
| 25 | [Exterior inverses by integration in cones](../part05.tex#L5852) | [466](../main.pdf#page=466) | 05.14–05.15 |
| 26 | [The initial Cauchy map by frequency cutoff](../part05.tex#L6390) | [472](../main.pdf#page=472) | 05.15–05.17 |
| 27 | [Local existence for the reduced Einstein equations](../part05.tex#L7387) | [482](../main.pdf#page=482) | 05.17–05.26 |

## Part 6 · Maximal graphs, null measures and registration

[part06.tex](../part06.tex) · [PDF pp. 524–635](../main.pdf#page=524) · 143 arguments · 25 packets · 48 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 28 | [Maximal graphs](../part06.tex#L5) | [524](../main.pdf#page=524) | 06.01–06.07 |
| 29 | [Characteristics of the eikonal equation and a global chart criterion](../part06.tex#L2795) | [552](../main.pdf#page=552) | 06.07–06.11 |
| 30 | [Volume densities, the coarea formula and measures on null hypersurfaces](../part06.tex#L4766) | [572](../main.pdf#page=572) | 06.11–06.17 |
| 31 | [Fractional integration, interpolation and an abstract Strichartz estimate](../part06.tex#L7025) | [597](../main.pdf#page=597) | 06.17–06.19 |
| 32 | [A registration map and compact comparison domains](../part06.tex#L8354) | [612](../main.pdf#page=612) | 06.19–06.25 |

## Part 7 · Small data and the Coulomb frame

[part07.tex](../part07.tex) · [PDF pp. 636–755](../main.pdf#page=636) · 169 arguments · 27 packets · 48 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 33 | [Geometric norms and small initial data](../part07.tex#L5) | [636](../main.pdf#page=636) | 07.01–07.02 |
| 34 | [Small data in rescaled harmonic coordinates](../part07.tex#L471) | [641](../main.pdf#page=641) | 07.02–07.03 |
| 35 | [Preliminaries for the small-data theorem](../part07.tex#L956) | [645](../main.pdf#page=645) | 07.03–07.05 |
| 36 | [Strategy of the proof](../part07.tex#L2249) | [658](../main.pdf#page=658) | 07.05–07.12 |
| 37 | [Connection conventions and the resulting equations](../part07.tex#L5001) | [686](../main.pdf#page=686) | 07.12–07.20 |
| 38 | [The sign of the curvature source in the wave equation](../part07.tex#L8613) | [721](../main.pdf#page=721) | 07.20 |
| 39 | [The initial Coulomb frame](../part07.tex#L8905) | [724](../main.pdf#page=724) | 07.20–07.23 |
| 40 | [The Coulomb frame on later slices](../part07.tex#L10344) | [738](../main.pdf#page=738) | 07.23–07.27 |

## Part 8 · Constraint extension and the initial optical function

[part08.tex](../part08.tex) · [PDF pp. 756–875](../main.pdf#page=756) · 134 arguments · 27 packets · 21 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 41 | [Preliminaries for the constraint extension](../part08.tex#L6) | [756](../main.pdf#page=756) | 08.01 |
| 42 | [A regularity-preserving choice of the extension](../part08.tex#L53) | [756](../main.pdf#page=756) | 08.01–08.04 |
| 43 | [Estimates for the extension on an annulus and an auxiliary cutoff](../part08.tex#L1411) | [770](../main.pdf#page=770) | 08.04 |
| 44 | [Local existence of the initial foliation](../part08.tex#L1784) | [774](../main.pdf#page=774) | 08.04–08.05 |
| 45 | [Continuation of the initial phase and the chart bootstrap](../part08.tex#L2182) | [777](../main.pdf#page=777) | 08.05–08.08 |
| 46 | [Constraint defects in the auxiliary initial-phase construction](../part08.tex#L3227) | [789](../main.pdf#page=789) | 08.08–08.09 |
| 47 | [Plane estimates for the initial strip](../part08.tex#L3848) | [795](../main.pdf#page=795) | 08.09 |
| 48 | [Graph estimates for the initial phase](../part08.tex#L3898) | [795](../main.pdf#page=795) | 08.09–08.10 |
| 49 | [Angular derivatives of the initial phase and their traces](../part08.tex#L4113) | [798](../main.pdf#page=798) | 08.10–08.20 |
| 50 | [Differentiation on a closed slab](../part08.tex#L8561) | [840](../main.pdf#page=840) | 08.20 |
| 51 | [A radial cutoff](../part08.tex#L8927) | [844](../main.pdf#page=844) | 08.20 |
| 52 | [Calculus inequalities on the initial slice](../part08.tex#L8979) | [845](../main.pdf#page=845) | 08.20 |
| 53 | [Construction of the foliation and regularity with respect to $x$](../part08.tex#L9022) | [845](../main.pdf#page=845) | 08.20–08.26 |
| 54 | [Littlewood-Paley theory on $P_u$ and consequences](../part08.tex#L11480) | [868](../main.pdf#page=868) | 08.26 |
| 55 | [Estimates for $\nabla _N a$ and $\nabla _N^2a$](../part08.tex#L11548) | [869](../main.pdf#page=869) | 08.26–08.27 |

## Part 9 · Fourier integral operators and the initial inverse

[part09.tex](../part09.tex) · [PDF pp. 876–944](../main.pdf#page=876) · 75 arguments · 19 packets · 7 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 56 | [Angular frequency and Lebesgue measure](../part09.tex#L5) | [876](../main.pdf#page=876) | 09.01 |
| 57 | [Segment estimates in Cartesian coordinates](../part09.tex#L138) | [877](../main.pdf#page=877) | 09.01 |
| 58 | [Area and distance on an angular cap](../part09.tex#L217) | [878](../main.pdf#page=878) | 09.01 |
| 59 | [The diagonal term of the lower bound in a common chart](../part09.tex#L262) | [878](../main.pdf#page=878) | 09.01–09.02 |
| 60 | [Almost orthogonality in the radial frequency](../part09.tex#L502) | [881](../main.pdf#page=881) | 09.02 |
| 61 | [Products and oscillatory factors](../part09.tex#L728) | [883](../main.pdf#page=883) | 09.02 |
| 62 | [Tangential adjoints and the double-divergence identities](../part09.tex#L832) | [884](../main.pdf#page=884) | 09.02–09.05 |
| 63 | [Global upper and lower bounds from the frequency-localized estimates](../part09.tex#L2342) | [900](../main.pdf#page=900) | 09.05–09.09 |
| 64 | [Products and interpolation in Lebesgue spaces](../part09.tex#L4209) | [918](../main.pdf#page=918) | 09.09–09.10 |
| 65 | [The initial inverse for an asymptotically flat metric](../part09.tex#L4258) | [918](../main.pdf#page=918) | 09.10 |
| 66 | [Upper and lower bounds for the initial operators](../part09.tex#L4488) | [921](../main.pdf#page=921) | 09.10–09.16 |
| 67 | [Inversion of the initial data map](../part09.tex#L5740) | [933](../main.pdf#page=933) | 09.16 |
| 68 | [The form of the initial inverse used in the sequel](../part09.tex#L5924) | [934](../main.pdf#page=934) | 09.16–09.19 |

## Part 10 · Exterior geometry, transported frames and cap traces

[part10.tex](../part10.tex) · [PDF pp. 945–1037](../main.pdf#page=945) · 125 arguments · 21 packets · 36 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 69 | [Normalization and exterior estimates for the optical functions](../part10.tex#L5) | [945](../main.pdf#page=945) | 10.01–10.05 |
| 70 | [Exterior geometry of the optical functions](../part10.tex#L2209) | [967](../main.pdf#page=967) | 10.05–10.10 |
| 71 | [Component energies and products on planes](../part10.tex#L4551) | [989](../main.pdf#page=989) | 10.10–10.12 |
| 72 | [Parallel frames and physical cap traces](../part10.tex#L5517) | [999](../main.pdf#page=999) | 10.12–10.18 |
| 73 | [Main results on the space-time phase](../part10.tex#L7970) | [1023](../main.pdf#page=1023) | 10.18–10.21 |
| 74 | [Induced connections on optical sections](../part10.tex#L9418) | [1037](../main.pdf#page=1037) | 10.21 |

## Part 11 · Optical estimates and curvature potentials

[part11.tex](../part11.tex) · [PDF pp. 1038–1140](../main.pdf#page=1038) · 131 arguments · 23 packets · 17 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 75 | [First-order optical geometry under the bootstrap assumptions](../part11.tex#L5) | [1038](../main.pdf#page=1038) | 11.01–11.09 |
| 76 | [The Hodge decomposition on complete planes](../part11.tex#L3808) | [1075](../main.pdf#page=1075) | 11.09–11.14 |
| 77 | [The sharp bound for the expansion](../part11.tex#L6301) | [1100](../main.pdf#page=1100) | 11.14–11.19 |
| 78 | [Transported coordinates and curvature potentials](../part11.tex#L8440) | [1121](../main.pdf#page=1121) | 11.19–11.20 |
| 79 | [First angular derivatives: proofs](../part11.tex#L8912) | [1126](../main.pdf#page=1126) | 11.20–11.23 |

## Part 12 · Angular alignment and the optical bootstrap

[part12.tex](../part12.tex) · [PDF pp. 1141–1231](../main.pdf#page=1141) · 109 arguments · 23 packets · 33 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 80 | [Angular alignment and the cap estimates](../part12.tex#L5) | [1141](../main.pdf#page=1141) | 12.01–12.14 |
| 81 | [Splitting the shear and estimating its square](../part12.tex#L5455) | [1194](../main.pdf#page=1194) | 12.14–12.18 |
| 82 | [Angular comparison for cutoff torsion](../part12.tex#L7295) | [1212](../main.pdf#page=1212) | 12.18–12.20 |
| 83 | [Exterior geometry of the normal product](../part12.tex#L8075) | [1219](../main.pdf#page=1219) | 12.20 |
| 84 | [Order of the optical bootstrap and the first global chart](../part12.tex#L8117) | [1220](../main.pdf#page=1220) | 12.20–12.23 |

## Part 13 · Signed angular sums and shear

[part13.tex](../part13.tex) · [PDF pp. 1232–1306](../main.pdf#page=1232) · 93 arguments · 17 packets · 66 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 85 | [Phase and frame conventions for the error estimates](../part13.tex#L5) | [1232](../main.pdf#page=1232) | 13.01 |
| 86 | [Radial Plancherel on an angular cap](../part13.tex#L131) | [1233](../main.pdf#page=1233) | 13.01 |
| 87 | [Distance in a global Euclidean chart](../part13.tex#L252) | [1234](../main.pdf#page=1234) | 13.01 |
| 88 | [The exterior operator for the lapse powers](../part13.tex#L312) | [1235](../main.pdf#page=1235) | 13.01–13.02 |
| 89 | [The scalar length of a smooth section](../part13.tex#L931) | [1241](../main.pdf#page=1241) | 13.02–13.03 |
| 90 | [Summation over angles for the scalar lapse family](../part13.tex#L976) | [1242](../main.pdf#page=1242) | 13.03–13.11 |
| 91 | [Physical cap pairs and the second null adjoint](../part13.tex#L4697) | [1278](../main.pdf#page=1278) | 13.11–13.13 |
| 92 | [The shear cross term](../part13.tex#L5333) | [1284](../main.pdf#page=1284) | 13.13–13.16 |
| 93 | [The transport part of the Gram kernel](../part13.tex#L6840) | [1299](../main.pdf#page=1299) | 13.16–13.17 |

## Part 14 · Quadratic contractions and the scalar error

[part14.tex](../part14.tex) · [PDF pp. 1307–1398](../main.pdf#page=1307) · 105 arguments · 23 packets · 55 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 94 | [Contractions in the $A$ terms](../part14.tex#L5) | [1307](../main.pdf#page=1307) | 14.01–14.03 |
| 95 | [Contractions in the $B^2$ terms](../part14.tex#L1307) | [1320](../main.pdf#page=1320) | 14.03–14.09 |
| 96 | [Uniform Sobolev estimates on short null slabs](../part14.tex#L3772) | [1344](../main.pdf#page=1344) | 14.09–14.12 |
| 97 | [Volumes of Euclidean balls](../part14.tex#L5274) | [1359](../main.pdf#page=1359) | 14.12 |
| 98 | [The bound for the differentiated scalar error](../part14.tex#L5308) | [1359](../main.pdf#page=1359) | 14.12–14.23 |

## Part 15 · Strichartz estimates for the parametrix

[part15.tex](../part15.tex) · [PDF pp. 1399–1484](../main.pdf#page=1399) · 115 arguments · 21 packets · 74 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 99 | [The Strichartz estimates used in the proof](../part15.tex#L5) | [1399](../main.pdf#page=1399) | 15.01 |
| 100 | [Energy bounds for the amplitudes in the Strichartz estimate](../part15.tex#L417) | [1403](../main.pdf#page=1403) | 15.01–15.06 |
| 101 | [Geometry of rays and the dispersive kernel bound](../part15.tex#L2529) | [1425](../main.pdf#page=1425) | 15.06–15.08 |
| 102 | [Sublevel estimates for the phase](../part15.tex#L3287) | [1432](../main.pdf#page=1432) | 15.08 |
| 103 | [The sharp $L^4$ Strichartz estimate for the parametrix](../part15.tex#L3558) | [1435](../main.pdf#page=1435) | 15.08–15.21 |

## Part 16 · Wave representation and bilinear estimates

[part16.tex](../part16.tex) · [PDF pp. 1485–1593](../main.pdf#page=1485) · 137 arguments · 24 packets · 52 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 104 | [Leaf energy, the lapse and the connection potential](../part16.tex#L5) | [1485](../main.pdf#page=1485) | 16.01–16.06 |
| 105 | [Energy estimate for the wave equation on a curved background with bounded $L^2$ curvature](../part16.tex#L2421) | [1508](../main.pdf#page=1508) | 16.06–16.10 |
| 106 | [The temporal connection and curvature on the reference product](../part16.tex#L4274) | [1527](../main.pdf#page=1527) | 16.10–16.13 |
| 107 | [Parametrix for the wave equation](../part16.tex#L5420) | [1538](../main.pdf#page=1538) | 16.13 |
| 108 | [The parametrix representation at later times](../part16.tex#L5466) | [1539](../main.pdf#page=1539) | 16.13–16.17 |
| 109 | [Derivative forcing and the homogeneous inverse at later times](../part16.tex#L7357) | [1558](../main.pdf#page=1558) | 16.17–16.22 |
| 110 | [Fixed-phase bilinear and trilinear estimates (part 1)](../part16.tex#L9498) | [1580](../main.pdf#page=1580) | 16.22 |
| 111 | [Strichartz and bilinear estimates](../part16.tex#L9702) | [1582](../main.pdf#page=1582) | 16.22–16.24 |

## Part 17 · Elliptic recovery and higher derivatives

[part17.tex](../part17.tex) · [PDF pp. 1594–1688](../main.pdf#page=1594) · 138 arguments · 21 packets · 31 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 112 | [Derivative estimates for the connection potential](../part17.tex#L5) | [1594](../main.pdf#page=1594) | 17.01–17.04 |
| 113 | [Scalar inverses on the reference leaves](../part17.tex#L1763) | [1611](../main.pdf#page=1611) | 17.04–17.06 |
| 114 | [Spatial recovery and the temporal curl remainder](../part17.tex#L2579) | [1619](../main.pdf#page=1619) | 17.06–17.10 |
| 115 | [The temporal elliptic hierarchy at a fixed finite order](../part17.tex#L4605) | [1640](../main.pdf#page=1640) | 17.10–17.11 |
| 116 | [Finite-order elliptic recovery and the initial potential data](../part17.tex#L5239) | [1646](../main.pdf#page=1646) | 17.11–17.13 |
| 117 | [Induction on the order for the forcing of the potential](../part17.tex#L6193) | [1656](../main.pdf#page=1656) | 17.13–17.16 |
| 118 | [A common smallness threshold for all orders](../part17.tex#L7864) | [1673](../main.pdf#page=1673) | 17.16–17.21 |

## Part 18 · The bootstrap argument and transfer of the bounds

[part18.tex](../part18.tex) · [PDF pp. 1689–1808](../main.pdf#page=1689) · 138 arguments · 35 packets · 101 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 119 | [The bootstrap for the reference developments and its continuation](../part18.tex#L6) | [1689](../main.pdf#page=1689) | 18.01–18.21 |
| 120 | [Transfer of the estimates to the given maximal foliation](../part18.tex#L5992) | [1745](../main.pdf#page=1745) | 18.21–18.26 |
| 121 | [Initial curvature data and comparison of observers](../part18.tex#L8177) | [1766](../main.pdf#page=1766) | 18.26 |
| 122 | [The source of the curvature wave equation in Cartan form](../part18.tex#L8293) | [1768](../main.pdf#page=1768) | 18.26–18.29 |
| 123 | [A weak-$L^3$ bound for the temporal remainder](../part18.tex#L9432) | [1779](../main.pdf#page=1779) | 18.29 |
| 124 | [Regional scalar energy for curvature components](../part18.tex#L9810) | [1783](../main.pdf#page=1783) | 18.29–18.31 |
| 125 | [Registered windows and the curvature flux](../part18.tex#L10587) | [1791](../main.pdf#page=1791) | 18.31–18.35 |

## Part 19 · Higher-order energy and local continuation

[part19.tex](../part19.tex) · [PDF pp. 1809–1906](../main.pdf#page=1809) · 112 arguments · 23 packets · 86 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 126 | [Space-time jets on the initial slice in terms of intrinsic data](../part19.tex#L5) | [1809](../main.pdf#page=1809) | 19.01–19.02 |
| 127 | [Tame coordinate estimates at every order](../part19.tex#L862) | [1817](../main.pdf#page=1817) | 19.02–19.06 |
| 128 | [Data on past caps and traces on moving balls](../part19.tex#L2363) | [1832](../main.pdf#page=1832) | 19.06 |
| 129 | [Null divergence and the reference bounds](../part19.tex#L2579) | [1834](../main.pdf#page=1834) | 19.06 |
| 130 | [Regional energy estimates at all orders](../part19.tex#L2743) | [1836](../main.pdf#page=1836) | 19.06–19.11 |
| 131 | [Uniform local continuation for the reference developments](../part19.tex#L4897) | [1857](../main.pdf#page=1857) | 19.11–19.19 |
| 132 | [Uniform local developments and a collar of maximal graphs](../part19.tex#L7713) | [1884](../main.pdf#page=1884) | 19.19–19.23 |

## Part 20 · Continuation, proof of the main theorem and uniqueness

[part20.tex](../part20.tex) · [PDF pp. 1907–2001](../main.pdf#page=1907) · 123 arguments · 28 packets · 0 citations to later parts

| Section | TeX heading | PDF page | Packets |
|---:|:---|---:|:---|
| 133 | [Coordinates on the initial end and at restart](../part20.tex#L6) | [1907](../main.pdf#page=1907) | 20.01–20.04 |
| 134 | [Classical continuation with finite higher-order data](../part20.tex#L1464) | [1921](../main.pdf#page=1921) | 20.04–20.06 |
| 135 | [Div–curl estimates on maximal slices](../part20.tex#L2344) | [1930](../main.pdf#page=1930) | 20.06–20.08 |
| 136 | [The normalized lapse and normal evolution](../part20.tex#L3388) | [1940](../main.pdf#page=1940) | 20.08–20.11 |
| 137 | [Proof of the main theorem](../part20.tex#L4420) | [1951](../main.pdf#page=1951) | 20.11–20.27 |
| 138 | [Uniqueness of normalized maximal foliations](../part20.tex#L8993) | [1995](../main.pdf#page=1995) | 20.27–20.28 |

[References](../main.pdf#page=2002) are in [main.tex](../main.tex).
