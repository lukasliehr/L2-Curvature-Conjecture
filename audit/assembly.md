# Continuation, comparison and the final quantifiers

**Finding.** The final argument gives the five conclusions of
`thm:main` in S001-01:1534–1674 once its analytic and geometric
inputs hold. The labels of the initial datum stay fixed. A branch-dependent
restart width suffices. One detail needs an explicit proof when the
universe of the requested spacetime can be smaller than that of the
labels. The carrier replacement below supplies it.

[The 17 individual checks](assembly.tsv) cover every UH-S208-2 row from
[the original list](upstream-pending.tsv), in order. **Direct** means
that the displayed calculation, restriction or logical inference was
checked from its stated premises. **Conditional** means that the proof
uses a substantial result whose statement and application I checked
here. **Repair** identifies an omitted step supplied in TeX. These
statuses concern this part of the proof. I did not independently prove
the reference estimates, local existence theorems, common vacuum
embedding or every imported mathlib fact. All line numbers below refer
to the original files, before their end-of-input markers.

## A short proof from the indicated inputs

1. **Fix the constants.** Use one common preparation
   `st:xt-208:preparation-exists` (S208-04:1041–1083). At fixed \(M\ge0,\nu>0\)
   set
   \[
   K_0=38C_RM+1,\qquad z=\nu/(2C_V),\qquad
   T_0=T_S(K_0,z),\qquad C=\max(1,228C_RM,C_V/\nu).
   \]
   S208-05:288–330 gives \(T_0>0,\ C\ge1\). Take \(T=T_0/2\).
   The separate higher-order construction uses the **physical** parameters
   \((C,C^{-1},T_0)\), with size and radius from S195-03:778–807 and the
   extension-indexed function of S195-03:903–913. With \(D_m\) the
   constants of S195-03:2149–2161 set \(A(m)=r^{-m}D_m\). These numbers
   precede the choice of carrier, datum, order of a particular estimate,
   prefix and comparison. S208-05:396–426, 574–582, 610–655 makes this
   a higher estimate **on a closed prefix already known to have finite
   observer supremum at that order**. Its use of S195-01:66–79 is valid
   since \(P_0\le P_m<\infty\), the datum has its end, the development
   is admissible and the low bounds give (L1) and (L2).
   No step divides by \(P_m\) or \(M\).

2. **Form one branch.** For a datum satisfying S001-01:1540–1549 use
   `st:fd208-2:seed` (S208-06:869–952). Keep the extra chart
   \(\Phi:\Sigma\setminus K\to E_R\) for restarts. Let \(S\) consist
   of those \(0<b<T_0\) admitting a regular closed prefix in the
   sense of S208-05:659–679. Restriction, S208-05:808–820, makes \(S\)
   downward closed. The seed restricted to \(\min(\sigma,T_0/2)\)
   makes \(r_*=\sup S>0\). Suppose \(r_*<T_0\).
   For \(0<a<r_*\) choose \(b\in S\) above \(a\).
   The number \((a+b)/2\in S\cap(0,r_*)\) is strictly above \(a\).
   This works even if \(r_*\in S\).
   Choose an increasing cofinal sequence and use the canonical
   isometries on common cuts (S030-02:2135–2156) followed by
   S203-01:2399–2406. The result is a smooth admissible branch on
   \([0,r_*)\) with **regular** cuts of every positive length below
   \(r_*\) by S208-05:1166–1227.

3. **Bound the branch.** The low estimate applies on the half-open
   interval. For each \(s<r_*\), take the regular cut of length
   \((s+r_*)/2\) and apply the higher estimate there for each \(m\ge1\).
   The identity inclusion of the strip preserves the full ambient
   jets and all observer integrals by S208-05:686–699. Thus
   \(H_m(s)\le \operatorname{ofReal}(A(m))P_m\) on the whole branch.
   Use \(B_m=A(m)\operatorname{toReal}(P_m)\) in
   `st:a21-intrinsic-recovery:interval` (S206-02:1752–1795).
   This gives a finite bound uniform in time for each intrinsic order.
   At \(m=1\) it also gives a pointwise bound on \(|k|\) and controls
   \(P_0\) by \(P_0\le P_1\) on each leaf. Equality of completed and
   Borel integrals follows from S206-01:123–130 for the smooth squared
   lengths.

4. **Restart once.** The three suprema required by
   `st:mixed-coordinates:fixed-restart:atlas` (S204-02:2296–2381)
   are finite. The time-zero coordinate hypotheses hold in the chart
   kept in step 2. That theorem gives one atlas for the entire family
   \((X_s\circ\Psi_s^{-1})^*(g_s,k_s)\) on the original labels.
   Apply S203-02:292–402 through S208-05:1042–1125 **to the family**
   with one mixed bound and one sequence of order bounds. Relabelling by
   \((X_s\circ\Psi_s^{-1})^{-1}\) gives a regular closed prefix of
   length \(\sigma>0\) from each literal leaf. Now choose
   \(s=r_*-\min(r_*/2,\sigma/4)\) and \(c=s+\sigma\).
   Then \(0<s<r_*<c\). On each \([s,u]\) with \(s<u<r_*\),
   S208-06:2271–2286 translates the old product into the leaf labels.
   The two products have the same initial leaf data, so their canonical
   comparison satisfies exactly S203-01:2416–2420.
   Glue and take the maximum of the two finite observer suprema
   on \([0,s]\) and \([s,c]\) at each order. S208-05:1552–1576
   identifies the labels at the join. Restriction to
   \((r_*+\min(c,T_0))/2\) contradicts the upper bound \(r_*\).
   Consequently \(r_*=T_0\), and a member above \(T_0/2\) restricts to
   the desired **closed** slab. Neither attainment of \(T_0\) nor a
   width uniform over different initial data is needed.

5. **Read off the conclusion.** Transport the reached witness to the
   specified universe as below. The normal product, completeness,
   labelled initial maps and cap derivatives follow from S208-01:220–281,
   707–730 and S001-01:1129–1322. The single compact-core atlas is
   S208-06:800–866. Apply the low and higher guarantees to this same
   regular closed slab (S208-06:1118–1177). In S001-01:1324–1439,
   \(H_0=N_0\) and \(H_m=\sum_{j=0}^m N_j\), with all \(j+4\)
   ambient slots retained. The upper bounds pass to the supremum and
   the lower volume bound to the infimum in the complete lattice.
   Given **any** record of S001-01:866–940, its atlas on the whole
   interval supplies a chart window at every time. S208-06:1063–1115
   supplies the unique normal product from the remaining fields.
   Put \(J_*=[0,T]\cap J'\). It contains a positive interval since both
   factors are forward. With \(Y,Y'\) the restricted products,
   \(\Psi=Y'\circ Y^{-1}\) satisfies all three identities of
   S001-01:945–952 by S030-02:2135–2156. This also covers a common
   attained upper face. S001-01:1501–1531 supplies the optional exact
   pair of real initial sizes, including finiteness of \(v_0\).

## The local omission and its repair

S208-06:1181–1186 and S001-01:1535–1540 quantify the initial,
constructed and comparison universes separately. The common product
used by S203-01:2464–2466 has the labels as a factor. A construction
in the label universe alone does not give a witness in a prescribed
smaller universe. [The carrier paragraph](../repairs/assembly/carrier.tex)
replaces S208-06:1316. A Hausdorff space with countable base
\((U_j)\) injects into the subsets of \(\mathbb N\) by the indices of
the basic opens containing each point. Form the subtype of codes
realized by some point, lift to the prescribed level and transport all
charts, fields and atlas data along that bijection. Every chart
calculation and each paired coordinate volume integral is unchanged.
The initial **labels** remain the given points. The resulting regular
prefix can be used in S208-06:1317–1356, including comparison with any
allowed carrier. This step uses no numerical choice depending on the datum.

## Two shorter intermediate arguments

**One fixed coordinate change.**
[The current proof of the join](../manuscript/S208-06.tex#L289)
retains the assertion of `st:fd208-2:join` (S208-06:612–618).
Only the time-\(b\) transition \(F=\psi_b\circ\phi_b^{-1}\) is used.
S208-02:631–665 supplies both radial lower bounds, hence
\[
  E_D\subset\Omega=F(E_L)\subset E_4
\]
for sufficiently large \(L,D\). For all times on the second piece
the inverse chart \(\psi_s^{-1}\circ F\) is defined on **all**
of \(E_L\) since every \(\psi_s\) maps onto \(E_1\). Its forward
chart on \(\psi_s^{-1}(\Omega)\) is \(F^{-1}\circ\psi_s\), onto exactly
\(E_L\). The omitted set is compact by S208-02:510–530. At the join
the inverse slice maps agree. The charts paste by S208-06:571–609,
including the degenerate second piece \(c=b\). On a dyadic shell of
scale \(2^j\), S208-02:954–967 gives
\(\int w^2 |u|^4\le C\,2^{-j}\|u\|_{H^1_{-3/2}}^4\).
The summable estimate bounds the products in the differentiated
connection transformation and in the two tensor pullbacks.
The new metric difference is
\(h_b^\phi-e+F^*(h_s^\psi-h_b^\psi)\), preventing an unsupported
claim that the Euclidean metric itself has finite weighted norm.
The radial return to \(E_1\) at S208-06:658–759 is unchanged.

**Comparison with integrated lapse.**
[The replacement for local comparison](../repairs/assembly/integrated-lapse.tex)
uses S217-01:471–485 and 596–612, hence still requires the substantial
common vacuum embedding of S034-07:2593 onward. It replaces the auxiliary
quantitative width and uniform lapse assertion at S217-01:1268–1274
by existence of some positive width. Its sole consumer
[at S217-01:1614–1630](../repairs/assembly/restart-consumer.tex)
needs only such existence. The restart corollary (1425–1457) and the
target comparison assertion remain unchanged.

On each product \(0<n\le1\) follows from S013-03:372–389, 551–557.
The lapse converges to one off a compact set for each fixed time.
For an escaping label sequence the integrated deficit on a fixed
\([0,a]\) tends to zero by S004-01:536–543. The compact exhaustion
argument in the replacement promotes this to an off-compact limit.
This proves a lower bound for \(\int_0^a n\) uniform in labels,
without assuming uniform pointwise convergence of the lapse in time.
A normal line leaving the other open image is inextendible there and
therefore hits its level \(a\). On the common portion the derivative
of the other clock is at least the first lapse. Thus every small
level has a unique hit with height minus time bounded above by the
integrated deficit. A positive maximum propagates by
`sc:graph:tangency` (S030-02:1958–1964) and contradicts the tail.
Reversing the hits identifies the levels, then the normal labels.
S030-02:2251–2328 propagates local equality on each finite subinterval
by taking the supremum of agreement times. Only continuity is used
at a common terminal cap. There is no assumption of a uniform local
comparison width, of regularity of the comparator, or of any higher
observer bound on it.

## Checks and residual dependencies

The [five whole-line changes](../repairs/assembly/apply.tsv) operate on
two original files. The [list of omitted statements](../repairs/assembly/pruned.tsv)
compares their effect alone against the original reference closure of
`thm:main`. The reachable count drops from 8,626 to 8,548, with 15
direct deletions and 63 additional statements outside the shortened
closure. No retained statement references a deleted label. The modified
reference graph has a topological ordering. A local two-pass TeX check
of the two patched sections with the supplied preamble succeeded.
References to other sections are external to this isolated typesetting
test. These checks cover structure and typesetting only.

The key remaining proof obligations are the joint preparation at
S208-04:1041, the low bootstrap of S181-03:2368 and 2497 used at
S208-05:254–278, the conditional higher estimate
S195-02:2153 through S195-03:2149, the intrinsic recovery
S206-02:1752, and the classical existence and comparison theorems.
In particular S204-02:1818–1869 uses the all-order normal estimates
S207-03:1342 onward, then uses their kinetic and lapse bounds to
meet the extra two suprema of S199-01:1273–1282 at S204-02:2035–2047.
Uniform harmonic relabelling and the common mixed bound in S204 are
essential to applying S203 to a family. A proof supplying merely
one atlas per leaf with uncontrolled constants would not close step 4.
The carrier repair and the two shortcuts do not establish any of these
analytic inputs independently.
