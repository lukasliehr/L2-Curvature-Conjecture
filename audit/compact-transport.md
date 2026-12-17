# Compact paired transport and nonaffinity

**Earlier review.** This note describes the argument at that stage of revision. See the [revision guide](NOTES.md) and [current proof](ANGULAR.md) for subsequent changes.

References below use the original SPLIT-CLEAN line numbers, before the end marker. The [compact transport manifest](../repairs/compact-transport/apply.tsv) has 59 spans. The two superseded S144-03 density citations at 997 and 1101 were retired from the earlier angular-bands manifest. Its S140-02:587 chart-density insertion moved to this manifest with a direct proof from the metric determinant. The missing opening of the nearby comparison sentence at S116-03:1491 was restored in the existing analytic-shear replacement.

## Which hypotheses survive

**Checked for the full compact comparison.** S144-03 uses `st:fd144-2:paired-compact` only for the full \(A_L,A_d\) rows. At S140-02:175 the revised `st:fm140-2:pair-data` retains the optical chart, measures, original annular datum, cap increments, degree weights and two fields.

* (F) requires the pointwise \(C_{\rm f} e\) bound for \(f=\chi_0\tau(b-1)^p\) and its support in a bounded common closed label interval \(I\) with preassigned length bound.
* (P) at positive size gives the two individual `st:fm139-1:transport-data` records. They use the same increasing-time branch, cutoff, prepared shear, physical geometry and spectral datum. Each has all four radial inputs, with masses always taken from \(h_0\). The first-adjoint products use the \(-1\) exponent after spatial integration by parts. The zero-size convention requires only (F), giving \(f=0\).

The former (H) and (R) required moving heat images, their weak transports and estimates on high bands along comparison rays. Neither appears in this calculation. S140-02:1238 now adds just the full spatial derivative bounds on \(Lf,d\), the restricted \(L^6\) bound on \(d\), and the separation inputs. The centre mixed norm of \(d\) is already in (P)(1). The old pairing-specific \(\mathsf S(f)\) premise is also unnecessary. No integer threshold \(M\), high subtraction, product of weak transports or interchange of infinite heat sums is used.

The matching proofs are S144-03:977 and S147-06:874. On the prepared pairs (F) follows from the uniform label interval, \(|\tau|\le K_{\rm ind}\eta\), \(|b-1|\le\kappa/2\) and the bounded cutoff. (P) uses the centre bounds for \(1,f_p\), the \(p=0\) case for \(\chi_0\tau\), and full bulk bounds at lapse powers \(-4,\ldots,3\). The operator for changing rays is not applied in these proofs. The individual records retain the split estimates of S116 and the original source powers, with \(A\) fixed before the cap radius. Increasing the fixed prefactor does not change the degree-four margin. The matching edits in S136-05:534–545,1758–1759 and S137-03:555–622 remove the corresponding heat clauses. The full scalar itself still has its actual time-face values.

## Local and cross-cap estimates

**Direct full-source proof.** S139-02:110 now invokes S010-03:2301 on the normal vacuum product. The equations
\(c=-b^{-1}\tau,\ Lb=-bd,\ L\tau=-\tau^2/2-|\widehat\chi|^2-d\tau\)
give the full \(Lf\) and hold at the caps by continuity. The full ray data at power zero supply the sectional spatial gradient. Every angle belongs to an individual closed cap by the partition of unity, including when there are no separated pairs. The bound \(|c|\le C_c\eta\) and the cutoff and polynomial derivative bounds give
\[
 |d_P f|\le C\kappa^p(|\tau|+|d_P\tau|+\eta|d_P b|).
\]
Thus \(\mathsf S(d_Pf)\le Ce\) by the transported face estimates, with no heat regularity of \(f\). S137-03:737–766 uses this version for the differentiated coefficient cap. The S139-02:455 derivative \(d_P(Lf)=A+Y:B\) differentiates the smooth shear first and inserts its localized split afterwards. No derivative of the moving split is required there.

**Stronger cross-cap bound.** S139-01:1402 now uses the nearby \(L^3\) face comparison at the first centre and the all-angle \(L^4(dV)\) comparison between centres. This requires neither of the improved endpoints \(4,6\) for the corresponding increments. With \(T=A_\nu^k[Kg]\) and \(D=D_ke\gamma_\nu\), the absolute coarea lemma at exponents \(2,4\) gives
\[
 \|T\|_2\le CD\eta\sqrt\Lambda,\qquad
 \|T\|_4\le CD\eta\Lambda^{3/4}.
\]
The product essential bound on \(g\) can be enforced pointwise by changing a Borel product-null set, which preserves the angular sections for almost every slab point. On \(H_{s,\omega}\), \(|\omega-\nu|\le\delta\le c_F\) gives
\(\|Y_\nu\|_3\le\|Y_\omega\|_3+\|Y_\nu-Y_\omega\|_3\le C\eta\).
Hölder with \(K\) in own \(L^6\), followed by coarea at \(2\), gives
\(\||Y_\nu||T|\|_2\le CD\eta^2\sqrt\Lambda\).
Because \(Y_\nu\) is independent of the integration angle, the cap identity here is just a slot permutation. Change centre **after** the cap integral using
\(\|Y_{\nu'}-Y_\nu\|_4\le C\eta\theta\).
The resulting cost is \(CD\eta^2(\sqrt\Lambda+\theta\Lambda^{3/4})\). Pairing with \(Y_{\nu'}:U'+V'\) from S139-01:1320 therefore gives the correction \(1+\theta\Lambda^{1/4}\) in place of \(1+\theta\Lambda^{1/3}\). Zero masses and null time intervals require no division.

I also checked the clipping split at S139-01:1104,1177. When clipping occurs \(|Y_\nu|<2|Y_\omega-Y_\nu|\), so the extra contraction is at most four times the squared increment. The error costs \(O(\eta^2\delta^2)\) in volume \(L^2\). The coarea losses are covered by \(\sqrt\Lambda\delta=c_*\) and \(\Lambda\delta^2=c_*^2\). The \(L^2,L^6\) interpolation for \(U\) gives \(L^3\) at cost \(\Lambda^{5/12}\), which pairs with the \(L^6\) centre shear. This is the loss entering the differentiated scalar product in S140.

## Adjoint and summation

**Checked.** In S140-02:1782 the conjugate reverse integral restores the phase and the product \(h_0(\xi)\overline{h_0(\xi')}\). Since \(W=N+N'\), \(W\Phi=-(1+s)(\lambda a-\lambda'a')\) and \(h=-(1+s)q\), the mean coefficient times \(e^{i\Phi}\) is \(W(e^{i\Phi})/(2\lambda\lambda'h)\). Coordinate integration by parts gives a minus sign and uses the full density \(n\sqrt{\det g_t}\), with zero time component. S140-02:1835 thus retains \(W(\log n)/h\). The two projected vectors are \(\Pi W=V,\Pi'W=U\). The trace, screen quadratic and acceleration coefficients have angular degrees \(2,2,3\).

S140-02:2201 integrates finite rank squares first. The absolute charge gives a common majorant on the compact support cylinder times the cap product, bounded by \(2\Lambda^{-2}\theta^{-m}C_*|\Omega||H||H'||h_0 h_0'|\). The annulus has finite measure and \(h_0\in L^2\). Dominated convergence permits passage to the full tensor expansion, with the second cap conjugated. S140-02:1908 uses the \(3/2\) norm over the finite level interval at cost \(|I|^{1/6}\). The original support in (F) is sufficient for every differentiated compact factor.

For \(r=\sqrt\Lambda\theta\ge1\), the common prefactor is \(\Lambda^{-2+m/2}r^{-m}\). The derivative costs \(5/6\) and \(11/12\) at degree two give \(-1/6,-1/12\) in frequency. The new cross correction gives \(\Lambda^{-3/4}r^{-1}\) and \(\Lambda^{-1/4}r^{-2}\) in the two degrees, so the existing compact estimates at S140-02:2292 and their signed comparison remain valid. The nonaffinity calculation still freezes \(d\) at the centre, using \(Q_\nu(d_\nu)\) directly with the strong norm of \(A_\nu^k[f]\). The difference on good faces costs \(\eta\delta e\) before the \(L^2\) coarea loss.

## Limits of this check

The 24 revised units compiled in isolation. Against a snapshot before the compact edits, the isolated dependency replay removed 45 labels from the closure of `st:fd140-2:compact-estimates` and 16 globally. A temporary application and pruning of the concurrent edits with report writes disabled passed the structural checks. This calculation still assumes the localized shear comparison, the full single-cap and optical bounds, the geometric derivative suppliers and the separated-coefficient expansion. The physical initialization and other signed terms have their own dependencies. No Lean commands or shared generation were used.
