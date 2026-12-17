# The ordered null adjoints and differentiated source tests

**Earlier review.** This note describes the argument at that stage of revision. See the [revision guide](NOTES.md) and [current proof](ANGULAR.md) for subsequent changes.

**Scope.** I checked the two null currents, their time-face terms, the first spatial lapse correction, the second commutator and coefficient rows, rational normal separation, the clipped shear argument and the two source tests. This review uses the actual hypotheses on a prepared prefix. It does not derive the optical preparation from low curvature. In particular it takes the angular shear comparison, the strong ray estimates, and the first-order optical estimates as inputs. I checked their roles at these interfaces. The high-band subtraction argument is outside this review. All line references are to the original split before the standalone end-of-input command.

The [replacement manifest](../repairs/angular-adjoints/apply.tsv) has inclusive whole-line spans. I found no sign error in the ordered identities. The changes remove duplicated coefficient and integration arguments, disambiguate a conditional clipping bound, and exhibit the combined signed flux. No estimate below uses uniform bounds on high derivatives on compact sets. For each fixed integral, smoothness on a compact support gives finiteness. Uniform estimates use the stated low norms.

## 1. Currents, signs and caps

Use the increasing phase convention of S143-02:197–280 and 2397–2509. Write \(T\) for the time normal, \(a=b^{-1}=Tu\), \(N=-b\nabla u\), \(L=T+N\), \(s=N\cdot N'\), \(q=s-1\), \(h=1-s^2\), \(U=N-sN'\), \(V=N'-sN\), and \(\Phi=\lambda u-\lambda'u'\). Thus the spatial vector denoted by \(T\) in S137-01:449–516 is \(U\) here. The chords satisfy \(q=-|N-N'|^2/2\), and \(h=-(1+s)q\).

| Vector | Phase derivative | \(n\,dt\) on the vector |
|---|---|---|
| \(L\) | \(\lambda'a'q\) | \(1\) |
| \(L'\) | \(-\lambda a q\) | \(1\) |
| \(U\) | \(-\lambda a h\) | \(0\) |
| \(V\) | \(\lambda'a'h\) | \(0\) |
| \(W=N+N'\) | \(-(1+s)(\lambda a-\lambda'a')\) | \(0\) |

Indeed \(Lu=L'u'=0\), \(L'u=a(1-s)\), \(Lu'=a'(1-s)\), and \(U\perp N'\), \(V\perp N\). For any compact current \(J\), the divergence of \(e^{i\Phi}J\) is \(e^{i\Phi}(i\,d\Phi(J)+\operatorname{Div}_4J)\). The positive measure is \(dV=n\,dt\,d\mu_t\). In product coordinates the temporal divergence integrates to the upper trace of \(n\,dt(J)\) minus its lower trace, with the slice measure \(d\mu_t\). This verifies the convention of `st:x3-143:compact-current` at S143-02:655–754. A spatial current has zero temporal flux and \(\operatorname{Div}_4Y=\operatorname{div}_{g_t}Y+Y\log n\). The latter correction is essential.

Put \(c_+=ia/(\lambda'q)\), \(C=(\lambda\lambda'q^2)^{-1}\). At a fixed frequency pair choose \(J_1=-c_+FGL\), \(J_2=-CF\,U(G)L'\). The table gives \(H_1=i\,d\Phi(J_1)=aa'FG\), \(H_2=i\,d\Phi(J_2)=c_+FU(G)\). In the first bulk use \(La=ad\), \(\operatorname{Div}_4 L=\tau-d\), \(L=L'+U+qN'\). For the second use \(L'C=-2C L'q/q\), \(\operatorname{Div}_4L'=\tau'-d'\), \(L'=L+V+qN\). This gives
\[
\begin{aligned}
B_1&=-\operatorname{Div}_4J_1
=c_+\bigl((LF)G+F L'G+F U(G)+qFN'G+(\tau-Lq/q)FG\bigr),\\
B_2&=-\operatorname{Div}_4J_2\\
&=C\bigl((VF)U(G)+q(NF)U(G)+(LF)U(G)+F U(L'G)\\
&\hspace{45mm}+F[L',U]G+(\tau'-d'-2L'q/q)FU(G)\bigr).
\end{aligned}
\]
Here \(F\) need only be \(C^1\), \(G\) must be \(C^2\) for the second identity, and all derivatives have cap traces. See `st:x3-143:first-current` at S143-02:756–816 and `st:fm143-2:null-currents` at 1969–2048. For the weighted integrals \(I,I_t\), write \(R_1=c_+FG,\ R_2=CFU(G)\). The [integrated proof](../repairs/angular-adjoints/integrated.tex) uses
\[
 I[aa'FG]= I[B_1-H_2+B_2]+I_0[R_1+R_2]-I_S[R_1+R_2].
\]
The minus signs in the currents are responsible for the plus lower and minus upper fluxes. For the second flux each endpoint is bounded by \(K E r^{-3}\), so their difference costs at most \(2K E r^{-3}\). Both endpoints must be counted. On the compact annular cap product the lower chord bound gives \(-q\ge(r_*-2c_*)^2/(2K^2\Lambda)>0\). Thus every expanded summand times the spectral weight is dominated for fixed data by a constant times \(\mathbf1_{\mathcal K}|h_0(\xi)h_0(\xi')|\). This is integrable on the slab and on each actual cap. The conclusion uses no pointwise weak trace of a completed function.

For a real exchange-symmetric \(S_0\) of the stated regularity, the average of \(ia S_0/(\lambda'q)\) with the conjugated reversed order has coefficient \(i(\lambda a-\lambda'a')S_0/(2\lambda\lambda' q)\). The table identifies it with \(i\,d\Phi(S_0 W/(2\lambda\lambda'h))\), even when \(W\Phi=0\). Spatial integration gives the **negative** spacetime divergence with no extra flux. For the first endpoint \(S_0=FG\), the negative current coefficient reverses that sign, so the **positive** slice divergence appears with the upper-minus-lower bracket. There is no \(W\log n\) in this slice divergence. This pairing requires reality and exchange symmetry, hence is applied only to the indicated combinations in S143-02:818–1059. The derivative of the nonaffinity product at 1385–1459 instead uses the true spacetime divergence.

Finally, \(D=N-N'\) gives \(VF=-D\cdot\nabla_PF\), \(U(G)=D\cdot\nabla_{P'}G\). Thus the singular part of \(B_2\) has sign \(-4\) and denominator \(\lambda\lambda'|D|^4\). This is the term that must be retained for signed angular summation. The entire ordered cross integral before expansion is conjugated on reversing the ordered pair, because the two cap scalar amplitudes are real. The separate current terms are evaluated afresh in the new order.

## 2. A single rational separation argument

For the bidegree expansion in S143-02:1061–1383, 1461–1601, set \(r=\sqrt\Lambda\,\theta\), \(R=2\max(1,A,K)c_*\), \(e_0=6R/r\). The two triples of monomials have total component norm \(6R\). If \(e_0\le 1/(100K^3)\), then \(Y_0=(N_\nu-N_{\nu'})/\theta\), \(E=(z-z')/r\) and \(P=|Y_0+E|^2/2\) satisfy
\[
 \|P-P_0\|_R\le 3Ke_0+e_0^2/2
       \le (3/100+1/20000)K^{-2}<1/(32K^2).
\]
Here the coefficient norm sums absolute component suprema, so \(\|Y_0\|_R\le3K\). The scalar zero-degree coefficients obey \(P_0\ge1/(2K^2)\), \(2-\theta^2P_0=1+N_\nu\cdot N_{\nu'}\ge1\). Their relative perturbations are bounded by \(1/16,1/8\), respectively. Both have zero constant coefficient. The [finite inverse lemma](../repairs/angular-adjoints/finite-inverse.tex) computes each coefficient of the inverse using only the powers through its degree. Taking a supremum of finite subsums gives the geometric norm bound \(4/3\), so neither completeness nor an infinite product in the coefficient algebra is needed.

At the true increments, \(Q=-\theta^2 P=q,\ S=1+Q=s,\ H=\theta^2P(1+S)=h\). The formulas \(U=D-qN'\), \(V=-D-qN\) yield one factor of \(\theta\) from each chord vector. Thus \(m\) chord factors over \(q^a h^b\) cost \(\theta^{m-2a-2b}\). The inverse factors cost at most \((8K^2/3)^{a+b}(4/3)^b\) after removing this power. In the coefficient algebra the normalized numerator factors have norm at most \(20(1+K)^2\) each. Internal contraction sums a subset of the component absolute sum, once per surviving index tuple. Since \(Ac_*\le R/2\), the two factors \((1+k)^4(1+k')^4\) are covered by \((\sup_i 2^{-i}(1+i)^4)^2\). This bound is fixed before the frequencies and the data. In particular a temptation to expand \(1/q\) solely from smallness of \(N_\omega-N_\nu\) would miss the ratio to the *centre separation*.

The common expansion is used through `st:fm137-2:separated-integral` at S137-02:1342–1468. Its conclusion only needs a bound for the integral of the product of cap lengths. This allows one slot to be estimated after radial integration at a fixed angle. The [opposite-cap transfer](../repairs/angular-adjoints/test-normal.tex) uses that observation in place of the second denominator expansion and the separate coefficient test of S139-02:5–108 and 862–1085. It uses the two-sided chord and nonnegative dot-product hypotheses on the full union of the two closed caps of a separated pair, provided in the preparation. It preserves the statement of `st:p1-source:tests`. The unused general algebra in S137-02:343–397 is also removed. The reductions specialize intermediate statements to this application.

## 3. Spatial lapse correction and geometry rows

For the lapse correction in S137-02:1846–1909 take \(G'=d_{P'}\log b'\). Acting on \(-ia\,ff'G'(U)/(\lambda'q)\) with the spatial adjoint in S137-01:518–650 gives
\[
 -(\lambda\lambda')^{-1}\operatorname{Div}_4(ff'G'(U)U/(qh)).
\]
Here \(ab=1\) and \((-i)^2=-1\). This field is spatial, so no time-face term occurs. Use \(U=hN-sV\) on \(f\) and \(U\perp N'\) on \(f'\). The first four differentiated rows have respective chord degrees \(-1,-2,-2,-2\) and powers of \(\Lambda\) from cap products \(3/4,3/4,5/6,1/2\). The third row pairs \(3\) and \(3/2\), and the other rows pair \(2\) and \(2\). With the prefactor \(\Lambda^{-2}\) these give the four terms in S137-02:1966–2013.

For the fifth row \(U(h)=-2sU(s)\) gives \(U((qh)^{-1})=(1+3s)U(s)/(qh^2)\). The projection difference
\(\Pi-\Pi'=-D\otimes N^\flat-N'\otimes D^\flat\)
supplies an extra chord on the \(k\) contribution to \(\Theta-\Theta'\). Thus the \(\chi,\chi'\) terms may cost \(\theta^{-3}\), while \(k,\alpha,\alpha'\) and \(d_x\log n\) cost at most a fixed multiple of \(\theta^{-2}\). The centre estimate for \(\chi_{\nu'} A_\nu^k[f]\) uses the **opposite** ray bound \(1+r\) from S137-02:1619–1634. The difference on the primed cap uses \(1/(4/3)=1/2+1/4\) with the own-face \(L^4\) bound on \(G'\). These are distinct uses of the hypotheses. S137-02:2157–2346 then gives the full unfiltered bound
\[
  C\eta E\bigl(r^{-3}+\Lambda^{-1/6}r^{-2}
                         +\Lambda^{-3/4}r^{-1}\bigr),
 \qquad E=(\eta\kappa^p)^2\gamma_\nu\gamma_{\nu'} .
\]

For the second null adjoint let \(\ell=\nabla\log n\). Both \(L'\) and \(U\) annihilate \(u'\), and \([L',U]t=-U(1/n)=\ell(U)/n\). Hence \(Z=[L',U]-\ell(U)L'\) is primed-screen tangent. In S137-03:6–107, using \(L'=L+V+qN\) and \(U=L-L'-qN'\) gives the displayed \(Z\), and metric differentiation of \(q=\mathbf g(L,L')\) gives
\[
 L'q/q=-d-d'+\chi(V,V)/q-(\zeta+k_1)(V)-q\,k(N,N).
\]
The coefficient \(\tau'-d'-2L'q/q\) therefore contains \(+2d+d'\) and \(-2\chi(V,V)/q\). In S137-03:1020–1272 the eight commutator and twelve coefficient contributions, counting a factor two twice, use only chord powers \(-3,-2,-1\). The \(k\) term uses exponents \(6,3,2\), and the torsion term uses its \(L^8_zL^2_t\) centre paired with \(L^{8/3}_zL^\infty_t\) plus the own-face half-order remainder. Multiplying their bounds by \(\Lambda^{-2}\theta^{-2}\) gives \(\Lambda^{-1/6}r^{-2}\) and \(\Lambda^{-1/4}r^{-2}\), respectively. The temporal commutator uses the \(L^2\) bound on \(L'G\) with cost \(\Lambda^{5/12}\), giving \(\Lambda^{-1/12}r^{-3}\). For the actual slice bound in S137-03:626–716 continuity along each transported ray upgrades the essential time bound, then \(d\mu_t=bJ\,dv\,dy\) gives a bound for every slice. The [four-row proof](../repairs/angular-adjoints/geometry-rows.tex) applies these facts without repeating the cap construction.

## 4. Full differentiated source and tests

Use \(H=\widehat\chi=X+Y\), \(\phi(\beta)=\beta^p,\ \beta=b-1,\ e=\eta\kappa^p\). The equations \(Lb=-bd\) and \(L\tau=-\tau^2/2-|H|^2-d\tau\) imply
\[
 Lf=J\tau-P\tau^2/2-P|H|^2-Md\tau,\qquad
 (P,J,M)=(\chi_0\phi,(L\chi_0)\phi,\chi_0(\phi+b\phi')) .
\]
In this expression \(d\) is the nonaffinity scalar. Differentiate the smooth shear *before* inserting the split. For the screen derivative \(D\),
\[
 B=-DP\otimes H-2P\,DH,\qquad
 d_P(Lf)=D(J\tau-P\tau^2/2-Md\tau)+X:B+Y:B .
\]
Only the two shear slots are contracted. In S139-02:455–663 the bound on \(B\) uses \(\||H|\,|Db|\|_2\), and the other terms use \(\|d\,Db\|_2,\|d\,D\tau\|_2\). On one transported face these follow from
\(\|ab\|_2\le\sqrt{K_f}\|a\|_{L^\infty_yL^2_t}\|b\|_{L^2_yL^\infty_t}\).
Changing the order of the time and spatial norms here would require new hypotheses. The cutoff derivative uses only the annular metric and normal bounds, and the first two derivatives of \(\phi\) are bounded by a fixed multiple of \(\kappa^p\) on \(|\beta|\le\kappa/2\), including \(p=0,1\). Thus the first two terms grouped as \(A\), and \(B\), have separate own-face \(L^2\) bounds \(Ce\), without differentiating a Borel representative of \(X\) or \(Y\).

In S139-01:1104–1174 the statement \(|Y_\nu|\le2|Y_\omega-Y_\nu|\) needs the clipping condition \(B^*\ne B\) with \(B=Y_\nu\). It fails at \(\omega=\nu\) if \(Y_\nu\ne0\). The [explicit case split](../repairs/angular-adjoints/clipping.tex) proves the unconditional bound \(|B:(B-B^*)|\le4|Y_\omega-Y_\nu|^2\). The error then has full-volume \(L^2\) cost \(C\eta^2\delta^2\) by the all-angle \(L^4\) increment. The coarea losses are \(\sqrt\Lambda\) on own faces and \(\Lambda\) for a volume remainder. They are cancelled by \(\delta\) and \(\delta^2\), respectively. This explains the two separate inputs to S139-01:1177–1278. The decomposition at 1320–1400 gives \(A_\nu^k[Lf]=Y_\nu:W+Z\) with bounds \(L^2\) for \(W,Z\) and \(L^6\) for \(W\) at cost \(\Lambda^{5/6}\). The latter follows from the radial profile estimate at exponent six and angular integration. Interpolation gives the full-source \(L^2\) cost \(\Lambda^{5/12}\) after multiplication by the centre \(Y_\nu\in L^6\).

For radial exponent \(-1\), the density is \(\Lambda\lambda h_0(\lambda\alpha)\) on the annulus. Its line transform has \(L^2\) norm \(\sqrt{2\pi}\Lambda J_\alpha\) and supremum \(O(\Lambda^{3/2}J_\alpha)\). Here \(J_\alpha^2=\int|h_0(\lambda\alpha)|^2\lambda^2\,d\lambda\) on admissible angles. On other angles both the profile and \(J_\alpha\) are set to zero. S139-02:757–860 gives
\(\int_{B_{\nu'}}\eta_{\nu'}J_\alpha\,d\alpha\le\sqrt\pi\,\delta\gamma_{\nu'}\)
using the original cap mass. The following two tests use exactly \(1/(11/2)+1/(22/7)=1/2\).

* S139-02:1170–1238 uses \(Y_\nu=Y_\alpha+\Delta_\alpha\). The \(Y_\alpha\) term pairs in its own chart with \(d_P f_\alpha\). For the difference use the all-angle \(L^{11/2}\) increment \(C\eta\theta\) and interpolate \(W\) between \(2\) and \(6\) with weights \(5/11,6/11\). This costs \(\Lambda^{5/11}\).
* S139-02:1241–1353 uses the opposite decomposition \(Y_\alpha=Y_\nu-\Delta_\alpha\). The centre is paired with the strong ray bound on \(A_\nu^k[f]\). For the difference, interpolate the latter cap between \(2\) and \(\infty\) with weights \(7/11,4/11\). This costs \(\Lambda^{4/11}\).

Both use S116-03:1399–1450 at an exponent strictly below six for the increment. The large-angle estimate is a volume estimate. No small-angle own-face estimate is extrapolated to arbitrary separated directions. The [final application](../repairs/angular-adjoints/test-apply.tex) bounds the two rows by \(CEr^{-3}(1+\theta\Lambda^{b_i})\) for \(b_i=5/11,4/11\). Since \(\theta=r/\sqrt\Lambda\), the resulting exponents on \(r^{-2}\) are \(-1/22,-3/22\). For any \(a>0\), \(\Lambda^{-a}r^{-2}\le4^a r^{-2-2a}\) on \(1\le r\le2\sqrt\Lambda\). The [source](../repairs/angular-adjoints/source-sums.tex) and [geometry](../repairs/angular-adjoints/geometry-sums.tex) sums use this inequality, so no logarithmic endpoint is needed. The distinct weight \(\Lambda^{-1/2}r^{-1}\) uses the finite outer radius via the lattice estimate, not the convergent infinite-shell argument.

## Checks and boundaries

Applying the 19 substitutions alone to the baseline removed six reachable statements, added two, and left 8,622 reachable statements with no extra unowned references or cycles. The ten directly substituted units compiled together using the working preamble. The manifest had no overlaps with the other recipes at the time checked. These checks do not prove any input inequality. The key outstanding interfaces for this note are the delivery of the \(L^{11/2}\) shear difference uniformly over directions, the \(L^2_zL^\infty_t\) estimates on own and opposite rays, the all-level screen and cutoff bounds and the earlier first-adjoint comparison outside the compact lapse term. The signs and constants here concern the named rows only.
