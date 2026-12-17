# The phase, both errors and the fixed-phase wave estimates

**Earlier review.** This note describes the argument at that stage of revision. See the [revision guide](NOTES.md) and [current proof](ANGULAR.md) for subsequent changes.

**Result of this check.** The two weighted error bounds, low-frequency exponents, and perturbation argument for later caps are consistent with the stated inputs in the places checked below. I found no counterexample to these implications. The main remaining risk in this part is establishing the input inequalities uniformly over the actual prefixes. In particular S147-07 alone is a conditional result. I traced the additional argument to the signed angular form and its use in S180-06. I did not verify every estimate entering that form.

I supplied [three shorter proofs](../repairs/parametrix/apply.tsv). The replacements jointly remove 12 statements from the original main dependency set. One intermediate lemma is specialized to its only application. All locations in this note are **original** split file numbers and line numbers. Nothing after an end-of-input marker is used as evidence.

## What changes in the shorter proof

* **Angular kernel.** Keep S115-05:1678–2108, 2317–2425 and 2529 onward. In the earlier angular-rotations.tex the function
  \(h(z)=\int d_w L_\rho(z,w)[Y(w)]\,d\sigma(w)\)
  is smooth even for \(Y\in L^2\), for each fixed \(\rho>0\). The three rotation fields \(V_i=e_i\times z\) have zero divergence and \(\sum_i V_i V_i^{\mathsf T}=P_z\). With \(R_i=V_i\cdot\nabla\) and \(J=-\Delta_z L_\rho\), rotation invariance gives \(R_i^zJ=-R_i^wJ\). Testing \(-\Delta h\) against \(h\) and integrating the rotation derivatives by parts gives \(\|\nabla h\|_2^2\le8\pi\|Y\|_2\|\nabla h\|_2\) by the existing scalar bound. This proves the mixed estimate directly on the full \(L^2\) space and keeps the original constant in `st:p1-sphere:upper`. It skips eigenbases, polynomial approximation and the density passage in S115-05:2110–2316 and 2427–2528. The sign of the kernel is essential. The positive scalar form at 1854–1906 enters with coefficient \(-2\) at 2587–2589. Taking absolute values before this step would lose the cancellation.
* **Tensor powers in an annulus.** Replace the compact Gram calculation and Laplace expansion in S135-01:1242–1445, 1484–1539 and S132-01:1043–1158 by [tensor-lifting.tex](../repairs/parametrix/tensor-lifting.tex) and [the support check](../repairs/parametrix/compact-support.tex). The old lemma allowed noncompact symbols and arbitrary scalar bound \(X\). The replacement uses compact support and \(X\le B\eta\). The sole caller, `st:fd135-1:localized-bulk` at S135-01:1649–1684, takes \(f=\chi\square u\) with compactly supported \(\chi\), \(B=K\), \(X=K\eta\). The exterior estimate stays separate. With \(a_m=f(b-1)^m\), set \(G=A_{a_m N^{\otimes r}}h\) and \(W=A_{b a_m N^{\otimes(r-1)}}(\lambda^{-1}h)\). The principal derivative of \(W\) is \(i\sigma G\), and the principal term of \(\operatorname{div}G\) has rank \(r-1\). On pairing the gradient with \(G\), the \(\Lambda^{-1}\) in the size of \(W\) cancels the \(\Lambda\) in the divergence bound. The two coefficient derivatives use own-face coarea. Two iterations suffice. This preserves the bound needed at S147-02:726–747 for all powers, without factoring any angle-dependent symbol outside the angular integral.
* **Local weak uniqueness.** [cone-duality.tex](../repairs/parametrix/cone-duality.tex) replaces S160-01:1311–1585. Compact smooth waves at an arbitrary cap were already constructed independently at 1250–1292. Extend the speed bound from the cone by convex interpolation of the matrix \(n^2g^{-1}\), solve a smooth terminal problem, and use S020-02:440–458 to keep the solution in the original cone. The formal transpose of the scalar divergence equation then gives weak uniqueness by one time cutoff. The boundary error needs only the continuous local \(L^2\) traces of \(u,\partial_q u\) already required at S160-01:1294–1309 and 1561–1570. This preserves the local comparison used in S161-03:517–609, including the endpoints. No commutator estimate for a mollified weak wave enters this proof.

The three changes alone, applied in memory to the original files with the statement scanner in `scripts/route.py`, gave 8,614 reachable statements and 33,101,076 bytes of reachable statement text, down from 8,626 and 33,136,182. The revised graph sorts without a cycle, has no new unowned references, and the 12 removed statement labels have no surviving uses in the main route. The replacement proofs typeset together with the original preamble. These checks cover the text and dependency effects, independent of other changes in this workspace.

## Inputs that must stay explicit

1. **The initial map is paired.** S055-01:1632–1656 fixes a smooth cutoff with support radius \(3/2\). The strip margin in S057-01:1027–1087 and the third angular value bound in S063-01:2602–2681 concern the selected auxiliary construction. S055-01:2661–2738 transfers the latter to the glued seed. The uniform small third derivative belongs to the phase with \(x\cdot\omega\) subtracted. Already in flat space the third directional derivative of \(x\cdot\omega\) along a great circle is \(-x\cdot e\). The absolute bound is used only on bounded sets in S089-02:2567–2618.
2. **The auxiliary and physical metrics have different roles.** The hypotheses on the auxiliary row map appear at S091-01:634–668. Its supplier S028-03:2353–2415 includes surjectivity as well as a lower bound. S091-01:811–906 identifies its two norms, and 1152–1196 transfers the inverse after controlling the physical velocity-row difference in both norms. The critical smallness checks are \(4d\le1/2\) and \(8\sqrt 2d\le1/2\). A lower bound alone would give closed range and injectivity. Surjectivity requires a separate argument. I did not reprove the initial Fourier integral operator estimates or the strong-parametrix index theorem.
3. **Order the branches before extending the graph.** In S091-01:1799–1800 choose \(V=-U(x,-\omega)\) to give \(p_-(x,\omega)=U(x,\omega)\) and \(p_+(x,\omega)=-U(x,-\omega)\). The swap reverses the velocity sign by 1471–1510. For the unnormalized integral the factor is \(c_F=(2\pi)^{3/2}\) by 1834–1855. For \(h=\lambda f\) the graph domain is the preimage under \(c_F\dot{\mathcal C}_g\) of positions with square integrable gradient. The pure target at 1891–1905 has position modulo constants. The graph takes its unique \(L^6\) position representative and keeps velocity in \(\dot H^1\). This explains S179-03:1804–1876 and the inverse bound \(\max(1,C_{\rm sel}/c_F)\). The unweighted spectral \(L^2\) norm of \(h\) is not part of this graph.
4. **Fixed-face energy is an input to the error proof.** S149-01:80–162 requires a smooth maximal vacuum normal product, \(1/2\le n\le1\), uniform metric comparison, finite \(\|D_xg\|_{L^\infty_tL^3_x}\), a Coulomb frame, signed submersions, fixed-region flux identities, section trace and Sobolev estimates, coefficient bounds and the scalar multiplier estimate for compactly differentiated tests. The multiplier constant is \(\beta=M^2\epsilon\). The optical size is \(\eta=C_0 M\epsilon\). The graph weight \(\eta_*>0\) is fixed with \(\max(K_WM\epsilon,\beta)\le\eta_*\le(40K_W10^4K_W^2)^{-1}\). Smallness of \(\eta\) alone does not impose this uniformly in \(M\).
5. **Bootstrap order.** S152-04:563–627 uses uniform section bounds and uniform decay of \(\tau,b-1\) at infinity for continuity of the running suprema. Pointwise continuity for each ray would be insufficient. The first-contact proof at 630–738 invokes only the optical improvement. The scalar hypothesis in S152-02:1883–1967 is obtained from the provisional reference bound (B8) at S152-04:1429–1479. S156-01:1761–1816 localizes it by subtracting the exterior constant and cutting in time. These steps precede the conditional band conclusion in S152-04:1877–1892. In particular first energy used at S147-05:739–768 still contains the source term.

## Both error bounds

Write \(dV_0=dt\,d\mu_t,\ dV=n\,dV_0\) and use first-slot-linear pairings. For the increasing phase put \(c=\square u=-b^{-1}\tau,\ N=-b\nabla u,\ \kappa=1/64,\ \beta_b=b-1\). The scalar \(c\) in S136-06:146–152 uses the opposite sign. Its positive expansion \(b^{-1}\tau\) is the same coefficient occurring in the signed cap functional. The differentiated formula in S147-01:1977–1979 uses the wave sign. For \(h=\lambda f\) it gives
\[
  \square S f=i A_c h,\qquad
  d_{\mathcal M}\square S f
    =i A_{d_{\mathcal M}c}h-A_{c\,d_{\mathcal M}u}(\lambda h).
\]

**The angular estimate.** At scale \(\Lambda=2^j\), S147-02:419–445 requires an upper bound on the signed sum of the separated real cross terms for **all** powers \(p\), all macrocaps and all annular data. This hypothesis remains explicit at S147-07:529–569. Its supplier is `st:p1-signed:theorem` in S136-05:1920–1998, applied to the prepared domain. That proof first compares the sum with the angular gradient form by S136-05:1863–1917, with ordered and unordered pairs accounted for by division by two. The angular map and mask are treated at 2047–2164, with the actual signed form estimate at 2377 onward. The use of a common \(C_{\rm TP}\) before choosing the datum is explicit in S180-06:1270–1282. Lines 1284–1341 and 1385–1416 there identify the two branch conventions, normalize \(f_p=\chi_0\tau\beta_b^p\), and supply the hypothesis. Thus the conditionality at S147-07 is not on its own a missing premise.

For neighbours one can use \(2|\langle V_\nu,V_{\nu'}\rangle|\le\|V_\nu\|^2+\|V_{\nu'}\|^2\) and the bounded cap degree. The diagonal sum uses \(\sum_\nu\eta_\nu=1\) against \(|h|^2\). S147-02:581–652 then passes from disjoint macrocaps to the full annulus by Cauchy–Schwarz. This direction of the estimate uses only the signed upper bound. Replacing it by a sum of absolute values over separated pairs would impose a stronger requirement.

**The radial estimate.** S135-02:1807–1889 gives the precise weak derivative and torsion tests. They are required in addition to the size and gradient bounds on each face. In particular \(NQ_sNf\) has a volume representative and a bound on almost every level by \(K E(2^s+2^{s/2}\mu_\omega(v))\), with \(\sup_\omega\|\mu_\omega\|_2\le K\). The radial split at 2122–2186 moves the high filter onto the test via self-adjointness. The two integrations by parts at 2401–2540 use the supported torsion test at 2338–2398. With \(j\ge k+2,\ s=\lfloor(j+k)/2\rfloor\), the five costs at 2600–2612 are
\[
  2^{k-j},\quad 2^{k-s},\quad 2^{s-j},\quad
  2^{(s-j)/2},\quad \eta 2^{-j/2}.
\]
Their sum is at most \(6\,2^{-(j-k)/4}\). In this use \(k\ge0\). S147-02:1465–1575 assembles the localized pair estimate. The strong sectional realization invoked at S147-02:1378–1445 is one place where quantitative slab estimates and qualitative smoothness play distinct roles.

**Global assembly.** From S147-01:1870–1927 and 1968–2065 the low part costs \(\|\lambda h_{<1}\|_2\le\|h_{<1}\|_2\) by own-face coarea. For high frequencies take \(x_j=\|h_j\|_2\) on disjoint shells. For a fixed gap \(d\), \(\sum_k x_{k+d}x_k\le\|x\|_{\ell^2}^2\). Thus the squared shell synthesis costs the finite kernel mass \(3+2q^2/(1-q)\) with \(q=2^{-1/4}\). For the localized version add the exterior estimate at the level of the full annular datum. This gives
\[
  \|A_{c\beta_b^p N^{\otimes r}}h\|_{L^2(dV_0)}
  \lesssim \eta\kappa^p\|h\|_2,\qquad r=0,1 .
\]
Use \(p=r=0\) for the first error bound. For the second, own-face coarea gives \(\|A_ch\|_2+\|A_{dc}h\|_2\lesssim\eta\|\lambda h\|_2\). The remaining term has observer components \(b^{-1}(1,-N^\flat)\). Summing the operator bounds over \(p\) for \(b^{-1}=\sum_p(-\beta_b)^p\) costs at most \(\sqrt2/(1-\kappa)\). This yields the two required estimates
\[
 \|\square S f\|_{L^2(dV)}\lesssim\eta\|\lambda f\|_2,\qquad
 \|\square S f\|_{L^2(dV)}+
 \|d_{\mathcal M}\square S f\|_{L^2(dV)}
       \lesssim \eta\|\lambda^2f\|_2 .
\]
S147-01:2067–2100 extends along the same annular truncations on the intersection. Lines 2145–2207 handle reflection, complex conjugation, the change of density and cuts. There is no operator-norm inference from pointwise smallness of \(\beta_b\) alone.

**A shortcut to reject.** The lapse difference over a full face need not be square integrable. In an asymptotically flat chart with flat metric pulled back by \(r\mapsto r+a\) on the end, the inverse metric is the radial projection plus \(H^{-2}\) times the transverse projection, \(H=1+a/r\). For affine phases and on \(x\cdot\omega=0\), \(b_\omega=H\) and \(b_\nu=H(1+(H^2-1)(\widehat x\cdot\nu)^2)^{-1/2}\). For a distinct nearby direction \(\nu\), the difference is bounded below by \(c_\nu a/r\) on a sector of positive angle. Its square integrates like \(a^2\int^\infty dr/r\). This calculation explains the obstruction discussed separately in S147-07:764–787. Keep the exterior separated series in S147-07:503–527. Only its remainder carries the full \(L^2\) difference bound. I did not use the example's separate assertion about selected extensions as a premise.

## Dispersion, low bands and summation

* S150-01:568–586 requires control of the angular derivative of \(b\), the angular Gram matrix, two-sided chord comparison and global optical coordinates. S115-05:1513–1611 supplies alignment from stronger derivative bounds. At S151-01:589–643, 746–829 the directional error on the transition annulus is bounded by \(6(17/800)(27/10)\sqrt{m(\ell+m)}\), leaving at least \(1/4\) of that scale for monotonicity. S151-01:1026–1068 gives the sublevel measure \(56\pi h/|t-s|\). Integration against \(2\rho^2h/(1+\rho^2h^2)^2\) gives \(28\pi^2/(\rho|t-s|)\) in S152-01:1318–1355. For the high-frequency \(TT^*\) estimate one also needs the slice bounds (E1),(E2). See S149-01:35–65 and S152-01:95–146.
* For \(\mu=2^p<1\) and \(\lambda\in[\mu/2,2\mu]\), the two terms in \(e_ie_k Sg=-A_{q_iq_k}(\lambda^2g)+iA_{H_{ik}}(\lambda g)\) have different estimates. The quadratic amplitude bound in S149-02:2323–2349 and S152-01:1369–1378 includes a loss of \(\mu_0^{-1}\), so at \(\mu_0=\mu/2\) the slice bound for the first term is only \(O(\mu)\|g\|_2\). The pointwise bound is \(O(\mu^{7/2})\|g\|_2\). Interpolation gives \(\mu^{9/4}\|g\|_2\) in spacetime \(L^4\). The Hessian remainder uses the actual frame Hessian with (H4) on its own null face. Its radial integral is the transform of \(\lambda^3g(\lambda\omega)\). Radial Cauchy–Schwarz and Plancherel give a fourth-power bound of \(3\pi\mu\) times the fourth power of the radial \(L^2\) norm. Coarea and angular integration yield the same \(\mu^{9/4}\|g\|_2\) bound in S149-02:2424–2521 and following lines.
* For \(dSg\) the slice and pointwise bounds are \(\mu,\mu^{5/2}\) in units of \(\|g\|_2\). Their \(L^4\) and \(L^2_tL^7\) interpolants cost \(\mu^{7/4},\mu^{29/14}\). Division by \(\mu^2\) in passing to \(b_p=\|\lambda^2f_p\|_2\) gives exactly the three low-band powers \(-1/4,1/4,1/14\) in S152-01:1490–1562, 1655–1668. The high-band powers are \(-1/2,1/2\).
* S163-02:1489–1545 yields \(2^{-|p|/14}b_p\) in the mixed gradient norm. Its positive-frequency interpolation uses slice \(W^{1,4}\) control with powers \(4/7,3/7\). The null form has one derivative on the low band after writing it as a divergence plus frame terms at S163-02:1371–1439. All three sign ranges of \(p\le q\) at 1693–1703 give decay \(2^{-|p-q|/4}\). Summability at 1713–1770 uses \(\sum_p\psi_p^2\le1\). These arguments do not claim absolute convergence of the low position integral. For instance \(f(\xi)=|\xi|^{-3}\mathbf1_{0<|\xi|<1}\) has finite \(\|\lambda^2f\|_2\) and divergent absolute position integral, while the two differentiated moments in S153-01:214–233 converge.
* S163-02:2343–2397 identifies the products by local \(L^2\) Hessians before using the dual estimate. Testing the divergence relative to \(dV\) requires \(nv\), including the derivative of \(n\), at 1233–1235. The final change to the conjugate-linear dual is explicit at 2661–2689. The conclusion at 2692–2708 is for the componentwise scalar realization of (B9),(B10).

## Later caps and a second smallness test

Use the graph and the exact homogeneous evolution \(U(t,s)\) from S160-01:937–985 and 2472–2539. The comparison of coordinate and intrinsic graph norms permits dependence on the finite \(\|D_xg\|_{L^\infty_tL^3}\) for continuity and completion. The perturbation is estimated in the intrinsic norm. With \(A(s)h=(Ph,TPh)(s)\), S161-03:611–691 yields
\[
 \|(A(s)-U(s,0)A(0))h\|_{*,s}
 \le C_U\alpha\|\lambda h\|_2,\qquad
 \alpha=\sqrt2\,K_R\eta
\]
for the paired application by S179-03:1739–1769. Put \(B_s=A(0)^{-1}U(0,s)\). The two-sided evolution law makes \(B_s\) an isomorphism, so
\[
 \|A(s)B_s-I\|_{s\to s}\le C_U^2 C_I'\alpha,\qquad
 A(s)^{-1}=B_s\bigl(I+(A(s)B_s-I)\bigr)^{-1}.
\]
At threshold \(1/2\), the inverse norm is at most \(2C_I'C_U\). Strong continuity of \(A(s)\) suffices for strong continuity of the inverse on fixed inputs by the identity at S161-02:458–463. No norm continuity of the phase family is assumed.

For a forcing \(G\), the correct impulse is \(A(s)^{-1}(0,-n(s)G(s))\). In divergence form the jump in the normal momentum has precisely the density of \(G\). A position jump would instead produce a derivative of a delta. S161-03:169–197 bounds the integrated impulse by the multiplier and the factor \(\sqrt{2|I|}\). S161-03:1286–1331 requires the additional contraction
\[
 2\sqrt2\,C_U C_I'(1+C_S\|dn\|_{L^\infty_tL^3})\alpha\sqrt S\le\tfrac12 .
\]
The two inequalities must both be checked. On a shorter interval one may use S161-02:2215–2278 with the same phases and the inverse at the left endpoint. Local one-branch second derivatives at S161-03:1089–1223 use separate low moment and high graph estimates. This avoids treating a single spectral component as an element of the paired graph.

## Limits of this audit

This is a targeted check of the implications above. It does not certify the full initial parabolic and angular hierarchy, the initial Fourier integral operator bounds, all of the ordinary and sharp optical estimates, or the long separated-pair calculations in S136–S144. In particular an independent proof review still needs to track the estimates leading to S136-05:1863–1917, the weak transverse inputs of S135-02:1807–1889, and the quantitative passage from the actual prefix to the prepared domain at S147-04:6–191 and S147-07:280–469. The three replacements use previously stated mathematical lemmas and elementary operations. I did not validate every upstream mathlib signature.
