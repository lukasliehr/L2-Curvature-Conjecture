# The fixed cap and the exterior operator

The [replacements](../repairs/foundation-caps/apply.tsv) use original SPLIT-CLEAN coordinates. Two matching application fragments are [the S147 cut proof](../repairs/compact-supply/cut-proof.tex) and [the S147 estimate application](../repairs/compact-prefix/local-application.tex).

## Absorption and the sign of the wave coefficient

S131-01:591–657 applies the existing chart differentiation lemma of S147-01 at each finite order. On a smaller spacetime rectangle with compact closure the kernel derivatives are bounded uniformly on the fixed compact annulus, including within derivatives at time caps. Its chart lemma has no dependency on S131–133 or the physical weighted error theorem. The frequency convention is $e^{i\lambda u}$, so for $h=\lambda f$ one obtains
\[
 dSf=iA_{du}h,\qquad \Box Sf=iA_c h,\qquad
 d\Box Sf=iA_{dc}h-A_{c\,du}(\lambda h).
\]
The term quadratic in $\lambda$ in $\Box e^{i\lambda u}$ vanishes by the null condition. On the increasing phase $Tu=|\nabla u|=b^{-1}$ and $N=-b\nabla u$. S131-02:1372–1479 now invokes the normalized null Riccati identities directly. They give $c=\Box u=-b^{-1}\tau$ and $L(b^{-1}\tau)=-b^{-1}|\chi^{(L)}|^2$. Both identities extend to the caps by continuity. The auxiliary positive symbol called $c$ in S133-03 is $b^{-1}\tau$. Thus for the physical sign, $\chi_0 b^v\tau(b-1)^p=-\chi_0 b^{v+1}c(b-1)^p$. The minus sign occurs in both factors of the real pairing.

The support, area and energy inputs of S131-01:1182–1303 are supplied by the actual signed product. With $dV_0=dt\,d\mu_t$, spatial coarea uses $b\,dv\,dA_t$ slice by slice. There is no lapse $n$ in this measure. The angular Plancherel reduction has factor $2\pi|B_\nu|$ on the squared norm. Since $|B_\nu|=\pi\delta^2$, $b\le5/4$ and $\lambda\le2\Lambda$, the constant remains $C_{\rm co}=2\pi\sqrt{5/2}$ in front of $\Lambda\delta$. Both estimates apply at fixed times, including the endpoints, or in the full time integral as appropriate.

In the notation of S131-01:1475–1625 set $\gamma=\|h\|_2$, $X=\|A_ch\|_{L^2(dV_0)}$, $V=\sup_t\|A_{du}h(t)\|_2$, $U=\sup_t\|\varpi A_1h(t)\|_2$, $R=C_{\rm co}C_\Delta$. The coarea estimate gives finite $X$ before any subtraction. The first energy on the smooth tests applies to $\phi=S(\lambda^{-1}h)$ and gives $V\le C_W(C_I\gamma+X)$. Approximating in the open cap sector loses no $L^2$ data because both radial boundaries and the angular boundary have zero measure. At each fixed slice Fatou uses pointwise convergence from $|du|_{\rm obs}=\sqrt2/b$ and the $L^1$ convergence of the approximants. The source norm converges by coarea on the fixed annulus. This proves the energy bound on all cap inputs.

Since $\varpi=1$ on $\operatorname{supp}\chi$, freezing $b^{-1}$ in the evaluation on $T$ and $c$ on the support of $\chi$ gives
\[
 U\le (5/4)M_\varpi(V+R\eta\gamma),\qquad
 X\le M_\chi C_c\eta U+(M_\chi R+C_E)\eta\gamma .
\]
The differences use the target sections and faces. Their two small factors multiply to $\Lambda\delta^2=c_*^2\le1$. The time integral of the frozen principal term costs $\sqrt S\le1$. The coefficient of $X$ after substitution is exactly $(5/4)M_\chi M_\varpi C_c C_W\eta$, at most $1/2$ by field (5). This gives the original constants $C_X,C_V,C_U$. Large annuli and zero mass require no extra threshold. The Lipschitz bound in S131-01:1628–1672 uses $p(\kappa/2)^{p-1}\le(2/\kappa)\kappa^p$ for $p\ge1$, with zero derivative for $p=0$. Thus the weighted remainder has the claimed gain and the same cap proof covers all finitely many $v+1$. For a Borel weight in $[0,1]$, $\|\eta_\nu h\|_2\le\gamma_\nu(h)$.

## The spatial exterior proof

The new lemma `st:foundation-caps:coordinate-decay` performs four integrations in a single coordinate. For the phase difference $\Psi$ in `st:x3-133:spatial-exterior` let $l=|\xi'-\xi|$. For each spatial partial of order one through five its phase perturbation is the difference of the homogeneous extensions $|\xi|\partial_x^\gamma\rho(x,\hat\xi)$. Bounding the radial and tangential differential gives Lipschitz constant $\delta_*$. A segment crossing zero is covered by the sum of the two radii, equal to its length. At $l\ge1$ a coordinate $i$ with $|\xi'_i-\xi_i|\ge l/\sqrt3$ then satisfies
\[
 |\partial_i\Psi|\ge(1/\sqrt3-\delta_*)l\ge l/4,\qquad
 |\partial_i^j\Psi|\le2l\quad(1\le j\le5)
\]
for the original $\delta_*=1/(4\sqrt3)$. This coordinate is chosen once per spectral pair. No measurable choice is required, since the kernel is defined by the original integral.

The derivative recursion for the reciprocal costs $C/l$ at each order through four. For the amplitude product $\overline{a(\cdot,\hat\xi)}a(\cdot,\widehat{\xi'})$, the $j$th directional derivative has $L^1$ norm at most $2^j A^2$. Each integration step verifies all three integrability premises of the pinned whole-space formula for $f=e^{i\Psi}$, $g=qB_a$. In particular $(\partial_i f)g=fB_a$ and $f\partial_i g=-fB_{a+1}$, while $fg$ is integrable since $q$ is bounded. The case $l<1$ uses the direct $L^1$ bound. This gives
\[
 |K(\xi,\xi')|\le CA^2(1+|\xi'-\xi|)^{-4}.
\]
The quadratic form is justified first by $A^2\|h\|_1^2$ on the absolute triple integral. The row and column integrals of the resulting majorant are bounded independently of the spectral annulus, since $4>3$. The elementary inequality $2|h(\xi)h(\xi')|\le |h(\xi)|^2+|h(\xi')|^2$ then gives the uniform bound. This proof requires no smoothness estimates on angular derivatives of the amplitude.

At S133-02:2495–2723 the parameters are the same $(K_e,R_0,R_1,B_q)$ for the scalar and vector estimates, fixed before the prefix and power. The envelope gives $E_R\le K_e\eta$ and $R\ge1/2$, so the sum of the two phase derivative bounds is at most $2^{13/2}K_e^2\eta$. The transition is zero through $R_1$ and one from $2R_1$, preserving the phase on $\operatorname{supp}(1-\chi_0)$. Thus the choice
\[
 \eta_{\rm op}=\min\left(\kappa,\frac{\delta_*}{2^{13/2}K_e^2 C_\zeta}\right)
\]
still suffices. The geometric phase threshold is separate. S147-05 obtains its order-six mixed jets from S094. The exterior start there is dyadic, so a smaller dyadic $D$ has $2D\le R_{\rm ext}\le R_0$ and its shell can be assigned zero in the exterior chart.

For $G=(g_{ij})$ the frame matrix is $G^{-1/2}$. With momentum column $p_x$, the coordinate vector is $-bG^{-1}p_x$ and its components are $-bG^{-1/2}p_x$. This agrees with S147-05, where the symbol $G$ denotes the inverse matrix. The frame is distinct from the adapted Coulomb frame. The eigenvalues of the metric lie in $[K_e^{-1},K_e]$ by the two matrix bounds. On that compact matrix interval the derivatives through order four of $G\mapsto(\det G)^{1/4}$ are bounded. The ordered derivative formula bounds all resulting spatial derivatives using the same fixed $K_e$.

For scalar and vector components the shell majorant is $C'\kappa^p\sum_R R^{-3/2}E_R\mathbf1_{\{R\le |x|<2R\}}$. The differentiated powers cost at most a fixed multiple of $\kappa^p$ because $p^4 2^{-p}$ is uniformly bounded, including the separate constant polynomial. Disjoint shells give an $L^2(dx)$ norm at most $C'\kappa^p\sqrt{32\pi/3}K_e\eta$. Summing at most three squared component estimates costs at most $\sqrt3$. The common exterior operator constant may therefore be fixed for both ranks at once. Squaring the half-density recovers $\sqrt{\det G}$ and hence the actual $d\mu_t$ norm. Uniform convergence in the $C([0,S];L^2(dx))$ norm for annular truncations, followed by the continuous-slices representative lemma and Tonelli, gives a single joint Borel representative, all actual time slices, and the $dV_0$ bound at cost $\sqrt S\le1$.

## Local source and pruning

The retained mixed source estimate in S133-03 follows from $V_2(Lg)$ already proved in `st:fd133-2:first-derivatives`. Specifically
\[
 \|nLg\|_{L^2(H)}\le \sqrt S\,V_2(Lg),\qquad
 \|nLg\|_{L^2_yL^1_t}\le\sqrt{KS}\,\|nLg\|_{L^2(H)}.
\]
Only the original density $J\ge1/K$ and $n\le1$ are used. The polynomial identity is unchanged, and the angular and normal derivatives of the cut scalar and both actual endpoint bounds remain. The compact record needs these two norms of $nLg$. Its full spatial derivative of $Lf$ is supplied independently by S140. The four source norms of the incoming transverse construction in S180 refer to a different datum. Thus the two mixed estimates for $d_P(nLg)$ and the corresponding auxiliary product calculations were dropped from the active proof.

The selected buffer in S146–147 uses its global Cartesian alternative. In the temporary merged graph there is no remaining dependency on the older angular-derivative exterior theorem, the flat resolvent, the flat multiplier, or the discarded S131 affine transport proof. The active sign assertions now use the null Riccati result. The revised headings describe the spatial coarea, exterior operator and localized source that remain.

I inspected the July pin’s directional integration formula in Mathlib/Analysis/Calculus/LineDeriv/IntegrationByParts.lean:226 and the majorant in Mathlib/Analysis/SpecialFunctions/JapaneseBracket.lean:137. I also found that S133-02:423–428 used the two ordinary measurable-set indicator theorems under a null-measurability assumption. Mathlib/MeasureTheory/Function/LpSeminorm/Indicator.lean:104,139 requires measurable sets in both. The replacement takes an almost-everywhere equal measurable superset and transfers the norm and membership, preserving the original statement.

This was a mathematical check of the displayed estimates and their input delivery, using the cited upstream geometry and first energy results. The temporary merged active graph sorted and the edits were disjoint from previous spans. No formal verification was run.
