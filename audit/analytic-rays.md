# Physical caps on the centre and opposite rays

**Earlier review.** This note describes the argument at that stage of revision. See the [revision guide](NOTES.md) and [current proof](ANGULAR.md) for subsequent changes.

The [replacements](../repairs/analytic-rays/apply.tsv) use the original SPLIT-CLEAN line numbers before the end marker. The two main changes are a direct estimate of the full centre derivative from the static bulk bound, and a single comparison lemma at the scale actually used by S144. Both are uniform in the length $0<S\le1$. This pass found avoidable growth and extra hypotheses, with no counterexample to the original centre or changed-ray inequalities on the supplied data.

## From localized energy to a tensor bound

- S131-01:1182–1318,1545–1625 and 1675–1827. The actual input at S147-05 (absorption), S136-05 (physical caps), S142-01:900–940 and S144-02:128–150 supplies direct differences of $b^{-1},c$ on the target sections and faces. It is enough to restrict to the supports of $\chi,\varpi$. I removed the optional derivative alternatives and the unused local freezing lemma at S131-01:1031–1157. This specializes the intermediate absorption proposition to the route actually fed by the prefix.
- The unweighted cap starts with $X=\|A_c h\|_{L^2(dV_0)}<\infty$ by cap coarea, even at very large $\Lambda$. With $V=\sup_t\|A_{du}h(t)\|_2$ and $U=\sup_t\|\varpi A_1h(t)\|_2$, the two exact scalar identities in the absorption proof give $V\le C_W(C_I\|h\|+X)$, $U\le(5/4)M_\varpi(V+C_{\rm co}C_\Delta\eta\|h\|)$. The localized error costs $\Lambda\delta^2=c_*^2\le1$. Only the exterior contribution uses the fixed exterior operator threshold. The coefficient of $X$ on substitution is at most $(5/4)M_\varpi M_\chi C_c C_W\eta\le1/2$ by field (5). Thus the absorption is licensed independently of frequency. The stronger aperture restriction in field (3) is harmless and remains compatible with the supplied systems.
- For all $p\ge0$, $|b-1|\le\kappa/2$ gives the weight derivative bound $p(\kappa/2)^{p-1}\le(2/\kappa)\kappa^p$ when $p\ge1$. At $p=0$ the derivative of the zeroth power vanishes even at $b=1$. The physical power $a\in[-4,3]$ uses $q=a+1\in[-3,4]$ since $\tau=-bc$. At every fixed time the observer covector evaluated on $T$ yields $A_{b^{-1}}$, and $\|\eta_\mu h\|_2\le\gamma_\mu(h)$ holds without dividing by the cap mass.
- S132-01:681–981. The new lemma `st:analytic-rays:level-box` handles joint continuity of the inverse with time and angle parameters by a one-dimensional slope estimate. The spatial inverse theorem only needs $C^1$ in the slice. The determinant identity is $|\det D\Psi|\sqrt{\det g_x}=b\sqrt{\det\gamma}$. The countable chart proof keeps all section integrals Borel and gives completion independence almost everywhere. In this statement $dV$ means $dt\,d\mu_t$. In the physical ray theorems the additional lapse gives $nbJ_\mu\,dt\,dz_\mu$. The own-face measure is always $dt\,dA_t$. Applying a smooth-only coarea result directly to this $C^1$ statement would lose a hypothesis.
- S136-03:1780–1946. The separated multiplier lemma now works for a bounded tensor as well as a scalar. Induct on the rank with one final slot. The separated term multiplies the preceding constant by $Kc_*$ exactly, with no dimension factor. The remainder is bounded by $C_1W_{k+1} E_G\gamma\eta\Lambda\delta^2$, $W_k=(Kc_*)^k$. This gives the induction constant $C_0+kC_1$ after factoring out $W_k E_G\gamma$ and works separately in bulk and on the actual initial slice.

## The centre and the change of chart

The essential input at S136-03:2040–2110 is
\[
 a_\nu=-\bar\kappa_\nu^\sharp-d_\nu N_\nu,\qquad
 \|\mathcal B_\nu\|_{L^\infty_{z_\nu}L^2_t}\le3K\eta .
\]
This follows from the ray bounds for $\chi,d$ and the heat record for $\bar\kappa$. A time $L^1$ bound alone does not give this step. The new propagation clause therefore specifies the heat record and a finite bulk norm. Both are available in `st:a17-physical-ray:full` (S136-03:2389–2475). The linear source lemma needs no heat assumption because its estimate is immediate if its right side is infinite.

For a complex rank-$k$ tensor $H$, the sum of the $k$ actions has operator norm at most $k|\mathcal B_\nu|$. Time Cauchy–Schwarz and the lower density bound $1/(4K)$ give
\[
 \|\mathcal B_\nu^{[k]}H\|_{L^2_zL^1_t}
 \le6k K^{3/2}\eta\|H\|_{L^2(dV)}.
\]
Use the static bulk estimate on the right, then integrate the derivative of the regularized length along the ray. This first controls the bare cap, then the weighted source, then the weighted cap. The only occurrence of the strong bare norm in the weighted source is linear with factor $Ce$. In particular the $|D|^2$ piece uses $\Lambda^{3/2}\delta^3=c_*^3$, with one $\delta$ from Cauchy–Schwarz in angle and two from the volume $L^4$ input. It never uses an opposite-face trace of $D$. Both the full centre derivative and the residual source now have $L^2_zL^1_t$ bound $C(1+k)^2 W_k E_G\gamma$. This removes the exponential dependence in the base and imposes no smallness on $k\eta$.

At S136-04:1370–1599 the exceptional slot $J_i$ contains $X\cdot N_\nu$ and vanishes identically in the centre chart. First obtain qualitative finiteness there from the other slots and the fixed-band bounds. At arbitrary angles pair this slot against the centre strong norm, using only the preceding rank's bulk coarea estimate. This avoids induction on the strong norms and licenses taking the finite supremum $S_k$ before absorption. At rank zero all slot sums are empty.

For a heat symbol put $a=\sqrt\Lambda s_G$ and $B_k=W_ke\gamma$. The own-cap inequality gives $S_k\le C(1+k)B_k(a+\sqrt{m_Ga})$. On the whole sphere $R_f\le2\sqrt\Lambda$, so $R_f^2s_G\le2R_f a$. Substitution gives
\[
 \mathcal R_\alpha(H_k)\le C(1+k)B_k(R_f a+\sqrt{R_f m_Ga})
\]
even at zero mass. This covers both $s_G=2^{-l},m_G=1$ and $s_G=1,m_G=2^M$. The own low gradient costs at most $(\sqrt2+2^{1/4})2^M$ before absorbing the numerical factor. For the unfiltered scalar the transverse phase expansion at S136-04:1602–1632 uses power $a-1$ and rank $k+1$ only in the static bound. The ratio of successive degree factors is at most $4K$. Pairing the full centre derivative against the centre strong norm handles its contribution to the transverse squared trace. The other $k$ slots cost $kB_k$, absorbed by $(1+k)^2B_k$. Thus full, face and change theorems all admit base equal to their own comparison. The common degree-four convention in the later summations remains valid.

## Matching S142 to S144

The heat budget now uses the [revised S134 input](../repairs/analytic-heat/physical-gradient.tex). At exponent zero the section terms cost at most $2Ke$, the mixed gradient at most $Ke$, and the source at most $Ke$. S136-04:6–49 applies the moving theorem at $4K$. In S142-01:1932–2128 this becomes $4K_{\rm ray}$ for the moving theorem while the cap records themselves stay at $K_{\rm ray}$. Only the exponent-zero input is filtered. The lapse powers are multiplied afterwards. Reusing the common area form and the S136 versions on each cut removes separate proofs for arbitrary weighted moving inputs and arbitrary functional calculus profiles. The support argument keeps all six derivative classes zero off the same level interval, including at the time caps.

The new `st:analytic-rays:pair-scale` replaces S142-01:2130–2383 and feeds S144-02:207–245. At the centre, $a_J\le\sqrt2$ for every $J\ge\lfloor j/2\rfloor$. The low scalar bulk estimate follows immediately from the centre strong estimate by the density comparison. The earlier separate scalar tail theorem and numerical product lemma were used only to reach this conclusion. Their broader statements are omitted. The actual spectral data include all four radial powers, bounded by four, and all seven lapse powers on either cap. The Borel version transfer uses the absolute coarea majorant for the difference in bulk and on each fixed slice. Bulk equality implies equality on almost every time line separately for each chosen chart.

For $M=\lfloor\log_2(\sqrt\Lambda r)\rfloor$, $r\ge1$, the sharp floor test is $1\le r a_M<2$. The farthest point on the opposite cap has $R_f\le r+c_*\le2r$, so $2^M>\sqrt\Lambda R_f/4$. The gradient estimate is valid there at loss at most $4+2=6$. The own cap has $R_f=1$. I also checked 205,740 numerical combinations of dyadic indices through $j=80$, half-integer powers of two for $r$ and values just to either side, five radii and centre or extreme test distances. These included the analytic endpoint $c_*=1$ before the stricter pair margins. The minimum sampled ratio $2^M/(\sqrt\Lambda R_f)$ exceeded $0.2928$. The uniform $1/4$ bound follows from the inequalities above.

I applied the manifest to temporary copies with the other replacements. The edited spans do not overlap, all six removed labels are unreferenced, both new lemmas lie on the main route, and the active dependency graph sorts. This is a hand audit of these estimates, assuming the upstream moving heat theorem and geometric and first-energy inputs as stated. It does not certify their full proofs or constitute formal verification.
