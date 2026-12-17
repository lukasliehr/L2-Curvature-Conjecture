# The compact first flux

**Earlier review.** This note describes the argument at that stage of revision. See the [revision guide](NOTES.md) and [current proof](ANGULAR.md) for subsequent changes.

The [replacements](../repairs/compact-flux/apply.tsv) specialize the first flux to the original two smooth factors. They supersede the discussion of the high-pair flux in the earlier prefix audit. All coordinates refer to the original SPLIT-CLEAN text.

## What the proof uses

The ordered identity of S144-03, `st:fd144-2:compact`, is applied with $F=f_{p,\omega}$ and $F'=f_{p,\omega'}$, where $f_p=\chi_0\tau(b-1)^p$, $(b-1)^0=1$, $e_p=\eta\kappa^p$. Its time row in `st:fd144-2:paired-flux` takes only $t=0,S$. The paired comparison `st:p1-first:full` keeps $-\mathfrak S B_S+\mathfrak S B_0$. Neither row uses a flux of the high passes or a partial sum of bands.

The data in S136-03:466–524 now use the fixed-cap input at $\mathcal Q=\{0\}$, the chord bounds, the two margins and
\[
 \|\nabla f_p\|_{L^2(P)}\le K e_p,\qquad
 \|\Theta\|_{L^2(P)}+\|\nabla_NN\|_{L^2(P)}\le K\eta
\]
on every actual section. The derivative in the first estimate is the full spatial derivative, including its normal component. The tensor $\Theta$ is the tangential derivative of $N$ extended by projection in both slots. S136-05:2653–2754 supplies these with $K=\max(1,C_{\rm sec},K_f)$ from fields (3),(4) and $K_{\rm ten}=\max(K_{\rm split},K_f)\le K_{\rm ch}$ for the tensor split. These constants precede the prefix, length, power and cap pair. No optical inverse or comparison at spatial infinity is needed for this slice calculation.

## Signs and actual endpoints

For $s=g_t(N,N')$, $W=N+N'$, $\vartheta=|\nu-\nu'|$ and $r=\sqrt\Lambda\vartheta\ge r_*\ge1$, the opposite angles satisfy $|\omega-\omega'|\ge\vartheta-2\delta\ge\vartheta/2$. Consequently $1-s\ge\vartheta^2/(8K_{\rm ch}^2)$ and $1+s\ge1$. With $\Phi=\lambda u_\omega-\lambda'u_{\omega'}$,
\[
 W\Phi=-(1+s)(\lambda/b-\lambda'/b'),\qquad
 m_t=\frac{i(\lambda/b-\lambda'/b')}{2\lambda\lambda'(1-s)} .
\]
S136-02 `st:aggregation:first-flux` applies at each time on the boundaryless slice because both factors have compact support in the same fixed spatial labels. This gives
\[
 \mathcal F_t=\int e^{i\Phi}m_tF\overline{F'}h\overline{h'}
 =\frac12\int e^{i\Phi}
   \operatorname{div}_{\Sigma_t}
   \left(\frac{F\overline{F'}W}{\lambda\lambda'(1-s^2)}\right)
   h\overline{h'} .
\]
Both integrals use $d\mu_t\,d\xi\,d\xi'$. Each amplitude and each differentiated term is bounded on the compact support times the closed frequency sets at fixed data. The spectral factors are $L^1$ by finite measure. This justifies Fubini, also for termwise integration against the coefficient series. The qualitative compact bound never enters the uniform estimate.

The averaged current has time density $n\,dt(J)=e^{i\Phi}m_tF\overline{F'}$. The compact slab divergence theorem gives the upper value minus the lower, with zero at equal endpoints. Reversing the spectral variables conjugates the first integral. Indeed, writing $q=s-1$, the coefficient from the two negative entries is
\[
 \tfrac12\left(-\frac{i}{b\lambda' q}+\frac{i}{b'\lambda q}\right)=m_t .
\]
Thus $\mathfrak S B_t=-2\operatorname{Re}\mathcal F_t$ in S144, and the actual contribution to the signed sum is exactly
\[
 -\mathfrak S B_S+\mathfrak S B_0
    =2\operatorname{Re}(\mathcal F_S-\mathcal F_0).
\]
The two time slices remain distinct. The half in the mean coefficient and the two in the real sum both matter.

## Quantitative estimate

The shortened `st:aggregation:fixed-boundary:series` (S136-03:250–354) uses `st:a17-oriented-gram:coefficients` of S143 with $K=A=K_{\rm ch}$, $d_{\rm w}=4$, $B_*=2K_{\rm ch}$ and the original $r_*$. The domain margin gives
\[
 12K_{\rm ch}c_*/r_*
 \le6(2\max(1,A_{\rm domain},K_{\rm ch}))c_*/r_*
 \le(100K_{\rm ch}^3)^{-1}.
\]
It is this margin that licenses S143. The separate bound $c_*\le(128K_{\rm ch}^2)^{-1}$ still gives elementary chord separation. With $H=1-s^2$, $Y=N'-sN$, $Y'=N-sN'$ and either $Z=Y,Y'$, the four monomial choices are

| Coefficient | $(a_0,b_0,m,j)$ | Extracted power |
|---|---|---|
| $H^{-1}$ | $(0,1,0,0)$ | $\vartheta^{-2}$ |
| $W/H$ | $(0,1,0,1)$ | $\vartheta^{-2}$ |
| $sZ\otimes Z/H^2$ | $(0,2,2,1)$ | $\vartheta^{-2}$ |
| $s(1+s)Z/H^2$ | $(0,2,1,2)$ | $\vartheta^{-3}$ |

The specialized sum uses $\rho=2K_{\rm ch}c_*$. The full scalar cap with $k$ slots costs $C e_p\rho^k$ because $(1+k)(K_{\rm ten}c_*)^k\le\rho^k$. For a component of $\nabla F,\Theta F$ or $(\nabla_NN)F$, the section bound is $K(1+C_*)e_p$ since $\eta\le1$. Cap coarea therefore costs $C e_p\Lambda\delta\rho^k$. Every divergence term has exactly one such factor. The coefficient tensor contracts the two cap tensors at once by Cauchy–Schwarz in the entire array, with no factor exponential in rank. Taking a spatial supremum separately for each coordinate of a high-rank array would not give this conclusion.

The radial inputs $h/\lambda,h'/\lambda'$ each cost at most $2/\Lambda$. Summing the coefficient bounds gives the exact scale
\[
 \Lambda^{-2}(\Lambda\delta)(\vartheta^{-2}+\vartheta^{-3})
 = c_*(\Lambda^{-1/2}r^{-2}+r^{-3}).
\]
For the prepared test $h_0$, $\|\eta_\nu h_0\|_2^2\le\int\eta_\nu |h_0|^2=\gamma_\nu(h_0)^2$, including zero mass. The bound at either time is $C_{\rm face}e_p^2(\Lambda^{-1/2}r^{-2}+r^{-3})\gamma_\nu\gamma_{\nu'}$.

As a separate check on the summation, $r\le2\sqrt\Lambda$ gives $\Lambda^{-1/2}r^{-2}+r^{-3}\le3r^{-3}$. The shell $2^\ell\le r<2^{\ell+1}$ contains at most $4C_L4^\ell$ partners, so the kernel has row sum at most $24 C_L$. Applying $2\gamma_\nu\gamma_{\nu'}\le\gamma_\nu^2+\gamma_{\nu'}^2$ to the two endpoints over unordered pairs costs at most $48 C_L C_{\rm face}e_p^2\sum_\nu\gamma_\nu^2$. The sum of squares is $\|h_0\|_2^2$ on the tested cell. This estimates the endpoint contribution only. The other signed terms retain their own summation arguments.

## Removal checks

I checked the S136 and S147 statements, the first adjoint, and the S180 and S208 uses of the prepared records. S180 and S208 keep the two original weighted cap masses and first fluxes in both orders. They do not use the auxiliary high pair. In particular S147-04:468–479 and S147-07:251–272 now retain the individual scalar estimates, exterior bound and full first flux. The old $Q_k f_p$ gradient claim and its weak-slice proof in S136-05:2590–2652 no longer have an application here. The other moving-heat and ray estimates were left for their separate consumers.

The S147-06:413–564 high-band reconstruction lemma had no consumers outside its own domain proof. Removing that lemma and its three references also disconnects S136-04 `st:aggregation:physical-annulus:high`. The weak slice-product extension drops out after removing the now unused sentence in the background remark. The changes preserve the earlier corrected complex integral wording at S136-03:783–784. No earlier manifest was changed.

On temporary copies, the edited TeX environments balance, the spans are disjoint, and the active graph sorts with no path from the general coefficient theorem back to the first-flux series or signed domain. No removed label remains referenced. I also checked 11,664 rational combinations of endpoint coefficients, rank factors and frequency scalings, including equal frequencies and the two edges of the lapse range. The mathematical argument above uses the stated upstream cap, coarea and coefficient theorems. No formal verification was run.
