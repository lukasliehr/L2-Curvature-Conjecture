# Frames, mixed acceleration and the signed curvature trace

**Earlier review.** This note describes the argument at that stage of revision. See the [revision guide](NOTES.md) and [current proof](ANGULAR.md) for subsequent changes.

The [frame replacements](../repairs/closure-frame/apply.tsv) use original SPLIT-CLEAN coordinates. The results used by the sharp and angular estimates keep their hypotheses and outputs. The principal simplifications are direct integration of two frame equations, a first-derivative proof of the planar product inequality, one set of signed curvature contractions and a shorter proof of the negative half-order time trace.

## The exact frame estimates

S096-01:1082–1143 gives $K=n\chi$, $\Lambda^{-1}I\le\gamma\le\Lambda I$, $n\le\Lambda$, $Q(\chi)\le h\le1$ and the ordinary bulk and initial bounds at $K_0\eta$. The estimates below only use these bounds, including the initial coordinate derivative and connection. The notation $D_t$ means the projected derivative along the chart velocity $nL$.

1. For $U=\sigma u_\sigma$ both signs satisfy $TU=-b^{-1}$. On the interior use the increasing phase $u=-U$, whose spatial unit direction is $V=b\nabla U$. The transported fields satisfy $[nL,Z_i]=0$. Projection of $D_{Z_i}(nL)$ gives $D_t Z_i=K^\sharp Z_i$ and hence $\partial_t\gamma_{ij}=2K_{ij}$. The frame coefficient matrix solves $\partial_t M=-\gamma^{-1}KM$. The smooth parameter result `st:fm043-1:parameter-ode` applies directly to each column, including the endpoint derivatives. The Gram and orientation arguments in S096-01:1205–1222 give the prescribed oriented pair. Continuity of each ray integral upgrades $Q(\chi)$ to the pointwise bound needed for $\int_0^s|K|\,dt\le\Lambda\sqrt s\,h$. Only the metric, density and coordinate frame deviations cost $C(h+\eta)$.
2. S096-01:435–478 gives both the time commutator on a covector and the variation formula
   \[
   \partial_t\Gamma^c_{ab}
   =\gamma^{cd}(\nabla_a K_{bd}+\nabla_b K_{ad}-\nabla_d K_{ab}).
   \]
   In fixed coordinates this derivative is bounded by $C(\Lambda)|\nabla K|$. Integrate it before using metric compatibility to estimate $\partial_y\gamma$. The initial Christoffel symbols cost $C(\Lambda)|\partial_y\gamma(0)|$ and $\|\nabla K\|_2\le\Lambda\|\nabla\chi\|_2+K_0\eta\|\chi\|_2$. Thus the $L^2_yL^\infty_t$ coordinate bounds cost $C\eta$, uniformly in the length. There is no factor $1/\sqrt s$.
3. At S096-01:1224–1324 the new `st:closure-frame:curl` combines the first two ordinary rows of S109-03 with $d_Pn/n=\kappa-\bar\kappa$. For $U_1=\mathfrak T\zeta$ define $V_1=\mathfrak T(K\cdot\zeta+(\operatorname{tr}K)\bar\kappa)$. The sign is $\operatorname{curl}K=D_tU_1+V_1$. Evaluate the commutator on the time-dependent coordinate vector $Z_i$ and the parallel vector $e_b$. The term $-\nabla_{K^\sharp Z_i}e_a^\flat$ cancels the derivative of $Z_i$. Consequently
   \[
   \partial_t\big((\nabla_{Z_i}e_a^\flat)(e_b)-U_1(Z_i,e_a,e_b)\big)
     =V_1(Z_i,e_a,e_b)-U_1(K^\sharp Z_i,e_a,e_b).
   \]
   Its absolute value is bounded by $C(\Lambda)|K|(|\zeta|+|\bar\kappa|)$. The supplied magnitude estimates give $L^2_y,L^4_y$ bounds of order $\eta$ on both time maxima. Converting the initial area norm to $dy$ costs at most $\Lambda^{1/p}$ for $p=2,4$. Thus both mixed covariant derivative bounds and the connection one-form are $O(\eta)$. Neither a time primitive for the curl nor a Grönwall argument is needed.

## Products and acceleration

S096-01:1448–1562 needs a time $L^2$ product estimate with one $L^\infty_tL^4_y$ factor and the other in $L^2_tH^1_y$, summed over both orders. For compact smooth real $u$ the Fourier weight $a^2=1+4\pi^2|\xi|^2$ gives the exact identity
\[
 \|u\|_{H^{1/2}}^2=\|u\|_{H^{-1/2}}^2+
                        \sum_{i=1}^2\|\partial_i u\|_{H^{-1/2}}^2.
\]
Use S025-01 `st:sharp:sobolev` at $s=1/2$ on the right, with $L^{4/3}$ products. The derivative rule then needs only $1/2+1/4=3/4$. Smooth approximation in $H^1$ gives $L^4$ convergence, and the product converges in $L^2$ and is Cauchy in $H^{1/2}$. The slice and Bochner step is unchanged. The separate block sum follows from Cauchy–Schwarz with $\sum 2^{-j}=2$. This removes the separate compact multiplier and dyadic support proof.

S096-01:1565–1749 uses the convention $\mathbf R_{XYZW}=g_4(R(X,Y)W,Z)$. The contraction is
$\mathbf R_{ALJB}=-\mathbf R_{BJAL}=-\rho\delta_{AJ}-\varsigma\epsilon_{AJ}$.
For $F=\bar\kappa$ and parallel $X,Y$, $D_LT=-F^\sharp-dV$, $D_LY=-F(Y)L$, $[X,L]=\chi^\sharp X-v(X)L$. The along-map curvature identity in the face chart suffices for $R(X,L)T$ and avoids constructing an extra ambient orthonormal pair. The two coefficient terms are $\kappa(X)F(Y)-v(X)F(Y)=F(X)F(Y)$. The normal part of $D_XY$ contributes $-d\theta(X,Y)$.

For the potential, $-n\alpha=D_t\chi+n(\chi^2+d\chi)$, while $\mathcal C(r,z)=-rI-z\epsilon$ is constant in the oriented parallel frame. Substituting $(n\rho,n\varsigma)=\partial_tW+\mathcal E$ gives $P=k_P+\chi/2-\mathcal C(W)/2$ and $\nabla(nF)=D_tP+G$. The spatial derivative of $\int n|F|^2dt$ uses $H=G-d_Pn\otimes F/2$. This explains the half coefficient in the forcing bound and avoids differentiating $n$ in time.

The [revised S112 application](../repairs/closure-sharp/mixed-ray.tex) uses `st:fd096-1:acceleration-potential`, `st:fd096-1:acceleration-energy` and `st:fd096-1:acceleration-forcing` directly. The broad row already supplies finite $Q(F)\le h$. The cap norms, lapse gradient and Hessian, $W$ energy and $\mathcal E$ norm give $E_0(P_e)+\|H_e\|_{L^2_tH^{1/2}_y}\le C\eta$. The new S112 ray estimate uses only this input, its block sum and the original finite ray norm. Thus the general truncation argument S096-01:2020–2284 drops out of the selected proof. The claim made here is for the prescribed broad inputs.

## Curvature conventions and traces

- S098-01:519–741 and S098-02:508–699 use the same increasing normalization $u=-U$. Under $V\mapsto -V$ the projector and connection stay fixed, the area form changes sign, the two scalar curvature components stay fixed, and $\beta,\underline\beta$ interchange with negative signs. The complementary curvature equation of S098-01:971 now follows from the fourth outgoing row of the signed theorem. That theorem depends on the independent null-slot calculation S098-02:176–505, so no reference cycle is introduced.
- I tested the algebra independently with the ten coordinate directions of $(\alpha,\beta,\rho,\varsigma,\underline\beta,\underline\alpha)$, using two coordinates for each symmetric trace-free matrix. I formed the curvature array by the two antisymmetries, pair exchange and the screen identities. I checked the vacuum traces, algebraic Bianchi and the acceleration contraction. For each of the ten arrays I inserted the thirteen coordinate directions of $(\chi,\underline\chi,\kappa,d,z,\eta_{\rm pair})$ in the slot derivatives of S098-02:183–191 and compared the resulting coefficients with S098-02:447–464. The $\beta$ row was restricted to $\eta_{\rm pair}=0$, as required. For each angular direction $W=e_1,e_2$ I also used $\dot L=W$, $\dot B=-W$, $\dot e_A=-W_A V$. All comparisons agreed, including the $\varsigma$ sign in the angular variation. This finite arithmetic test checks the slot algebra. It does not derive the differential Bianchi identity.
- In `st:closure-frame:cut` (S098-02:1267–1424) the same metric pairing proves the Gauss, normal curl and two Codazzi contractions. The normal pair has $g_4(L,B)=-2$. The alternating derivative contributes $2\operatorname{curl}\kappa$ and the quadratic $\kappa(X)\kappa(Y)$ terms cancel. The two signed Codazzi contractions are $-\beta$ and $+\underline\beta$. The surface convention is $\partial_1\Gamma_2-\partial_2\Gamma_1=-J\mathcal K$ for a positive chart. I fixed the broken row separator at S098-02:807.
- S098-02:1512–1708 now identifies the curve $g(t)=r(0)+\int_0^t f$ in $H^{-1}$ by testing against each spatial test separately. The time representative theorem is needed only in finite dimension. For a bounded symmetric frequency set $D$, apply the Hilbert primitive identity to $P_D g$ in $H^{-1/2}$. The derivative of its squared norm is bounded by $2\|P_D f\|_{H^{-1}}\|P_D R\|_2$. No cutoff-dependent factor enters this bound. Applying it on annuli gives uniform convergence including both time caps. The use of $r(0)$ avoids any inverse power of the slab length.

## Downstream checks and scope

S110 uses the outgoing Codazzi row on the initial section. S111 uses the deviation bound $C(h+\eta)$ and the stronger $C\eta$ bounds for the coordinate metric derivative and rotation. In S112 the cap rotation half norm implies both cap $L^2,L^4$ bounds. The plane estimates give the same four inputs used by the transported curvature trace. In S152-02 the change from $d\nu_H=nJ\,dt\,dy$ costs at most $\sqrt{2D}$ in bulk $L^2$, and $D_t=n\nabla_L^P$ costs at most one. The cap frame uses $dy$ for the matrix and $dA_0$ for the covariant derivative. These conversions hold for both signs at the fixed bounds.

I kept the full six-component weak trace in S098-02:2571–2680. S109 and S112 use its Gauss bounds, while S115-04 also needs $\rho,\varsigma,\beta_e,\underline\beta_e$ in $H^{-1/2}_y$. The error estimate uses $L^\infty_tL^4_y$ for the coefficients times $L^2_tL^2_y$ curvature in $L^2_tL^{4/3}_y$. The reciprocal-density multiplier uses $\|\partial_yJ\|_2$ on each cut. The initial density estimate at $M=2K$ uses both initial and uniform derivative rows.

This was a hand audit of these applications with their upstream trace and Sobolev estimates taken as stated. I checked the replacements in temporary copies, then the active working text. All edits are disjoint from the other manifests, the two new lemmas lie on the main route, and the removed labels have no remaining references. No formal verification was run.
