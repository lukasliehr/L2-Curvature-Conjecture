# The local graph and its common restart bound

The [local construction and sixth-order estimate](../repairs/foundation-strip/apply.tsv) and the [incoming graph simplifications](../repairs/zero-strip/apply.tsv) use inclusive lines of SPLIT-CLEAN before the end marker. The estimate needed on a half-open interval is the sixth spatial energy. A direct estimate on the slope removes the global curvature maximum argument from this part of the proof. The separate flat interior estimates in S023-04 still use geometric identities of S023-02 and the power derivative bound of S023-03:1292–1315.

## Existence, support and uniqueness

The support condition at S022-02:1158 concerns the coefficients before substituting the solution. For the geometric pair of S022-03:1588, on \(|y|>R_0\) the point \((y,c+t+r)\) is exterior for every height. Thus
\[
 a_\infty(p)=-\frac{p\otimes p}{1+|p|^2},\qquad
 b_\infty(p)=\frac{|p|^2}{1+\sqrt{1+|p|^2}} .
\]
These vanish at zero slope. After substitution the terms may have unbounded support. At order zero the exterior coefficient is bounded by the slope times a uniform first-derivative bound on the jet ball. At positive orders a pure explicit spatial partial vanishes outside the disk. In the other chain-rule terms of order at most \(m\), \(m\ge3\), at most one differentiated jet factor can have order above \(m-2\). Placing that factor, or any one if there is no such factor, in \(L^2\) gives the product bounds used at S022-02:352,815. The retained joint substitution proof subtracts exterior constants for derivative arrays before applying these bounds. Moving the spatial argument by \(h\) moves the exterior center to \(y_\lambda-h\), preserves its radius and every fixed-parameter seminorm, and enlarges only the common enclosing radius by one. This is the reason S022-03:619 can use the same time interval for the translated family.

At S022-02:1027 the undifferentiated principal coefficient multiplies the \(L^2 H^6\) norm. With one or two derivatives on that coefficient, it is in \(L^\infty\) and the other factor needs at most \(H^5\). With three or four, the remaining derivatives of the solution have order at most three and are bounded by \(H^5\) embedding. These latter terms cost \(\sqrt T\). For the difference of the principal coefficients, the zero-trace bound on the difference of the increments gains \(\sqrt T\) in the pointwise first jet, while the \(H^4\) coefficient difference uses the continuous \(H^5\) path. Thus for the constants of S022-02:1380,1755 the two contraction contributions are each at most \(1/8\), and the residual at zero is at most \(1/4\). This holds also when either denominator in the inverse-square time constraints vanishes.

The new [prefix uniqueness argument](../repairs/foundation-strip/prefix.tex) replaces S022-02:1608–1753 and 1843–1850. The restriction norm of any zero-trace competitor is continuous, starts at zero and, whenever it is at most one, is at most one half by linear heat uniqueness and contraction at that restricted length. This excludes a first unit value and gives equality on the entire overlap, including its endpoint. The argument preserves the original quasilinear theorem. The more general former intermediate uniqueness lemma is unnecessary. For unrestricted smooth graphs with arbitrary bounded slopes on compact time intervals, S023-03:822 still supplies a separate uniformly elliptic difference-energy argument. S056's graph overlap applies that lemma on the half-open common interval and takes actual endpoint limits.

The smooth fixed-point argument at S022-03:407 uses an open jet ball strictly inside the smooth domain. The common contraction time is fixed using only the initial \(H^6\) bound, exterior radius, tube width and order-five seminorm. For the geometric pair the latter uses at most six derivatives of the ambient data by S022-03:1797,1855. By S022-03:702, translation derivatives evaluated at any time agree in \(H^{5-|\beta|}\) with the spatial Fourier derivatives, also for negative orders. Their actual \(H^5\) paths follow from smooth dependence into the energy space. The closed-range estimate recovers every continuous spatial order. At S022-03:988, time differentiation uses two more spatial orders per step and the one-sided derivative of the integral identity at a cap. No time interval is selected again. S022-03:2031 uses only the zero-trace \(H^4\) increment and the first coefficient bound to control speed change by \(L_G\sqrt t\). Thus the local time of S022-03:2223(b),(c) is positive, independent of the height offset and valid for every path order, exactly as used by `st:strip:smooth-start`.

I removed the unused Taylor bound on the closed jet ball, the explicit derivative formula for the nonlinear fixed-point map, and the standalone inverse-phase assertion of S022-03:2299–2306. The open-domain phase equivalence in (a) remains. The parameter conclusion moved from (e) to (d), with its restart citations updated in S023-03. The actual inverse across the outgoing endpoint is supplied by the common extension of the angular graphs.

## Sixth-order estimate

[The forcing proof](../repairs/foundation-strip/forcing.tex) replaces S023-03:436–771. With \(p=Dr\), \(F=(\gamma^{-1}-I):Dp+b\), set \(m\) equal to the sum of derivative orders on the slope factors in one expanded term of \(D^k F\). For \(k\le5\) one has \(m\le6\). A derivative hitting an explicit horizontal coordinate or the height argument on a coefficient gains zero in this count. In the height case it appends an undifferentiated slope. Only the original matrix term can reach six, with pure slope derivatives on the coefficient.

For \(h\) positive-order factors and \(m>0\), S023-01:831 at \(d=l=2\) and Hölder with exponents \(2m/i_j\) give
\[
 \left\|\prod_j |D^{i_j}p|\right\|_2
 \le C_{2,m}^h \|p\|_\infty^{h-1}\|D^mp\|_2 ,
 \qquad \|D^mp\|_2\le\|r\|_{H^{m+1}} .
\]
The last comparison uses all ordered strings and the exact sum of their squared multipliers. With \(m=6,h=1\) the matrix itself costs at most \(3\varepsilon_*\) per entry. For \(m=6,h\ge2\) the product supplies \(\varepsilon_*\), and the pure slope partials are bounded by the numerical \(E_j(1,0)\) of S022-03:1470. The first output of that coefficient map is unchanged by setting the ambient derivative and tensor slots to zero. This removes all high ambient norms from the coefficient to be absorbed.

There are initially five terms. Differentiating any one of them produces at most ten terms at each step, counting multiplicities. There are 21 distinct multi-indices through order five. Passing from their square sum to the real Fourier norm costs \(3^{5/2}\) by S023-03:162. Thus the numerical choice
\[
 C_*=3^{5/2}\sqrt{21}\,(5\cdot10^5)
 (3+\textstyle\sum_{j=1}^5 E_j(1,0))
 (1+\textstyle\sum_{m=1}^6 C_{2,m})^6
\]
precedes \(R_0,M_6\). At lower orders the bounds may use these two quantities. The order-zero exterior term is controlled by \(|p|\). No support or decay of the solution is assumed.

S023-03:779 adds \(1/(4C_*)\) to the minimum defining \(\varepsilon_*\). This is a genuine smaller admissible threshold. S023-03:989–1171 now proves [the sixth-order estimate](../repairs/foundation-strip/continuation.tex) by pairing \(r_s+(1-\Delta)r=r+F\) in \(H^6\), with weights five and seven on the right. On every compact prefix (D5) already gives \(C_s H^8\cap C_s^1 H^6\) for this calculation. Only the \(H^5\) forcing estimate enters the inequality. The coefficient on \(\|r\|_{H^7}\) is at most one quarter. Integrating the resulting scalar differential inequality and applying Fatou to exhausting prefixes gives the uniform bound. The integer initial squared norm comparison costs \(3^6\). This is sufficient for S067-03's `st:fd067-2:continue` and S023-03:2495–2536. The bound can depend on the high norms of the fixed smooth data, while the admissible slope and metric deviation do not.

## Downstream scope

All direct consumers of `st:paracont-b:threshold` use positivity, one of its upper bounds, or a further minimum. In particular S057 identifies only its first entry \(\varepsilon_0\). The normalized input, improvement and selected strip conditions in S055–069, S089, S198 and S208 already impose \(3C_0\varepsilon\le\varepsilon_*\) or the corresponding threshold with the chosen preparation constant. The improvement witness takes its own smallness threshold after this numerical constant. S023 parameter families impose the same slope bound and preserve the operator deviation under rotations.

The continuation theorem supplies a uniform Hessian, speed and sixth energy on the half-open strip. In S067-03:252–302, the maximal-interval test uses the sixth energy and the improved slope and lapse. Since \(|q|\ge1\) and \(g\le(1+\varepsilon_*)I\), one has \(f_s\ge (7/8)(1+\varepsilon_*)^{-1/2}\). S056 then restarts at a time strictly below the putative terminal time. Its common interval crosses that time. The old and new solutions agree on a positive-length overlap, so their smooth jets agree there. Uniform continuity of the new slope in time keeps the old strict gap to \(\varepsilon_0\) for a further positive time.

## Decay from the incoming plane

The [exterior comparison](../repairs/zero-strip/barrier.tex) and [weighted proposition](../repairs/foundation-strip/weighted.tex) replace the weighted linear equation, the differentiated parameter equations and their inductions. All uses have zero initial remainder. For the single graph S067-02:45–94, the [singleton application](../repairs/analytic-strip/weighted.tex) uses the incoming graph on a nondegenerate compact prefix with a right extension. Its path into each \(C^lH^j\) is constant in the auxiliary parameter in \(\mathbb R^0\). This step precedes the bootstrap, so it cannot assume an improved slope bound.

In `st:zero-strip:barrier`, set \(p=Dr\). Outside the fixed disk, the equation is \(Lr=0\) for
\[
 L=\partial_s-A^{ij}\partial_i\partial_j-B^i\partial_i,\qquad
 A=I-\frac{p\otimes p}{1+|p|^2},\qquad
 B=\frac p{1+\sqrt{1+|p|^2}} .
\]
For arbitrary finite slope, \(A\) is positive definite with all entries bounded by one, and \(|B|\le1\). Hold these coefficients fixed when comparing both signs of \(r\). For \(w_q=\langle y\rangle^q\) and \(q=-N,2\), each first and second partial is bounded by \(D_Nw_q\). The rate \(1+6D_N\) pays for four Hessian entries and two first derivatives, with a positive margin. Given \(M\ge\sup |r|\), the function
\[
 e^{(1+6D_N)(s-a)}
 \left(M(1+R_0^2)^{N/2}w_{-N}+\delta w_2\right)
\]
dominates both signs at the first time and on the whole disk. The growing term dominates at all sufficiently large radii for each \(\delta>0\). A positive maximum of the difference would be global in space on a compact cylinder, in the flat exterior, and strictly after the first time. At the final time the left quotient gives the required nonnegative time derivative. The spatial maximum lemma with zero connection gives a nonpositive contracted Hessian. This contradicts strict supersolution comparison. Taking \(\delta\downarrow0\) pointwise proves the bound.

In `st:zero-strip:jets`, each derivative \(G\) already controlled at weight \(2N\) gives a first derivative at weight \(N\) by a coordinate increment \(h=c\langle y\rangle^{-N}\). Dividing by \(h\) costs one power of weight \(N\). The error after division is at most \(h\sup|\partial_e^2G|\). All unweighted mixed derivatives are available by S022's `st:fd022-1:graph-pointwise` after translation to a compact interval starting at zero. Choose the side with room in time and use nested parameter balls with a finite subcover. A spatial step of length at most one changes the bracket by at most a factor two. This induction covers the boundary jets. For each desired weight \(\ell\), two more powers give the square-integrable majorant \(C\langle y\rangle^{-2}\) for all derivatives of the weighted product. Dominated convergence on squared differences and the integer norm comparison give continuity through both endpoints.

## Common restart for angular parameters

Only S023-03:2395–2413 and S067-03:646–697 instantiate `st:fd023-1:parameter-data` on the reached route. Both have zero initial remainder and the stated common low bounds. The former S058-01:1243–1282 application to more general traces is outside the route. Nonzero intermediate traces are retained in the geometric restart. On a parameter ball with compact closure, smooth data and the common exterior radius give a uniform ambient sixth-order bound. With zero initial remainder the energy gives \(K=3^3\sqrt{C_6}\) in the real Fourier norm on the entire strip, using continuity at the last time. Thus the [restart windows](../repairs/zero-strip/window.tex) use one positive time for that whole ball. Smoothness of each next trace follows from evaluation on the preceding interval, with uniqueness on overlaps.

The [path argument](../repairs/zero-strip/paths.tex) restricts each continuous time derivative to the finite covering intervals. The tuple restriction is a linear isometry in the maximum product norm. Its components are smooth by restriction of the window paths and identification with the original paths in (D5). The two lifting lemmas of S022 give smooth dependence into each \(C^lH^j\), without a separate gluing theorem. This supplies all unweighted norms before invoking the decay proposition.

The uniform extension at S023-03:2319(d) uses the same sixth energy across rotations and the lower speed \(a_0\Lambda_g^{-1/2}\). The new [angular conclusion](../repairs/foundation-strip/angular.tex) includes the pointwise weighted jets as well as the integer norms. In S023-03:2659 each polynomial coefficient from differentiating the rotation grows by at most one power per parameter derivative. The graph estimates cover any such extra power. The speed upper bound gives a positive lower bound on the physical phase differential.

## Checks

The first frozen comparison of the local construction and energy changes removed 15 reached statements and added two. That pass checked eleven changed units in a private typesetting test. For the subsequent incoming simplifications, an in-memory comparison against the frozen post-energy edition reduced the 17 affected statement bodies to ten, saving 33,080 bytes and 658 lines before typography. The affected manifest spans were disjoint, all ten statements were reached, and their references and dependency lists resolved without cycles or references to the nine removed statements. The checks included the July source statements for `Real.exp_zero`, `Real.exp_le_exp` and `IsCompact.elim_finite_subcover`. The latter pass did not build the shared volume or use a proof assistant. It treats the underlying Fourier and linear heat results as inputs.
