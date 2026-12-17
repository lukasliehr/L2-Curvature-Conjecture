# Sharp optical estimates at first contact

**Earlier review.** This note describes the argument at that stage of revision. See the [revision guide](NOTES.md) and [current proof](ANGULAR.md) for subsequent changes.

The [replacement manifest](../repairs/closure-sharp/apply.tsv) has 44 spans keyed to original SPLIT-CLEAN lines. All source references below stop before the end marker. The conclusion and quantitative data of `st:a16-sharp:main` (S112-02:2540) are unchanged. The proof uses the prior finite broad ray bounds in field 4 of `st:fd112-2:prefix` (S112-02:600–601). The improved constant is independent of the magnitudes of those bounds.

## Direct trace calculation

**Proved for the four supported fields.** The new `st:fd112-2:ray-coefficients` and `st:fd112-2:ray-lists` precede the scalar step at S112-02:1262. Use \(F=d,\bar\kappa,\chi,\zeta\). Put \(q=Q(F)<\infty\), \(B=\mathsf E(F)\), and let \(p,H\) be parallel lists with
\[
  \big(\nabla(nF)-\tfrac12 d_P n\otimes F\big)_e=\partial_t p+H,
  \qquad A=E_0(p)+\sum_j\|E_jH\|_{L^2_tL^2_y}<\infty.
\]
Here \(p\) has slab \(H^1\) regularity including its continuous \(L^2_y\) representative, the cap cost is its \(H^{1/2}_y\) norm at zero, and \(H\) is a product \(L^2\) list.

For \(Y_a=Z_a^\flat\otimes F\) write \((Y_a)_e=m_a\otimes F_e\), \(m_{aA}=\gamma(Z_a,e_A)\). The frame bounds S112-02:653 put \(\partial_t m_a,\partial_y m_a\) in \(L^2_yL^\infty_t\). Multiplying by \(F_e\) therefore costs \(Cq\) in product \(L^2\). The undifferentiated multiplier is bounded, and its initial value is a half-order multiplier by S095-01:71 and S110-02:647. This gives
\(E_0((Y_a)_e)+Q(Y_a)\le C(B+q)\).
No time derivative of \(n\) occurs.

Set \(u(y)=\int_0^S n|F|^2\,dt\). Then \(q^2/2\le\|u\|_\infty\) and \(\|u\|_2\le qB\). Smoothness on compact spatial cylinders permits differentiation under the integral. Test separation and Fubini identify
\[
   \partial_a u=2\int_0^S\langle \partial_t p+H,(Y_a)_e\rangle\,dt .
\]
The two integrated products S095-01:956 bound the Fourier sum for this derivative by \(CA(B+q)\). Their primitives are continuous in \(L^2_y\). Every projected norm is therefore continuous and its value at the last time is bounded by the essential supremum. This justifies taking the actual terminal value for all blocks. The fixed-time embedding S025-02:1877–1883 gives \(q^2\le C(qB+A(B+q))\). If \(q>A+B\) divide by \(q\) and use \(AB\le qB\). The other case is immediate.

The revised `st:fd112-2:weak-ray` specializes this argument to the scalar, covector and covariant two-tensor types with prior finite \(Q\). It uses the bulk multiplier for \(d_Pn\) in S112-02:906 and the component estimates S110-02:647,729. This specialized lemma does not claim that a general field without a prior ray bound has finite \(Q\).

* For \(d\), S112-02:1925–1956 was moved before the scalar step. Since \(D_t\log b=-nd\) and \(P_d=\kappa-\zeta=-d_P\log b\), the sign is \(\nabla(nd)=D_tP_d+n\chi\cdot P_d\). The energy term costs \(C\eta\), the bulk product \(C\eta^2\). This removes the separate scalar lapse resolvent argument in S112-01 from this route.
* For \(\bar\kappa\), the curvature potential supplied by S113 gives the exact pair for S096-01:1685. The latter supplies \(P=k_P+\chi/2-\mathcal C(W)/2\). S096-01:1848,1930 control \(E_0(P_e)\) and \(\|(G-d_Pn\otimes F/2)_e\|_{L^2_tH^{1/2}_y}\). The Fourier block sum follows by S110-02:647. The direct calculation thus avoids another spatial cutoff argument.
* The \(\chi,\zeta\) calls at S112-02:2088,2483 explicitly use \(Q\le h\) from field 4 and apply the estimate after their derivative decompositions. Positive \(S,\eta\) are used throughout this calculation. The separate cases in S112-02:2492 need no time supremum argument on a singleton.

## Hodge and Besov estimates

**Strengthened.** At S110-03:521,719 the operator \(R=\nabla(\mathbb D+i)^{-1}\) and its area adjoint are bounded on geometric \(H^{1/2}\). For the adjoint, \(Tz=(\mathbb D-i)^{-1}(-\operatorname{tr}_\gamma\nabla z)\) maps the differentiated form space into the original form space with uniform norm because the trace costs \(\sqrt2\). Compact core approximation in both form norms proves \(\langle Rf,z\rangle=\langle f,Tz\rangle\). Taking \(f=Tz\) gives the pivot bound and density extends it. Positive interpolation gives the adjoint estimate and also preserves the original negative quarter-order estimate by duality.

The companion bands satisfy \(\widetilde\Pi_j\Pi_j=\Pi_j\). With \(f=\Pi_jG\), use \(R\) on the positive half scale for \(k\ge j\), and pair against \(\widetilde\Pi_jR^*\Pi_k^1z\) for \(k<j\). S024-03:697(a),(b) gives the stronger bound
\(\|\Pi_k^1 Rf\|_2\le C2^{-|j-k|/2}\|f\|_2\)
including the lowest index. The geometric and spectral normalizations cancel between the two spaces. The column sum is bounded by \((1+2^{-1/2})/(1-2^{-1/2})\), before either the \(L^2_t\) or literal supremum comparison. The input factor remains the actual band norm. The argument does not assume idempotent bands.

**Checked locally under the stated inputs.** S110-01:430 controls the divergence-free part of the coordinate connection by its \(L^2\) low frequencies and the \(H^{-1/2}\) norm of its curl at high frequencies. S110-03:138,280,349,412 use normalized chiral coordinates, the graph perturbation on \(H^1_y\), and the half-order multiplier with the Coulomb connection. The shift term \(i(I-U)u\) is estimated from the already bounded \(H^1_y\) solution. Smallness is required for the differential perturbation, never for the size of the potential itself. The differentiated graph S110-03:914 uses the added covector contribution \(\Gamma(e_A)(J_0\otimes A_A)\), symmetric because both factors are skew-adjoint. The curvature product in the Hessian estimate is legitimate for a.e. time by the area flux and uniform inverse \(L^\infty\) bound at S110-03:1472.

In S110-03:1063,1550,1694,1799,2127–2484 I checked the sign \(\operatorname{div}K-d_P\operatorname{tr}K=-n\beta+(\operatorname{tr}K\,I-K)\bar\kappa\), the \(L^4\cdot L^4\) and \(L^2\cdot L^\infty\) time quotient products, and the recurrence. With \(Z=-\zeta\), \(n\beta=D_tZ+E_\beta\). The two commutators produce \(\mathcal A(P)-\mathcal A(WP)=D_tU(P)+V(P)\). Only \(W\) is iterated, on the complete energy space at \(C_W\eta\le1/2\). Applying the recurrence to \((I-W)^{-1}P\) gives the stated bulk equality without needing completeness of the remainder space.

**Endpoint closure.** S112-02:1087,1170 first give finiteness of both \(X=\mathcal B^0(d_P\tau)\) and \(Y=\mathcal B^0(\mu)\) from qualitative half-order bounds. Literal suprema are taken on specified cut classes, using continuous Fourier lists before converting to the area sums. In the shear equation S112-02:1845 the shifted block input is \(-\sqrt2\,\iota_1 Z\) with \(Z=-\zeta\). S112-02:1959 absorbs \(C(h+\eta)X\) before improving \(\chi\). In the torsion equation S112-02:2095 the curvature pair changes sign only in its first slot. S112-02:2239,2293 then use the improved \(Q(\chi)\) for the term multiplying the unknown mass remainder. The \(Q(\zeta)\le h\) coefficient multiplies the already controlled \(w\). This leaves \(C\eta Y\) to absorb. Both subtractions are from finite quantities.

## Additional scope and validation

S111 is a parallel input to later optical estimates and is absent from the dependency closure of `st:a16-sharp:main`. At S111-01:1440 the revised argument invokes S024-03:1631 on the same closed scalar form. Agreement of the realizations on all intersections follows by finite-area truncations and the paired \(L^\infty\) action. Integrating the heat derivative over \([s,4s]\) and using the second energy gives \(\|(S_s-S_{4s})f\|_2\le\sqrt{3s/2}\|\nabla f\|_2\), sufficient for the stated difference estimate after scaling. I also checked the \(J\)-weighted dual convention and perturbation at S111-01:1691 and the cap/positive-time split at 2637. No S101 or S108 statements were upstream of this sharp theorem in the reviewed graph.

Isolated compilation of the 19 changed or new statement units passed. Against the pre-edit working graph the changes took this sharp theorem from 1,577 to 1,521 reached statements, removing 58 labels and adding two. The main route lost 40 and gained two in that isolated comparison. A second check applying the concurrent manifests to private temporary directories with report writes disabled passed the structural and reference checks. No Lean commands were run.

This pass assumes the underlying Euclidean integrated products and embedding, spectral calculus and interpolation, the broad-frame and curvature suppliers, S113’s scalar potential, and the optical identities invoked above. Their first-contact data and all upstream proofs have not been independently established by this pass.
