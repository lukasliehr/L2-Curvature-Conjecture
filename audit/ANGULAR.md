# Signed angular estimate and optical preparation

**What the proof now gives.** The one-sided sphere inequality has a complete short mathematical proof. It uses finite polynomials, rotations and scalar integration. The signed cap estimate follows on a prepared prefix. For the actual prefix the text first obtains the optical improvement, supplies the geometric and cap hypotheses, and only then invokes the signed estimate. A separate radial argument treats distinct shells.

The declarations of the [signed theorem](../manuscript/S136-05l-signed-estimate.tex), [optical theorem](../manuscript/S152-04g-optical-output.tex) and [main theorem](../manuscript/S001-01d-main.tex#L1) match the downloaded declarations byte for byte. **The preparation predicate and several intermediate theorems have changed.** In particular one comparison constant suffices for both physical ray estimates. The projected second normal derivative is required in the distinct-shell application only. Intermediate results about arbitrary distribution inputs and filtered scalar caps have been specialized to their actual inputs or removed.

## Where to start

* [The sphere proof](../reader/sphere/sphere.tex) has 12 labelled results in [8 pages](../output/pdf/sphere.pdf). Every explicit proof reference is internal. See the [dependency order](sphere-order.tsv) and [36 pinned library sources](sphere-library.tsv).
* [The angular reader](../reader/angular-reader.tex) contains 526 complete arguments from the main text in 37 chapters. Its [index](angular-reader.tsv) gives both sets of page numbers. Its [external inputs](angular-inputs.tsv) are direct citations. The PDF uses the full volume for those links.
* [The full argument](../manuscript/main.tex) keeps each statement, its inputs and its proof together. The working manuscript is generated from the immutable source and [revision files](../repairs/). The [file index](angular-files.tsv) lists complete proof boundaries.

| Question | Reader | Working text |
|---|---|---|
| What must be true of one signed prefix? | [p. 11](../output/pdf/angular-reader.pdf#page=11) | [No. 107.62](../manuscript/S136-05d-prepared-domain.tex#L1) |
| How is the optical improvement closed before the wave estimates? | [p. 60](../output/pdf/angular-reader.pdf#page=60) | [No. 120.89](../manuscript/S152-04c-first-contact.tex#L118) |
| Why can one isometry work at all angles? | [p. 72](../output/pdf/angular-reader.pdf#page=72) | [No. 95.22](../manuscript/S115-02.tex#L66) |
| When is the aperture chosen? | [p. 91](../output/pdf/angular-reader.pdf#page=91) | [No. 163.59](../manuscript/S208-04b-ray-bases.tex#L136) |
| How are all four predicates verified? | [p. 126](../output/pdf/angular-reader.pdf#page=126) | [No. 115.62](../manuscript/S147-06f-domain-verification.tex#L1) |
| Where does the mixed form get its uniform bound? | [p. 136](../output/pdf/angular-reader.pdf#page=136) | [No. 95.110](../manuscript/S115-05f-rotations.tex#L104) |
| What controls the two actual time faces? | [p. 143](../output/pdf/angular-reader.pdf#page=143) | [No. 107.35](../manuscript/S136-03b-first-flux-bound.tex#L1) |
| How does the comparison ray affect the estimate? | [p. 159](../output/pdf/angular-reader.pdf#page=159) | [No. 107.53](../manuscript/S136-04.tex#L228) |
| How is the first adjoint used in both orders? | [p. 181](../output/pdf/angular-reader.pdf#page=181) | [No. 112.50](../manuscript/S144-03c-directed-compact.tex#L109) |
| Why does only one error coefficient get halved? | [p. 189](../output/pdf/angular-reader.pdf#page=189) | [No. 107.76](../manuscript/S136-05h-ordered-comparison.tex#L218) |
| How does the sphere estimate enter physical space? | [p. 195](../output/pdf/angular-reader.pdf#page=195) | [No. 107.84](../manuscript/S136-05k-face-control.tex#L64) |
| What is the full signed theorem? | [p. 195](../output/pdf/angular-reader.pdf#page=195) | [No. 107.85](../manuscript/S136-05l-signed-estimate.tex#L3) |
| Which estimate replaces higher weighted continuation? | [p. 206](../output/pdf/angular-reader.pdf#page=206) | [No. 22.43](../manuscript/S023-03c-power-derivatives.tex#L28) |
| Why do ordinary Fourier products suffice? | [p. 212](../output/pdf/angular-reader.pdf#page=212) | [No. 24.78](../manuscript/S025-04c-gradient-bands.tex#L172) |
| Which density is projected in the radial integration? | [p. 236](../output/pdf/angular-reader.pdf#page=236) | [No. 106.39](../manuscript/S135-02c-radial-density.tex#L1) |
| Where is the estimate used for the physical errors? | [p. 200](../output/pdf/angular-reader.pdf#page=200) | [No. 141.120](../manuscript/S180-06e-spectral-errors.tex#L1) |

## The angular calculation

Fix a Borel representative of a square integrable tangent field on the round sphere with mass \(4\pi\). Project onto the tangent plane at each point. Write \(D=z-w,\ d=|D|,\ x=(1+z\cdot w)/2,\ y=1-x=d^2/4\). The mask \(m\) lies in \([0,1]\), is symmetric and vanishes on \(d<c\rho\). It equals one on \(d>C\rho\). These conditions may hold almost everywhere.

**Rotation energy.** The tangent vectors \(V_i=e_i\times z\) have outer products summing to \(I-zz^\mathsf T\). Write \(R_i\) for the corresponding derivations on polynomial restrictions. Substitution of the rational rotation into a polynomial, clearing its denominator and comparing the coefficient of degree one proves that \(R_i\) is skew for the area pairing. In particular no derivative is applied to an arbitrary input field or to the mask. For \(A=-\sum_i R_i^2\),
\[
 F_N=\sum_{k=1}^N x^k/k,\qquad A_zF_N=(N+1)x^N-1.
\]
Integrating gives \(\int x^k\,d\sigma=4\pi/(k+1)\), including \(k=0\). The positive kernel \(J_N=(N+1)x^N\) thus has row and column mass \(4\pi\).

For real \(X\) put \(a_i=X\cdot V_i\) and \(h(z)=\sum_j\int a_j(w)R_j^wF_N\,d\sigma(w)\). This is a finite polynomial in \(z\). Commuting the two variables and using \(R_i^z x=-R_i^w x\) gives
\[
 E=\sum_i\|R_i h\|_2^2
  =\sum_i\iint J_N(z,w)a_i(w)R_i h(z)
  \le 4\pi\|X\|_2\sqrt E.
\]
Handle \(E=0\) directly. The mixed form \(\sum_i\int a_iR_i h\) has absolute value at most \(4\pi\|X\|_2^2\). For the \(F_N'/2\) term put \(Q_k(u)=\iint x^k u(z)u(w)\,d\sigma(z)d\sigma(w)\). Then \(Q_0(u)=(\int u\,d\sigma)^2\) and \(2Q_{k+1}(u)=Q_k(u)+\sum_{i=1}^3 Q_k(z_i u)\). Induction for all real square integrable scalars at once gives positivity for each component. Subtracting this positive form preserves an **upper** bound on the term with \(F_N''/4\).

**Error of the polynomial.** Let \(a=c^2\rho^2/4,\ b=C^2\rho^2/4,\ N=\lceil4/(cC\rho^2)\rceil\). For \(y>0\),
\[
 y^{-1}-yF_N''(x)=x^N/y+Nx^{N-1}.
\]
Tangency bounds the product of the two projections by \(4y|X(z)||X(w)|\). Where \(m>0\) one has \(y\ge a\), and where \(1-m>0\) one has \(y\le b\). The error is dominated by the product of lengths times \(x^N/a+Nx^{N-1}+bF_N''(x)\). Its row and column masses are bounded by \(4\pi(1+2C/c)\). This includes \(N=1\), the diagonal convention and empty separation regions. Real and imaginary parts give, with the same mask,
\[
 \operatorname{Re}\iint_{d>0}
   -4m(z,w)\frac{(D\cdot Z(z))\overline{(D\cdot Z(w))}}{d^4}
 \,d\sigma(z)d\sigma(w)
 \le 8\pi(1+C/c)\|Z\|_2^2 .
\]
This is the sign needed by the proof. Taking absolute values before summing the angular pairs loses the positive-form argument.

## From the sphere to the physical inequality

**Common normal map.** One pointwise isometry works at every angle for each spacetime point. Integrating its derivative error \(1/2400\) on a shortest arc gives a chord error of at most \(\pi/4800\). Hence \(K_N=16/15\) is a two-sided comparison. The lower bound gives both injectivity and rank two. Openness, compactness and connectedness give surjectivity. The inverse is jointly continuous without choosing the aligning isometry continuously. Change angular variables twice, with one inverse area Jacobian in each slot. In the squared norm one inverse Jacobian remains.

**Same datum and signs.** For two unit normals set \(s=z\cdot w,\ q=s-1,\ V=w-sz,\ U=z-sw\). For the two projected gradients \(P,P'\), \(V\cdot P=-D\cdot P,\ U\cdot P'=D\cdot P'\). Since \(q=-d^2/2\), the kernel has the negative sign above. Each radial integral has weight \(\lambda\,d\lambda\) after the polar Jacobian. Reset the bad directions on a single null cone before evaluating at varying levels. The radial squared mass is \(2\pi\|h_0\|_2^2\). Slice coarea costs \(nb\), with \(b=|d_xu|^{-1}\). The face norm is controlled at each level before integration in the angle.

The effective ratio is at most \((16/15)^2(5/3)=256/135<2\), and \(nb\le129/128\). Thus the angular contribution costs at most \(2\cdot24(16/15)^2(129/128)\pi^2 C_P^2=(1376/25)\pi^2 C_P^2\). The working text rounds this up to \(56\pi^2 C_P^2\).

**Endpoint and summation checks.** For \(dV=n\,dt\,d\mu_t\), the two null currents give the upper trace with a minus sign and the lower trace with a plus sign. Use \(d\mu_t\) on both endpoint slices. The spatial adjoint includes the lapse gradient. Apply the first comparison once per unordered pair, and the second to each order. Only the first error gets a factor \(1/2\). Two finite geometric sums give \(C_{RK}=288 C_L/(1-2^{-1/12})\) for the ten summands in the remainder and flux kernels. One admissible constant is
\[
 C_{\rm TP}=56\pi^2 C_P^2+C_{RK}(K_F/2+2K_S+4K_G).
\]
The bound includes unpaired caps, zero cap mass and the empty separated set. These are sufficient witnesses. No sharp-constant claim is made.

## The optical construction and the shorter route

1. **Start the strip.** The forcing in \(H^5\) has top part \(C_*e\|r\|_{H^7}\), with \(e\) the slope and metric deviation bound. Only pure slope derivatives of the coefficient can reach ordered derivative count six. The \(H^6\) energy absorbs this term at a smaller numerical slope threshold. On the flat exterior, compare the zero-initial-remainder solution with a decaying weight plus a positive growing barrier. Recover weighted mixed derivatives by one-sided difference quotients on the closed strip. This uses the actual zero initial trace in both applications. [Strip proof](foundation-strip.md) · [Initial estimates](analytic-strip.md)
2. **Close the optical improvement first.** Transport the original graph and work with the three real continuous running quantities. A first contact with half the trial bound would improve all three to a quarter on that very interval. The later alignment, wave cuts and signed estimate cannot be inputs to this step. At fixed physical \(x\) the derivative of the angular inverse includes the projected-coordinate variation. In transported graph labels, negating the phase reverses the level only. In the angular chart it reverses both the level and the angular differential. [Ordinary estimates](closure-ordinary.md) · [Sharp estimates](closure-sharp.md) · [Angular derivatives](closure-angular.md)
3. **Choose the constants before the aperture.** Use the actual signed cap, including the affine zero case, and the same extension in \(X=4x\). Keep the two finite lists of lapse powers. Use the same chart comparison \(K\) for centre and comparison rays. The derivative of the squared amplitude gives the bound \(C(Kc_*)^k(1+k)^2 e\gamma_\nu(1+R_f)\). The factor \(\sqrt\Lambda\delta=c_*\) restores an increment lost on differentiation. Choose the transport base \(A\ge K\) before \(d_0=1/(4K)\) and the minimum defining \(c_*\). [Rays](compact-rays.md) · [Cap verification](compact-supply.md) · [Absorption and exterior](foundation-caps.md)
4. **Work with the whole compact scalar.** Use both true time faces and both cap orders for the first adjoint. The current only calls for full amplitudes. Keep the geometric shear and torsion estimates that are evaluated on a different face from their centre. The selected initial buffer uses the global spatial operator with four derivatives. [Boundary signs](compact-flux.md) · [Paired transport](compact-transport.md) · [Angular shear](analytic-shear.md) · [Geometric sectors](foundation-sectors.md)
5. **Compare different shells separately.** With \(v=u\), planar labels \(y\), \(J=\sqrt{\det\gamma}\), \(\rho=bJ\), \(w=Nf\) and \(bN=-\partial_v+A^i\partial_i\), the coordinate divergence identity is
\[
 \partial_v(\rho w)=-Jb^2N^2 f+\partial_i(\rho A^iw)-\rho(Nb+bH_*)w .
\]
Apply a fixed Fourier projection in \(y\) to the test. The derivative on the middle term moves to that test. There is no derivative estimate on \(A\) to supply. Smooth weighted inputs have common compact support. Only the high input frequencies near the coefficient frequency can contribute to a low output. The resulting product estimate needs neither an arbitrary distribution input nor a moving scalar heat projection. For \(j\ge k+2\), \(s=\lfloor(j+k)/2\rfloor\) gives the required \(2^{-(j-k)/4}\) decay. The torsion term keeps its separate one-form estimate. [Fourier product](foundation-heat.md) · [Normal and radial proof](foundation-normal.md)
6. **Pass to the physical errors.** Under \(M\mapsto2M\), the size \(\eta\) doubles and the wave parameter \(\beta\) quadruples. Both geometric weights halve because the numerators are unchanged. The spectral cap masses stay fixed. Preserve the signed test before extending from compact annuli and restricting to birth cuts.

## Evidence and limits

There is a [local review entry](reader-review.tsv) for each of the **526 statements** in the reader, including 75 repairs, specializations or clarifications. The signed table covers 152 arguments beyond preparation and the 12 sphere units. The preparation and application table checks 206 further statements. The other 156 entries cover the analytic and geometric inputs printed in the reader. The local status refers to the written inference on its stated inputs.

The reader cites 626 distinct results outside its chapters. Its full dependency set contains 7,005 other labelled results. For the conditional signed theorem alone, 4,050 of its 4,342 transitive labels lie outside the reader. The [coverage table](review-coverage.tsv) gives these counts for each milestone.

The review also covers **all 626 direct citations outside the reader**. The [supplier table](reader-suppliers.tsv) includes their file, line range and PDF page. See the [signed subset](signed-suppliers.tsv) for its 127 direct inputs. The [chapter review](chapter-review.tsv) includes all 1,724 active statements in S093–096, S098, S109–119, S121, S123, S131–148 and S152.

Local reviews cover all **4,905** distinct labels in the [combined signed and optical graph](focus-review.tsv) and all **5,566** through the [physical error estimate](total-coverage.tsv). These counts include the statements themselves. The [full list of reviews](review-all.tsv) contains 7,798 entries, including 522 repairs, specializations or clarifications. No entry currently records an unresolved local inference. Each entry checks a step on its stated inputs. This leaves the independent task of checking that every tacit assumption is available and every cited library result applies with the intended types.

The [latest revision](READINESS.md) covers preparation parameters, chart inverses and the estimate on a single null face. The [second main theorem](GIVEN.md) reuses the angular estimates. The [closing review](COMPLETION.md) covers the rest of the construction and records simplifications to earlier inputs. All 2,232 active entries outside the physical error estimate now have individual assessments. The [schedule](completion-order.tsv) and [reading groups](batches.tsv) include these entries and the other 5,566 exactly once.

The [signed review](signed-review.tsv) includes all labelled steps in the conditional signed argument after removing the dependency set of the preparation predicate and adding the entire sphere proof. Its [direct inputs](signed-inputs.tsv) lie in that earlier set. The [preparation review](preparation-review.tsv) follows the transported charts, optical improvement, preparation, physical error application and the two size choices. A **conditional** row checks an implication with its cited inputs granted. A **repaired** row also records a correction or a necessary clarification. Retired arguments are excluded from the active tables. These are mathematical review notes. They carry no machine-checked proof status.

The [dependency list](review-dependencies.tsv) follows every recorded citation from the reader into the rest of the book. A claim of full self-containment still requires checking every one on the pinned library, including tacit assumptions and declarations in prose. The [library audit](angular-library.md) and [checked source table](reader-library.tsv) cover all 297 named library inputs of the reader, including the 36 in the sphere proof. No Lean source was produced or run.

### Which argument to formalize first

Start with the 12 sphere units. They can be checked in isolation. For the estimate conditional on the four preparation predicates, there are 152 further labels after granting the dependencies of the predicate and the sphere bound. This uses 127 direct citations into that earlier set. The angular reader contains all the additional arguments.

For the actual construction, the [cumulative schedule](completion-order.tsv) first builds the optics and checks the four predicates. By then 4,207 of the 4,342 labels of the conditional estimate have been used. Only 135 are new at its own step. The difference between 152 and 135 is shared work. The separate radial bound joins the argument later. This order avoids proving the same transport lemma in two forms.

### Cost relative to the 8,466-unit analytic baseline

| Root | Before | Current | Labelled bytes saved |
|---|---:|---:|---:|
| Round sphere | 88 | 12 | 284,882 |
| Optical first contact | 3,528 | 3,323 | 929,191 |
| Optical output | 4,202 | 4,001 | 909,261 |
| Conditional signed theorem | 5,214 | 4,342 | 3,510,662 |
| Verification of the signed hypotheses | 5,606 | 4,760 | 3,488,541 |
| All five preparation fields | 5,626 | 5,033 | 2,527,586 |
| Physical error application | 6,214 | 5,566 | 2,803,111 |
| Existence theorem | 8,466 | 7,788 | 3,086,381 |

Rows overlap. Count each proof once using the [cumulative cost table](completion-cost.tsv) and [schedule](completion-order.tsv). The [incremental comparison](analytic-cost.tsv) starts at the 8,466-unit working text. The [earlier baseline](angular-cost.tsv) starts at 8,496. Both count transitive citations, including definitions and background remarks. The shorter route saves labelled TeX and removes whole auxiliary theorems. Those measures cannot establish an absolute minimum for future formalization work.
