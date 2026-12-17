# S180 · The reference interval and its two orientations

**Finding.** On the stated analytic and geometric inputs, the selected reference bootstrap closes. In particular its smallness threshold does not depend on the higher norms of the selected datum. The proof does use those norms to produce a positive extension width for that datum. A notation collision in the normal-line argument has a [local replacement](../repairs/reference/normal-lines.tex).

[The 63 checks](reference.tsv) follow the exact S180 order in [the pending list](upstream-pending.tsv). A **definition** row checks conventions or compatibility of the fields. A **conditional** row checks the local inference with its named supplier results assumed. The **clarified** row records the local correction. The original source locations below refer to the active text only. I have not independently derived the full signed phase estimate, all-order analytic hierarchy, existence of classical buffers or the imported mathlib results.

## The closure argument

1. **Start with the selected join.** The admissible data at S053-01:88–97 need satisfy the constraints only on the open ball. The preparation at S152-04:14–25 requires them on a neighborhood of its closure. Lemma `st:x3-180:signed-preparation` (S180-07:346–421) takes the smooth global join itself on the whole space. The selection depends on the ball classes with the fixed operators. Reapplying it gives the same joined pair, and reversal negates the joined second form. The normalized weighted norm is at most \(2d_b\).

2. **Choose the constants before the signs.** The signed bound `st:p1-signed:theorem` (S136-05:1920–1946) and physical error estimate `st:a20-physical-error:estimate` (S147-02:1648–1689) give one \(C_{\rm TP},K_R,\eta_{\rm err}\) in `st:zp-s180:errors` (S180-06:1228–1248), uniformly in the later \(C_0,M\). Use S180-07:453–515 in its stated order. First fix \(C_0\ge\max(16,C_{\rm prep},C_{\rm sup})\), then take \(M\ge\max(4C_{\rm buf},M_{\rm low},2C_{\rm fin})\). Only then take the budget tolerances for \(M,2M\), the common distortion bound \(d_*\), and the size thresholds at this bound. For \(0<\eta\le\eta_0\), the definitions give
   \[
   \epsilon=\frac{\eta}{C_0M},\quad m=\frac{\eta}{C_0},\quad
   \beta=\frac{M\eta}{C_0},\quad
   C_{\rm buf}d_{\rm ph}\le C_{\rm prep}d_b\le\epsilon .
   \]
   In particular \(\eta_0\max(1,M/C_0)\le\Delta\) tests both \(\eta,\beta\). The minimum at S180-05:576–595 handles \(2m,2\eta,4\beta\) and both wave tests.

3. **Keep the two multipliers separate.** For either scalar array \(Z\) in (B9),(B10), the squared leaf dual norm equals the sum of the unweighted inverse-half-power norms squared. The input is in \(L^1\cap L^2\) by the slice \(L^2\) and qualitative supremum bounds on \(dA\). The energy-dual criterion S154-03:943–978 applies since \(L^1\cap L^2\subset L^{6/5}\), as in `st:fd180-3:leaf-dual` (S180-03:944–1003). The weighted quantity gives
   \[
   \int_0^S s_Z(t)^2\,dt\le 2\Phi_j(S)^2,\qquad j=9,10 .
   \]
   Before improvement this gives \(\sqrt2 M^3\epsilon^2\), covered by \((2M)^3\epsilon^2\). Hence the larger provisional input is legitimate (S180-06:868–894). After improvement the same cost is at most \(M^3\epsilon^2/\sqrt2\), so the original-size budget input is legitimate (S180-07:831–861). Omitting the lapse weight prematurely would lose precisely this factor. The forcing estimate used for improvement at S180-02:411–433 uses the low chart constants of S180-02:165–206, independently of any later multiplier-dependent budget constant.

4. **Improve on a provisional prefix.** The pre-error fields at S180-01:1000–1248 keep the original angular cap weights at size \(\eta\), with the incoming numerator evaluated through the actual endpoint. At size \(2\eta\) both weights halve. The post-error field S180-01:1280–1331 invokes the signed bound only after preparation. In `st:fd180-2:uniform` (S180-02:1344–1409), \(\epsilon\le\delta/M^4\) gives \(M^2\sqrt\epsilon\le1,\ Mm^2\le\epsilon\). The choice of \(\delta\) enforces both inverse and source contractions at S161-03:1286–1297, with \(\alpha=\sqrt2 K_R C_0m\). Thus the graph budget and curl error together cost \(O(\epsilon)\). The scalar test bound on each prefix follows by the projected curl estimate and \(e_{\rm rem}\mathfrak E_s\) (S180-02:1022–1046). The transverse contraction in `sc:bel:null-cancellation` (S021-01:1727–1740) gives the full regional work bound by coarea and Cauchy–Schwarz. This yields the following ratios to the thresholds of S039-01:1144–1213 and S180-01:165–180.

   | Quantities | Upper bound | Ratio |
   |---|---|---|
   | 1–4 | \(C_{\rm fin}\epsilon\) | \(C_{\rm fin}/M\) |
   | 5–7, 9, 10 | \(C_{\rm fin}m^2\) | \(C_{\rm fin}/M\) |
   | 11, 12 | \(C_{\rm fin}m\) | \(C_{\rm fin}/M\) |
   | \(8^{\rm ref}\) | \(C_{\rm fin}\epsilon\) | \(C_{\rm fin}/M^2\) |
   | \(13'\) | \(C_{\rm fin}\epsilon m^2\) | \(C_{\rm fin}/M^2\) |

   Each ratio is at most \(1/2\). With \(\epsilon\le d_* /(2C_{\rm fin})\), also \(D(s)\le C_{\rm fin}\sqrt s\,\epsilon\le d_*/2\).

5. **Continue with the numerical crossing.** S179-03:2525–2536 and S179-02:2533–2544 give bounds at every old leaf using the original multiplier, already before extending. For \(i=\max(1,j)\) take \(B_j=U_i(1+P_i(\Sigma_0))\) and \(H=B_1\). These work for every old endpoint of this signed datum. Use the crossing at \(\Lambda=2,\ K=C_{\rm L}\) (S180-04:1868–1875, 2022–2053). Its frame threshold uses only these low constants. Using the alternative threshold at S180-02:1566–1582 could introduce dependence on \(H,B_0\). The old compact witness needed by the numerical constructor comes from the first member of the defining half-open sequence. S180-07:997–1060 then yields one \(0<\rho\le1/2\) for the entire family.

   The scalar constant only needs the one-sided estimates of S180-03:1405–1413. Restrict a test at a later cap to the earlier prefix and estimate the extra strip by \((s-q)\sup|A|^2\,\mathfrak E_s^2\). Approaching \(q\) from below, restrict a fixed test at \(q\) and use monotone convergence on its bulk square. This avoids any assumption that tests extend past \(q\). With the other cap controls at S180-03:1994–2055, apply the least-upper-bound argument of S180-02:1835–1881 after each restriction and extension. At most \(\lceil 2(1-s_1)/\rho\rceil\) advances reach an interior unit cap. The unused legacy open point at S180-02:1790–1794 is outside this argument.

## Export and shorter text

Under \(F_q(t,x)=(4qt,4x)\), the forward second form at zero is \(qk\), and the oriented one is \(q^2k=k\). For the image of \([a,b]\), the comparison cap is \(4qa\), hence the later cap for \(q=-1\). The mask satisfies \(q(\tau-4qr)=4(t-r)\). The phase multiplier \(q\sigma\) dictates conjugation of the coefficient. The norm of \(4^{3-j}f(4\xi)\) in \(L^2(|\xi|^4d\xi)\) is \(4^{-j-1/2}\|f\|\). The extra \(1/4\) on continuous tags cancels the birth Jacobian, while the point masses have no such factor. At a continuous birth take the real part of each unmasked paired core approximation and then its graph limit. A position trace for a single branch in the weighted space is unnecessary. See S180-07:1474–1569 and 1617–1847.

The [replacement manifest](../repairs/reference/apply.tsv) has 15 whole-line spans in original coordinates. It preserves all statement labels and reduces the active text by 364 lines before additional pruning.

- **Normal lines.** At S180-02:1107–1119 the symbol \(i\) denotes both an index and the complex unit, and \(K_b\) lacks a local choice. The derivative in S180-02:848–852 requires the imaginary unit. The replacement sets \(\mathrm i=\sqrt{-1}\), uses \(C_b=2\) from \(|b-1|\le1/128\), and invokes S039-01:2255–2315 on the full product once. The result controls every \(s\) with the original birth labels. The downstream distortion estimate is unchanged.
- **Angular transport.** The two edits at S180-07:1185,1209 use angle independence of \(dF/4\) and the existing chart isometry. This removes the only main-route use of `st:fd180-1:angular` and its extra cap preparation (S180-01:716–818). The original broad-data definition at S180-01:820–907 lies outside the main route.
- **Repeated estimates.** The twelve edits in S180-08 reuse the earlier geometry, graph and coefficient transport. The local argument still proves joint Bochner integrability in label and angle using S161-02:293–315. The earlier iterated formula alone would be insufficient for this stronger conclusion. S180-08:900–922 retains the trace for arbitrary spectral pairs, with continuity proved on the graph. The later consumers of those labels include S190-03:1523–1557 and S195-03:915–1008.

All spans were checked to lie inside single statements. Every new explicit citation has lower depth in [the source order](order.tsv) and is retained wherever its consumer occurs. This checks dependency order. The substantive outside obligations remain the uniform signed estimate and both weighted error maps, actual forcing and completed evolutions, the uniform shifted hierarchy, and the prescribed low-threshold crossing. A failure of any of these would affect the cited implication regardless of the arithmetic above.
