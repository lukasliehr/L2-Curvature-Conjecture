import Curvature.Geometry.HarmonicBackground
import Curvature.Measure.Dilation
import Curvature.Measure.SpectralBounds
import Curvature.Parabolic.Background.Calculus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Compactness and calculus for harmonic chart limits

Part 3, Remark 17.34 (`st:harmonic-b:background`).

* (B2), (B3) give the metric quotient and uniform subsequence used for
  limits of pairwise distances. The latter also applies to the nine
  metric components on a compact ball.
* (B6) uses `GeometryBackground.mean_value` on any convex set,
  `smoothLocalInverse_of_linearEquiv` and `HarmonicBackground.contraction`.
  Here we specialize the derivative bound to a single segment.
* (B9) uses `GeometryBackground.chain`, `HarmonicBackground.bilinear`,
  `GeometryBackground.mixed_second`, `Sobolev.local_integration_by_parts`,
  `Sobolev.local_inner_ibp` and `Parabolic.smooth_transition`. Below we
  compute the translated dilation, its Jacobian and its substitution rule.
* (B10) keeps the same eigenbasis for the quadratic forms and determinant.
* (B13) specializes `HarmonicBackground.open_substitution` to an open chart.
-/

open Filter MeasureTheory Metric Set
open scoped BoundedContinuousFunction ContDiff ENNReal Matrix Topology

namespace Curvature.Harmonic.LimitBackground

/-- (B2). The map to the metric quotient preserves every distance. -/
theorem metric_quotient (P : Type*) [PseudoMetricSpace P] :
    Function.Surjective (SeparationQuotient.mk : P → SeparationQuotient P) ∧
    ∀ x y : P, dist (SeparationQuotient.mk x) (SeparationQuotient.mk y) = dist x y ∧
      (SeparationQuotient.mk x = SeparationQuotient.mk y ↔ dist x y = 0) := by
  refine ⟨SeparationQuotient.surjective_mk, fun x y => ⟨SeparationQuotient.dist_mk x y, ?_⟩⟩
  rw [← SeparationQuotient.dist_mk x y, dist_eq_zero]

/-- (B3). Pointwise equicontinuity suffices. The common closed ball can
have arbitrary centre, and the domain may be empty. -/
theorem uniform_subsequence {K Y : Type*} [MetricSpace K] [CompactSpace K]
    [MetricSpace Y] [ProperSpace Y] {f : ℕ → K → Y} {c : Y} {R : ℝ}
    (hc : ∀ n, Continuous (f n)) (hb : ∀ n x, f n x ∈ closedBall c R)
    (he : ∀ x, ∀ ε > 0, ∃ δ > 0, ∀ y, dist x y < δ → ∀ n, dist (f n x) (f n y) < ε) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ g : K → Y, Continuous g ∧
      TendstoUniformly (f ∘ σ) g atTop := by
  let F : ℕ → K →ᵇ Y := fun n => BoundedContinuousFunction.mkOfCompact ⟨f n, hc n⟩
  have hA : IsCompact (closure (range F)) := by
    refine BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall c R) _ ?_ ?_
    · rintro _ x ⟨n, rfl⟩
      exact hb n x
    · intro x
      refine Metric.equicontinuousAt_iff.mpr fun ε hε => ?_
      obtain ⟨δ, hδ, h⟩ := he x ε hε
      refine ⟨δ, hδ, fun y hy => ?_⟩
      rintro ⟨_, n, rfl⟩
      exact h y (by rwa [dist_comm]) n
  obtain ⟨g, _, σ, hσ, ht⟩ := hA.tendsto_subseq (x := F)
    (fun n => subset_closure (mem_range_self n))
  refine ⟨σ, hσ, g, g.continuous, Metric.tendstoUniformly_iff.mpr fun ε hε => ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn
  rw [dist_comm] at hn
  exact fun x => (BoundedContinuousFunction.dist_coe_le_dist (f := g) (g := F (σ n)) x).trans_lt hn

/-- (B6). Bound the full derivative only along the given segment. -/
theorem segment_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {a b : E} {C : ℝ}
    (hf : ∀ x ∈ segment ℝ a b, DifferentiableAt ℝ f x)
    (hd : ∀ x ∈ segment ℝ a b, ‖fderiv ℝ f x‖ ≤ C) :
    ‖f b - f a‖ ≤ C * ‖b - a‖ :=
  GeometryBackground.mean_value (convex_segment a b) hf hd
    (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)

section Affine

open HarmonicBackground (Three)

/-- (B9). Both directions of the same affine bijection are smooth. -/
theorem affine_diffeomorphism (b : Three) {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ z, dilationEquiv b hρ z = b + ρ • z) ∧
    (∀ x, (dilationEquiv b hρ).symm x = ρ⁻¹ • (x - b)) ∧
    ContDiff ℝ ∞ (dilationEquiv b hρ) ∧ ContDiff ℝ ∞ (dilationEquiv b hρ).symm := by
  refine ⟨fun _ => rfl, fun x => ?_, ?_, ?_⟩
  · change -(ρ⁻¹ • b) + ρ⁻¹ • x = _
    rw [smul_sub, sub_eq_add_neg, add_comm]
  · exact contDiff_const.add (contDiff_id.const_smul ρ)
  · exact contDiff_const.add (contDiff_id.const_smul ρ⁻¹)

/-- (B9). The Jacobian uses the forward map. -/
theorem affine_derivative (b : Three) (ρ : ℝ) (z : Three) :
    HasFDerivAt (fun y => b + ρ • y) (ρ • ContinuousLinearMap.id ℝ Three) z ∧
    (fderiv ℝ (fun y => b + ρ • y) z).det = ρ ^ 3 := by
  have hd : HasFDerivAt (fun y => b + ρ • y) (ρ • ContinuousLinearMap.id ℝ Three) z :=
    (ρ • ContinuousLinearMap.id ℝ Three).hasFDerivAt.const_add b
  refine ⟨hd, ?_⟩
  rw [hd.fderiv]
  change LinearMap.det (ρ • (LinearMap.id : Three →ₗ[ℝ] Three)) = _
  simp [LinearMap.det_smul, Three]

/-- (B9), (B13). No integrability assumption is needed. -/
theorem affine_substitution (b : Three) {ρ : ℝ} (hρ : 0 < ρ)
    {D : Set Three} (hD : MeasurableSet D) (g : Three → ℝ≥0∞) :
    (∫⁻ x in (fun z => b + ρ • z) '' D, g x) =
      ∫⁻ z in D, ENNReal.ofReal (ρ ^ 3) * g (b + ρ • z) := by
  have hd : DifferentiableOn ℝ (fun z => b + ρ • z) univ :=
    (affine_diffeomorphism b hρ).2.2.1.differentiable (by simp) |>.differentiableOn
  rw [HarmonicBackground.open_substitution isOpen_univ hD (subset_univ D) hd
    (dilationEquiv b hρ).injective.injOn]
  simp_rw [fun z => (affine_derivative b ρ z).2, abs_of_pos (pow_pos hρ 3)]

end Affine

/-- (B10). The unconditional eigenvector and determinant identities do
not require a positive lower bound, or even positive definiteness. -/
theorem symmetric_spectrum {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    ∃ (e : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) (l : Fin 3 → ℝ),
      (∀ j, A *ᵥ (e j).ofLp = l j • (e j).ofLp) ∧
      (∀ j, (e j).ofLp ⬝ᵥ A *ᵥ (e j).ofLp = l j) ∧
      A.det = ∏ j, l j ∧
      ∀ c C : ℝ, (∀ v : EuclideanSpace ℝ (Fin 3),
        c * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ A *ᵥ v.ofLp ∧ v.ofLp ⬝ᵥ A *ᵥ v.ofLp ≤ C * ‖v‖ ^ 2) →
        ∀ j, c ≤ l j ∧ l j ≤ C := by
  have ha := Matrix.isHermitian_iff_isSymm.mpr hA
  refine ⟨ha.eigenvectorBasis, ha.eigenvalues, ha.mulVec_eigenvectorBasis, fun j => ?_,
    ?_, fun c C => (spectral_bounds ha c C).mp⟩
  · simpa only [star_trivial, RCLike.re_to_real] using (ha.eigenvalues_eq j).symm
  · simpa using ha.det_eq_prod_eigenvalues

/-- (B13). Values of the extended integrand outside the chart target
are immaterial. Only forward regularity on the open source is used. -/
theorem chart_substitution {d : ℕ}
    (Y : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (hY : ContDiffOn ℝ 1 Y Y.source) {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : MeasurableSet D) (hs : D ⊆ Y.source) (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    (∫⁻ y in Y '' D, g y) = ∫⁻ x in D, ENNReal.ofReal |(fderiv ℝ Y x).det| * g (Y x) :=
  HarmonicBackground.open_substitution Y.open_source hD hs (hY.differentiableOn one_ne_zero) Y.injOn g

end Curvature.Harmonic.LimitBackground
