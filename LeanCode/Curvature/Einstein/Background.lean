import Curvature.Einstein.Calculus
import Curvature.Einstein.Interval
import Curvature.Einstein.IntegralNorms
import Curvature.LinearAlgebra.Inertia
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Background results for the reduced Einstein equations

Remark 27.1 (`st:einstein-a:background`). The matrix, inverse, interval,
product and cutoff statements are supplied by the imported modules.
Here are the additional library specializations and the coordinate
change with ordinary derivatives on the open source.
-/

open Matrix MeasureTheory Set
open scoped ENNReal

namespace Curvature.Einstein

theorem equivalent_indices {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℝ E]
    [Module ℝ F] {Q : QuadraticForm ℝ E} {Q' : QuadraticForm ℝ F}
    (h : QuadraticMap.Equivalent Q Q') :
    sigPos Q = sigPos Q' ∧ sigNeg Q = sigNeg Q' :=
  ⟨h.sigPos_eq, h.sigNeg_eq⟩

/-- Write the spectral theorem in real transpose notation. -/
theorem real_spectral {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (ha : A.IsSymm) :
    ∃ (U : Matrix ι ι ℝ) (s : ι → ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      A = U * diagonal s * Uᵀ := by
  have hh := isHermitian_iff_isSymm.mpr ha
  refine ⟨hh.eigenvectorUnitary, hh.eigenvalues, ?_, ?_, ?_⟩
  · simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      hh.eigenvectorUnitary.property.1
  · simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      hh.eigenvectorUnitary.property.2
  · simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using
      hh.spectral_theorem

/-- Only the forward regularity of the diffeomorphism is needed.
All representatives outside their two chart domains are immaterial. -/
theorem coordinate_change {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) [μ.IsAddHaarMeasure] {X : OpenPartialHomeomorph E E}
    (hX : ContDiffOn ℝ 1 X X.source) (g : E → ℝ≥0∞) {f : E → F}
    (hf : IntegrableOn f X.target μ) :
    (∫⁻ y in X.target, g y ∂μ) =
      (∫⁻ x in X.source, ENNReal.ofReal |(fderiv ℝ X x).det| * g (X x) ∂μ) ∧
    IntegrableOn (fun x => |(fderiv ℝ X x).det| • f (X x)) X.source μ ∧
    (∫ y in X.target, f y ∂μ) = ∫ x in X.source, |(fderiv ℝ X x).det| • f (X x) ∂μ := by
  have h := Wave.jacobian_substitution μ X.open_source.measurableSet X.injOn
    (Wave.patch_derivative X.open_source hX Subset.rfl) g f
  rw [X.image_source_eq_target] at h
  exact ⟨h.2.1, h.2.2.1.mp hf, h.2.2.2⟩

/-- The nonnegative rule separately, allowing infinite integrals. -/
theorem coordinate_change_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {X : OpenPartialHomeomorph E E}
    (hX : ContDiffOn ℝ 1 X X.source) (g : E → ℝ≥0∞) :
    (∫⁻ y in X.target, g y ∂μ) =
      ∫⁻ x in X.source, ENNReal.ofReal |(fderiv ℝ X x).det| * g (X x) ∂μ :=
  (coordinate_change μ hX g (f := fun _ => (0 : ℝ)) integrableOn_zero).1

open scoped ContDiff in
theorem smooth_glue :
    ContDiff ℝ ∞ expNegInvGlue ∧
    (∀ s : ℝ, 0 < s → expNegInvGlue s = Real.exp (-1 / s)) ∧
    (∀ s : ℝ, s ≤ 0 → expNegInvGlue s = 0) := by
  refine ⟨expNegInvGlue.contDiff, fun s hs => ?_, fun _ hs => expNegInvGlue.zero_of_nonpos hs⟩
  simp [expNegInvGlue, not_le.mpr hs, div_eq_mul_inv]

theorem complete_Lp {S : Type*} [MeasurableSpace S] (μ : Measure S) (E : Type*)
    [NormedAddCommGroup E] [CompleteSpace E] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (Lp E p μ) ∧ ∀ u : Lp E p μ, ‖u‖ = lpNorm u p μ := by
  refine ⟨inferInstance, fun u => ?_⟩
  rw [Lp.norm_def, toReal_eLpNorm (Lp.memLp u).1]

theorem complete_square_sum {ι : Type*} (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, CompleteSpace (E i)] :
    CompleteSpace (lp E 2) ∧ ∀ u : lp E 2, ‖u‖ ^ 2 = ∑' i, ‖u i‖ ^ 2 := by
  refine ⟨inferInstance, fun u => ?_⟩
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (p := 2) (by norm_num) u

theorem compact_metric_sphere {X : Type*} [MetricSpace X] [ProperSpace X] (x : X) (r : ℝ) :
    IsCompact (Metric.sphere x r) := isCompact_sphere _ _

theorem compact_spheres (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ProperSpace E ∧ ∀ (x : E) (r : ℝ), IsCompact (Metric.sphere x r) :=
  ⟨FiniteDimensional.proper_real E, isCompact_sphere⟩

theorem compact_maximum {X : Type*} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
    (hne : K.Nonempty) {f : X → ℝ} (hf : ContinuousOn f K) :
    ∃ x ∈ K, ∀ y ∈ K, f y ≤ f x := by
  obtain ⟨x, hx, h⟩ := hk.exists_isMaxOn hne hf
  exact ⟨x, hx, fun _ hy => h hy⟩

end Curvature.Einstein
