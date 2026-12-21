import Curvature.DivCurl.CurvatureByData
import Curvature.Geometry.BorelNorm

/-!
# Ambient curvature jets on a maximal leaf

For `st:fd206-1:jets` restrict only the base point of each jet.
In any metric representative its next covariant derivative has
the newest slot first. The order-zero length agrees with the
adapted-frame curvature length of the div–curl estimates.
-/

open Filter Module MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.DivCurl.MaximalVacuum

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : M → N} {T : ∀ p : M, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := E) g j T o)

def W (a : ℕ) (p : M) : Tensor (TangentSpace J (j p)) 0 (4+a) :=
  h.ambient.jetTensor a (j p)

def WLength (a : ℕ) (p : M) : ℝ := h.ambient.observerNorm (h.unit p) (h.W a p)

section
omit [IsManifold 𝓘(ℝ, E) ∞ M]

theorem W_apply (a : ℕ) (p : M) :
    letI := tangent_finite J (j p)
    Tensor.covariantEquiv _ _ (h.W a p) = (h.ambient.jet a (j p)).toMultilinearMap := by
  letI := tangent_finite J (j p)
  rw [W,SmoothMetric.jetTensor,LinearEquiv.apply_symm_apply]

theorem W_succ (a : ℕ) {p : M} {q : N} {G : F → Chart.Form F} {U : Set F}
    (hG : MetricRepresentative J g q (j p) G U)
    (v : Fin (4+(a+1)) → TangentSpace J (j p)) :
    letI := tangent_finite J (j p)
    Tensor.covariantEquiv _ _ (h.W (a+1) p) v =
      Chart.covDeriv (Chart.christoffel G) (Chart.curvatureJet G a) (extChartAt J q (j p))
        (fun i => chartD J q (j p) (v i)) := by
  letI := tangent_finite J (j p)
  rw [h.W_apply,h.ambient.jet_eq h.atlas hG]
  rfl

theorem WLength_eq (a : ℕ) (p : M) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (c : Basis κ ℝ (TangentSpace J (j p))) :
    h.WLength a p = Real.sqrt (h.ambient.observerSq a (T p) c) := by
  letI := tangent_finite J (j p)
  change Real.sqrt (h.ambient.observerSquared (h.unit p) (h.W a p)) = _
  rw [h.ambient.observerSquared_covariant (h.unit p) c,h.W_apply]
  rfl

end

theorem WLength_zero : h.WLength 0 = h.ambientLength := by
  funext p
  letI := tangent_finite J (j p)
  exact (h.WLength_eq 0 p (finBasis ℝ _)).trans (h.ambientLength_eq (finBasis ℝ _)).symm

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem continuous_WLength (a : ℕ) : Continuous (h.WLength a) :=
  h.ambient.continuous_observerNorm_regular h.smooth.continuous h.unit
    (fun q => (h.normal_smooth q).continuousOn)
    (h.ambient.regular_jetTensor h.atlas (finBasis ℝ F) a)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ E)

def WSize (a : ℕ) (p : ℝ≥0∞) := h.spatial.scalarLp b p univ (h.WLength a)

theorem measurable_WLength (a : ℕ) :
    Measurable (α := h.spatial.spatialSpace b) (h.WLength a) :=
  h.spatial.spatialVolume_measurable b (h.continuous_WLength a).measurable

theorem WSize_zero (p : ℝ≥0∞) :
    h.WSize b 0 p = h.spatial.scalarLp b p univ h.ambientLength := by
  rw [WSize,h.WLength_zero]

end Curvature.DivCurl.MaximalVacuum
