import Curvature.Geometry.MaximalSlab.Rescale

/-!
# Rescaling pointwise tensor lengths

The second form and the clock's logarithmic differential have spatial
norms. The curvature length uses the ambient observer form and the
ambient covariant four-tensor restricted only in its base point.

See `st:global-maximal:slab`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.MaximalSlab

open Harmonic (X volumeMeasure)
open Temporal (Leaf inclusion Orbit)

local notation "A" => 𝓡∂ 4
local notation "R" => 𝓘(ℝ,ℝ)
local notation "S" => 𝓘(ℝ,X)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField A M}
    {J : Time.Domain} {t : M → ℝ} {a b : ℝ} {o : DivCurl.TimeOrientation A g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : MaximalSlab g J t a b o)

namespace Level

variable {L : M → Prop} [ChartedSpace X (Subtype L)] [IsManifold 𝓘(ℝ,X) ∞ (Subtype L)]
    {hg : IsLorentzian A g} (H : Level hg t L)

def second (_H : Level hg t L) : BilinearField S (Subtype L) :=
  Hypersurface.secondForm S A hg.toSmoothMetric Subtype.val
    (fun p : Subtype L => normal A g t p.val)

def dlog (_H : Level hg t L) (p : Subtype L) : Tensor (TangentSpace S p) 0 1 :=
  (Tensor.oneFormEquiv _).symm
    (mvfderiv S (fun q : Subtype L => Real.log (lapse A g t q.val)) p).toLinearMap

def kLength (p : Subtype L) : ℝ := H.spatial.tensorNorm (Tensor.ofFormField H.second p)

def logLength (p : Subtype L) : ℝ := H.spatial.tensorNorm (H.dlog p)

end Level

def curvatureLength (p : M) : ℝ :=
  h.metric.observerNorm (normal_unit (h.timelike p)) (h.metric.jetTensor 0 p)

variable (c : ℝ) {r : ℝ} (hr : 0 < r)

theorem second_length (s : J) (p : Leaf J t s) :
    (h.level_scale c hr s).kLength p = r * (h.level s).kLength p := by
  let B := h.spacelike s
  have he : (h.level_scale c hr s).second = (B.rescale hr).k :=
    (h.scale_second c hr s).trans (B.second_scale hr).symm
  rw [Level.kLength,he,B.second_tensor_scale hr,Pi.smul_apply]
  exact second_norm_scale (h.level s).spatial hr (B.rescale hr).spatial _

theorem log_length (s : J) (p : Leaf J t s) :
    (h.level_scale c hr s).logLength p = r * (h.level s).logLength p := by
  have he : (h.level_scale c hr s).dlog p = (h.level s).dlog p := by
    unfold Level.dlog
    simp_rw [h.lapse_scale c hr]
  rw [Level.logLength,he]
  exact one_norm_scale (h.level s).spatial hr ((h.spacelike s).rescale hr).spatial _

theorem curvature_length (p : M) :
    letI := h.scaleCharts c hr
    letI := h.scaleManifold c hr
    (h.rescale c hr).curvatureLength p = r^2 * h.curvatureLength p := by
  letI := h.scaleCharts c hr
  letI := h.scaleManifold c hr
  let B := h.rescale c hr
  have H := Scaling.curvature_norm_scale h.metric hr B.metric (normal_unit (h.timelike p))
    (IsLorentzian.scaled_unit_on_fibre hr (normal_unit (h.timelike p)) (fun _ _ => rfl)) 0
  have he (v w : TangentSpace A p) (hv : ((r^2)⁻¹ • g) p v v = -1)
      (hw : ((r^2)⁻¹ • g) p w w = -1) (he : v = w) :
      B.metric.observerNorm hv (B.metric.jetTensor 0 p) =
      B.metric.observerNorm hw (B.metric.jetTensor 0 p) := by subst w; rfl
  exact (he _ _ _ _ (h.normal_scale c hr p)).trans H

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] in
include hr in
theorem fourth_scaling {Z : Type*} [MeasurableSpace Z] {μ ν : Measure Z}
    (hμ : ν = ENNReal.ofReal ((r^3)⁻¹) • μ)
    {f f' : Z → ℝ} (hf : ∀ x, f' x = r * f x) :
    eLpNorm f' 4 ν = ENNReal.ofReal (r ^ (1/4:ℝ)) * eLpNorm f 4 μ := by
  have he : f' = r • f := funext hf
  rw [he,hμ,eLpNorm_const_smul,Real.enorm_of_nonneg hr.le,
    eLpNorm_smul_measure_of_ne_top (by norm_num),smul_eq_mul,← mul_assoc]
  congr 1
  norm_num
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hr.le,← Real.rpow_neg_one,← Real.rpow_natCast,
    ← Real.rpow_mul hr.le,← Real.rpow_mul hr.le]
  congr 1
  nth_rw 1 [← Real.rpow_one r]
  rw [← Real.rpow_add hr]
  norm_num

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M] in
include hr in
theorem square_scaling {Z : Type*} [MeasurableSpace Z] {μ ν : Measure Z}
    (hμ : ν = ENNReal.ofReal ((r^3)⁻¹) • μ)
    {f f' : Z → ℝ} (hf : ∀ x, f' x = r^2 * f x) :
    (∫⁻ x, ENNReal.ofReal (f' x ^ 2) ∂ν) =
      ENNReal.ofReal r * (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ) := by
  simp_rw [hμ,hf,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← mul_assoc,← ENNReal.ofReal_mul (by positivity : 0 ≤ (r^3)⁻¹),
    show (r^3)⁻¹ * (r^2)^2 = r by field_simp]

end Curvature.MaximalSlab
