import Curvature.Optical.Buffer.LabelMeasures
import Curvature.Optical.Lapse.Trace.Array
import Curvature.Optical.PhaseSlab.AngularObjects

/-!
# Transverse integration on a buffer slice

For `st:fd093-1:connection`. In the transported label coordinates `(v,y)` of a slice the metric lies
between `A⁻²` and `A²`. The transverse trace inequality at `K = A²` therefore bounds the norm of an
array on a section by its slice norm and that of its derivative. The metric comparison bounds the
volume of a Euclidean ball.
-/

open Filter MeasureTheory Module Set Manifold
open scoped ENNReal ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.Buffer

open Angular (Space Sphere planeAt)
open AngularGeometry AngularGeometry.NormalSlab
open NormalizedPhase (AngularBasis label label_norm)
open Parabolic (spatialDeriv)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S Λ A : ℝ} {B : BufferSlab S Λ}

/-- The volume of a Euclidean ball in a slice is at most `8Λ^{3/2}r³`. -/
theorem BufferSlab.volume_ball_le (B : BufferSlab S Λ) {t : ℝ} (ht : t ∈ Icc 0 S) {r : ℝ}
    (hr : 0 ≤ r) : PhaseSlab.sliceVolume B.slab t (Metric.closedBall (0:Space) r) ≤
      ENNReal.ofReal (8 * Λ^(3/2:ℝ) * r^3) := by
  have hΛ := B.Λ_pos
  have hg := B.slab.riemannian t ht
  have h1 : PhaseSlab.sliceVolume B.slab t = CoordinateDensity.measure (B.slab.h t) :=
    (PhaseSlab.sliceVolume_eq B.slab (CoordinateDensity.basis 3) ht).trans
      (CoordinateDensity.volume_eq hg)
  have h2 := CoordinateDensity.measure_le hg.symm B.one_le_Λ
    (fun x v => ⟨B.lower t ht x v,B.upper t ht x v⟩) (Metric.closedBall (0:Space) r)
  rw [← h1,Measure.smul_apply,EuclideanSpace.volume_closedBall_fin_three,smul_eq_mul,
    ← ENNReal.ofReal_pow hr,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at h2
  refine h2.trans (ENNReal.ofReal_le_ofReal ?_)
  have h3 : (((3:ℕ):ℝ)/2) = 3/2 := by norm_num
  rw [h3]
  have hπ := Real.pi_le_four
  have hq : 0 ≤ Λ^(3/2:ℝ) * r^3 := by positivity
  nlinarith

namespace BufferSlab.Charts

variable (h : B.Charts A) {t : ℝ} (ht : t ∈ Icc 0 S) {θ : Sphere} (a : AngularBasis θ)
include h ht

theorem chart_contDiff : ContDiff ℝ ∞ fun z : ℝ × R₂ => B.chart a (t,z) :=
  (h.chart_smooth a).spatial ht

/-- Lebesgue measure of the labels is at most `A³` times the slice volume. -/
theorem volume_labels_le : ((volume : Measure ℝ).prod (volume : Measure R₂)).map
      (fun z => B.chart a (t,z)) ≤
    ENNReal.ofReal ((A^2)^(3/2:ℝ)) • PhaseSlab.sliceVolume B.slab t := by
  have hA : 0 < A := zero_lt_one.trans_le h.one_le
  have hm := (h.chart_contDiff ht a).continuous.measurable
  have h3 : (A^2)^(3/2:ℝ) = A^3 := by
    rw [← Real.rpow_natCast A 2,← Real.rpow_mul hA.le,← Real.rpow_natCast A 3]
    norm_num
  rw [h3,h.slice_volume a ht,← Measure.map_smul,← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine Measure.map_mono ?_ hm
  conv_lhs => rw [← withDensity_one (μ := (volume : Measure ℝ).prod (volume : Measure R₂))]
  refine withDensity_mono (.of_forall fun z => ?_)
  rw [Pi.one_apply,Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_mul (by positivity),
    ENNReal.one_le_ofReal]
  have hl := mul_le_mul_of_nonneg_left (h.volumeDensity_bounds a ht z).2.1
    (by positivity : 0 ≤ A^3)
  rwa [mul_inv_cancel₀ (by positivity)] at hl

/-- The area of a section is at most `A²` times Lebesgue measure of the labels. -/
theorem section_labels_le (v : ℝ) : PhaseSlab.sectionArea B.phase t v θ ≤
    ENNReal.ofReal (A^2) • (volume : Measure R₂).map fun y => B.chart a (t,(v,y)) := by
  have hm : Measurable fun y : R₂ => B.chart a (t,(v,y)) :=
    ((h.chart_contDiff ht a).continuous.comp
      (continuous_const.prodMk continuous_id)).measurable
  rw [h.section_area a ht v,← Measure.map_smul,← withDensity_const]
  exact Measure.map_mono (withDensity_mono (.of_forall fun y =>
    ENNReal.ofReal_le_ofReal (h.areaDensity_bounds a ht (v,y)).2.2)) hm

/-- The transverse curves have speed at most A. -/
theorem transverse_speed (s : ℝ) (y : R₂) :
    √(B.slab.slice (t,B.chart a (t,(s,y))) (spatialDeriv (B.chart a) (t,(s,y)) (1,0))
      (spatialDeriv (B.chart a) (t,(s,y)) (1,0))) ≤ A := by
  have hA : 0 ≤ A := zero_le_one.trans h.one_le
  have h1 := (h.labelForm_bounds a ht (s,y) (1,0)).2
  have h2 := label_norm a ((1:ℝ),(0:R₂))
  rw [h2] at h1
  refine Real.sqrt_le_iff.mpr ⟨hA,?_⟩
  refine h1.trans_eq ?_
  norm_num

/-- Transverse integration for an array u whose derivative is bounded by D in the slice metric:
`‖u‖²_{L²(P)} ≤ 2A⁶‖u‖₂‖D‖₂`. -/
theorem slice_trace {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {u : Space → W}
    (hu : ContDiff ℝ 1 u) {D : Space → ℝ} (hD : Measurable D)
    (hd : ∀ x w, ‖fderiv ℝ u x w‖ ≤ √(B.slab.slice (t,x) w w) * D x) (h0 : ∀ x, 0 ≤ D x)
    (hi : eLpNorm u 2 (PhaseSlab.sliceVolume B.slab t) < ⊤) (v : ℝ) :
    ∫⁻ x, ‖u x‖ₑ ^ (2:ℝ) ∂PhaseSlab.sectionArea B.phase t v θ ≤
      2 * ENNReal.ofReal (A^2) ^ 3 * eLpNorm u 2 (PhaseSlab.sliceVolume B.slab t) *
        eLpNorm D 2 (PhaseSlab.sliceVolume B.slab t) := by
  let a : AngularBasis θ := PhaseSlab.planeBasis θ
  have hc := h.chart_contDiff ht a
  have hs : ∀ y : R₂, ContDiff ℝ ∞ fun s : ℝ => B.chart a (t,(s,y)) := fun y =>
    hc.comp (contDiff_id.prodMk contDiff_const)
  have hA : 0 ≤ A := zero_le_one.trans h.one_le
  have hr : √(A^2) = A := Real.sqrt_sq hA
  have H := Lapse.array_trace (μ := PhaseSlab.sliceVolume B.slab t) (ν := (volume : Measure R₂))
    (Φ := fun z => B.chart a (t,z)) (σ := fun v => PhaseSlab.sectionArea B.phase t v θ)
    (u := u) (D := D) (K := A^2) (m := 2) (p := 2) (q := 2) hc.continuous.measurable
    (one_le_pow₀ h.one_le) (h.volume_labels_le ht a) (h.section_labels_le ht a)
    (Real.holderConjugate_iff.mpr (by norm_num)) le_rfl hu.continuous.norm.measurable
    (by norm_num; exact hi) hD.aemeasurable
    (fun y => hu.comp ((hs y).of_le (by simp))) (fun s y => by
      have hF : HasFDerivAt (fun z : ℝ × R₂ => B.chart a (t,z))
          (spatialDeriv (B.chart a) (t,(s,y))) (s,y) :=
        (hc.differentiable (by simp) (s,y)).hasFDerivAt
      have hl : HasDerivAt (fun s : ℝ => (s,y)) ((1:ℝ),(0:R₂)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
      have h1 : HasDerivAt (fun s : ℝ => B.chart a (t,(s,y)))
          (spatialDeriv (B.chart a) (t,(s,y)) (1,0)) s :=
        HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s,y)) s hF hl
      have h2 := ((hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s h1).deriv
      rw [hr]
      refine (congrArg norm h2).trans_le ((hd _ _).trans ?_)
      exact mul_le_mul_of_nonneg_right (h.transverse_speed ht a s y) (h0 _)) v
  norm_num [show (2:ℝ) - 1 = 1 by norm_num] at H
  exact_mod_cast H

end BufferSlab.Charts
end Curvature.Optical.Buffer
