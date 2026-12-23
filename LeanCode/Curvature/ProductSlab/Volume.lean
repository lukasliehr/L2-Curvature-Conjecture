import Curvature.Optical.ReferenceCut.Volume
import Curvature.ProductSlab.Frame

/-!
# The spacetime measure of the normal product

For `st:fd156-1:product` and `st:fd156-1:faces`. In the global coordinates `(t,x)` the measure
`n dt dμ_t` has the density `n (det g)^{1/2}`, which is the density `|det 𝐠|^{1/2}` of the metric.
Integrals over a window are iterated integrals and single time slices are null.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock axis)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "S₃" => 𝓘(ℝ,Space)
local notation "b₃" => EuclideanSpace.basisFun (Fin 3) ℝ

namespace Window

variable {S : ℝ} (W : Window S)

/-- Lebesgue measure on the closed interval. -/
abbrev dt : Measure W.J := volume.comap Subtype.val

theorem lintegral_dt (F : ℝ → ℝ≥0∞) : ∫⁻ r : W.J, F r ∂W.dt = ∫⁻ r in Icc W.a W.b, F r :=
  lintegral_subtype_comap measurableSet_Icc F

theorem dt_univ : W.dt univ = ENNReal.ofReal (W.b - W.a) := by
  refine (Measure.comap_apply _ Subtype.val_injective
    (fun s hs => measurableSet_Icc.subtype_image hs) _ MeasurableSet.univ).trans ?_
  rw [image_univ,Subtype.range_val]
  exact Real.volume_Icc

instance : IsFiniteMeasure W.dt := ⟨by rw [dt_univ]; exact ENNReal.ofReal_lt_top⟩

theorem dt_singleton (r : W.J) : W.dt {r} = 0 := by
  refine (Measure.comap_apply _ Subtype.val_injective
    (fun s hs => measurableSet_Icc.subtype_image hs) _ (measurableSet_singleton r)).trans ?_
  exact (congrArg volume image_singleton).trans Real.volume_singleton

instance : NullSingletonClass W.dt := ⟨W.dt_singleton⟩

end Window

namespace Framed

variable {S : ℝ} (D : Framed S) (W : Window S)

/-- The density `(det g(t))^{1/2}` of the slices on a window. -/
def density (q : W.J × Space) : ℝ := sliceDensity (D.metric W) q

theorem slice_riemannian (r : W.J) : IsRiemannian S₃ (inducedField S₃ A (slice r) (D.metric W)) :=
  (D.slab W).slice_metric r

theorem density_continuous : Continuous (D.density W) :=
  sliceDensity_continuous (D.setting W).metric.toSmoothMetric

theorem density_pos (q : W.J × Space) : 0 < D.density W q :=
  sliceDensity_pos (D.slice_riemannian W) q

theorem n_continuous : Continuous (D.n W) := (Coarea.scalar_contMDiff (D.n_smooth W)).continuous

/-- The volume of a slice in its coordinates. -/
theorem μ_eq (r : W.J) : D.μ (D.time W r) =
    volume.withDensity fun x => ENNReal.ofReal (D.density W (r,x)) := by
  refine (slice_measure (D.riemannian (D.time W r))).trans ?_
  refine congrArg _ (funext fun x => congrArg ENNReal.ofReal ?_)
  change _ = CoordinateDensity.density (d := 3) (inducedField S₃ A (slice r) (D.metric W)) x
  rw [D.slice_metric W r]
  rfl

theorem slices_apply {s : Set (W.J × Space)} (hs : MeasurableSet s) (r : W.J) :
    (D.μ (D.time W r)).map (slice r) s =
      ∫⁻ x, s.indicator (fun q => ENNReal.ofReal (D.density W q)) (r,x) := by
  have hm : Measurable (slice r : Space → W.J × Space) := (slice_embedding r).continuous.measurable
  rw [Measure.map_apply hm hs,D.μ_eq W,withDensity_apply _ (hm hs),← lintegral_indicator (hm hs)]
  rfl

theorem slices_measurable : Measurable fun r : W.J => (D.μ (D.time W r)).map (slice r) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  rw [funext (D.slices_apply W hs)]
  exact ((D.density_continuous W).measurable.ennreal_ofReal.indicator hs).lintegral_prod_right'

theorem slices_eq : (W.dt.bind fun r => (D.μ (D.time W r)).map (slice r)) =
    (W.dt.prod volume).withDensity fun q => ENNReal.ofReal (D.density W q) := by
  ext s hs
  have hd := (D.density_continuous W).measurable.ennreal_ofReal
  rw [Measure.bind_apply hs (D.slices_measurable W).aemeasurable,withDensity_apply _ hs,
    ← lintegral_indicator hs,lintegral_prod _ (hd.indicator hs).aemeasurable]
  exact lintegral_congr (D.slices_apply W hs)

/-- The spacetime measure in the coordinates `(t,x)`. -/
theorem vol_eq : D.vol W = (W.dt.prod volume).withDensity
    fun q => ENNReal.ofReal (D.n W q * D.density W q) := by
  rw [vol,D.slices_eq W,← withDensity_mul _ (D.density_continuous W).measurable.ennreal_ofReal
    (D.n_continuous W).measurable.ennreal_ofReal]
  refine congrArg _ (funext fun q => ?_)
  rw [Pi.mul_apply,← ENNReal.ofReal_mul (D.density_pos W q).le,mul_comm]

/-- Integrals over a window are iterated integrals with `dV = n dt dμ_t`. -/
theorem lintegral_vol {F : W.J × Space → ℝ≥0∞} (hF : Measurable F) : (∫⁻ q, F q ∂D.vol W) =
    ∫⁻ r, ∫⁻ x, F (r,x) * ENNReal.ofReal (D.n W (r,x)) ∂D.μ (D.time W r) ∂W.dt := by
  have hn := (D.n_continuous W).measurable.ennreal_ofReal
  rw [vol,lintegral_withDensity_eq_lintegral_mul _ hn hF,
    Measure.lintegral_bind (D.slices_measurable W).aemeasurable (hn.mul hF).aemeasurable]
  refine lintegral_congr fun r => ?_
  rw [lintegral_map (hn.mul hF) (slice_embedding r).continuous.measurable]
  exact lintegral_congr fun x => mul_comm _ _

/-- Null sets of the spacetime measure are the null sets of `dt dx`. -/
theorem vol_absolutelyContinuous : D.vol W ≪ W.dt.prod volume := by
  rw [D.vol_eq W]
  exact withDensity_absolutelyContinuous _ _

/-- Every single time slice is null for the spacetime measure. -/
theorem vol_slice (r : ℝ) : D.vol W {q | q.1.val = r} = 0 := by
  refine D.vol_absolutelyContinuous W ?_
  by_cases hr : r ∈ Icc W.a W.b
  · have he : {q : W.J × Space | q.1.val = r} = {(⟨r,hr⟩ : W.J)} ×ˢ univ := by
      ext q
      exact ⟨fun h => ⟨Subtype.ext h,mem_univ _⟩,fun h => congrArg Subtype.val h.1⟩
    rw [he,Measure.prod_prod,W.dt_singleton,zero_mul]
  · have he : {q : W.J × Space | q.1.val = r} = ∅ :=
      eq_empty_of_forall_notMem fun q hq => hr (hq ▸ q.1.property)
    rw [he,measure_empty]

/-- The density is the one of the metric: `n (det g)^{1/2} = |det 𝐠(∂_α,∂_β)|^{1/2}`. -/
theorem density_metric (q : W.J × Space) : D.n W q * D.density W q =
    √|(Matrix.of fun i j => D.metric W q (coordinate (axis i) q) (coordinate (axis j) q)).det| := by
  have hd : 0 < (CoordinateDensity.matrix (d := 3) (D.g (D.time W q.1)) q.2).det := by
    have h := D.density_pos W q
    rw [density,sliceDensity,D.slice_metric W] at h
    exact Real.sqrt_pos.mp h
  have hb : (Matrix.of fun i j => D.metric W q (coordinate (axis i) q) (coordinate (axis j) q)) =
      Matrix.fromBlocks (Matrix.of fun _ _ => -(D.n W q) ^ 2) 0 0
        (CoordinateDensity.matrix (d := 3) (D.g (D.time W q.1)) q.2) := by
    have h₀ (w : Space) : D.g (D.time W q.1) q.2 0 w = 0 := by
      rw [map_zero]
      rfl
    have h₁ (w : Space) : D.g (D.time W q.1) q.2 w 0 = 0 := map_zero _
    ext i j
    rw [Matrix.of_apply,D.metric_form W,dι_coordinate,dι_coordinate]
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [axis,Sum.elim_inl,Sum.elim_inr,Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
        CoordinateDensity.matrix_apply,Matrix.of_apply,Matrix.zero_apply,mul_one,mul_zero,zero_add]
    · exact (congrArg (_ + ·) (h₀ 0)).trans (add_zero _)
    · exact h₀ _
    · exact h₁ _
    · exact congrArg₂ (fun v w => D.g (D.time W q.1) q.2 v w)
        (EuclideanSpace.basisFun_apply _ _ i) (EuclideanSpace.basisFun_apply _ _ j)
  rw [hb,Matrix.det_fromBlocks_zero₂₁,Matrix.det_unique,Matrix.of_apply,abs_mul,abs_neg,
    abs_of_nonneg (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (D.n_pos W q).le,
    abs_of_pos hd,density,sliceDensity,D.slice_metric W]
  rfl

end Framed
end Curvature.ProductSlab
