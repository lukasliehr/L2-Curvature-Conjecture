import Curvature.Optical.Lapse.Leaf.Norms
import Curvature.Optical.Lapse.Trace.Geometry

/-!
# The measure on a transported family of planes

For `st:fd109-1:lapse-traces`. A smooth family of global charts of the leaves over an interval gives
planes `P_t` with the induced area. The measure `dt dA_t` on the union of the planes is the image of
the product of Lebesgue measures with the area density. Its second norm is the iterated one.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse.Data

open Framed (regular)
open AngularGeometry.NormalSlab (slice_deriv)
open Bel (ChartPoint)
open Bel.Phase (Plane split)
open ChartData (plane plane_smooth plane_form plane_spatial)
open Harmonic (X)
open SpatialCap (Comparable)

local notation "S" => 𝓘(ℝ,X)
local notation "S₂" => 𝓘(ℝ,Plane)

/-- A smooth family of diffeomorphisms of `ℝ × ℝ²` onto the leaves over `[s₀,s₁]`, a singleton
allowed, in which the induced metric is comparable with the Euclidean one. The coordinates of
`ℝ × ℝ²` are written in `ℝ³` through `split`, as in the trace lemma. -/
structure ChartFamily {s Λ η : ℝ} (B : Data s Λ η) (K s₀ s₁ : ℝ) where
  lower : 0 ≤ s₀
  order : s₀ ≤ s₁
  upper : s₁ ≤ s
  map : ℝ → X ≃ₘ^∞⟮S,S⟯ X
  smooth : ContDiffOn ℝ ∞ (fun z : ℝ × X => map z.1 z.2) (Icc s₀ s₁ ×ˢ univ)
  comparable : ∀ t ∈ Icc s₀ s₁, ∀ x,
    Comparable K (inducedField S S (map t) (B.leafMetric t) x)

/-- The coordinates `split` of `ℝ × ℝ²` are isometric for the Euclidean metric `e`. -/
theorem norm_split_sq (z : ℝ × Plane) : ‖split z‖ ^ 2 = z.1 ^ 2 + ‖z.2‖ ^ 2 := by
  have h₀ : split z 0 = z.1 := Fin.insertNth_apply_same (α := fun _ => ℝ) 0 z.1 z.2.ofLp
  have h (i : Fin 2) : split z i.succ = z.2 i :=
    Fin.insertNth_apply_succAbove (α := fun _ => ℝ) 0 z.1 z.2.ofLp i
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]
  rw [Fin.sum_univ_succ,h₀]
  simp only [h]

theorem lift_continuous (v : ℝ) : Continuous fun z : ℝ × Plane => ((z.1,split (v,z.2)) : ℝ × X) :=
  continuous_fst.prodMk (split.continuous.comp (continuous_const.prodMk continuous_snd))

namespace ChartFamily

variable {s Λ η K s₀ s₁ : ℝ} {B : Data s Λ η} (Φ : B.ChartFamily K s₀ s₁) (v : ℝ) {t : ℝ}

include Φ in
theorem mem (ht : t ∈ Icc s₀ s₁) : t ∈ Icc 0 s :=
  ⟨Φ.lower.trans ht.1,ht.2.trans Φ.upper⟩

/-- The density of the induced area of the plane `P_t` in its coordinates. -/
def density (z : ℝ × Plane) : ℝ := CoordinateDensity.density (d := 2)
  (inducedField S₂ S (plane (Φ.map z.1) v) (B.leafMetric z.1)) z.2

/-- The induced area measure of the plane `P_t`, as a measure on the leaf. -/
def area (t : ℝ) : Measure X :=
  (volume.withDensity fun u => ENNReal.ofReal (Φ.density v (t,u))).map (plane (Φ.map t) v)

/-- The coordinates of the family of planes. -/
def point (z : ℝ × Plane) : ChartPoint := (z.1,plane (Φ.map z.1) v z.2)

/-- The measure `dt dA_t` on the family of planes over `[s₀,s₁]`, as a measure on the slab. -/
def sheet : Measure ChartPoint :=
  (((volume.restrict (Icc s₀ s₁)).prod volume).withDensity
    fun z => ENNReal.ofReal (Φ.density v z)).map (Φ.point v)

theorem area_eq (ht : t ∈ Icc s₀ s₁) :
    Φ.area v t = ChartData.area (B.leaf_riemannian (Φ.mem ht)) (Φ.map t) v :=
  congrArg (Measure.map (plane (Φ.map t) v)) (CoordinateDensity.volume_eq (d := 2)
    (plane_spatial (B.leaf_riemannian (Φ.mem ht)) (Φ.map t) v)).symm

theorem slice_density (ht : t ∈ Icc s₀ s₁) : Continuous fun u => Φ.density v (t,u) :=
  (CoordinateDensity.density_smooth (d := 2)
    (plane_spatial (B.leaf_riemannian (Φ.mem ht)) (Φ.map t) v)).continuous

theorem point_continuous : ContinuousOn (Φ.point v) (Icc s₀ s₁ ×ˢ univ) :=
  continuous_fst.continuousOn.prodMk (Φ.smooth.continuousOn.comp (lift_continuous v).continuousOn
    fun _ hz => ⟨hz.1,mem_univ _⟩)

section Regular
variable (h : s₀ < s₁)
include h

theorem map_deriv {z : ℝ × X} (hz : z ∈ Icc s₀ s₁ ×ˢ (univ : Set X)) :
    mfderiv S S (Φ.map z.1) z.2 = (fderivWithin ℝ (fun z : ℝ × X => Φ.map z.1 z.2)
      (Icc s₀ s₁ ×ˢ univ) z).comp (.inr ℝ ℝ X) := by
  have hd := slice_deriv (J := Time.Domain.closedInterval h) (E := X) (z := z) hz.1
    (Φ.smooth.differentiableOn (by simp) z hz)
  exact (mfderiv_eq_fderiv (f := Φ.map z.1)).trans hd.fderiv

theorem density_continuous : ContinuousOn (Φ.density v) (Icc s₀ s₁ ×ˢ univ) := by
  let Ψ (z : ℝ × X) := Φ.map z.1 z.2
  let D (z : ℝ × Plane) := fderivWithin ℝ Ψ (Icc s₀ s₁ ×ˢ univ) (z.1,split (v,z.2))
  have hD : ContinuousOn D (Icc s₀ s₁ ×ˢ univ) :=
    (Φ.smooth.continuousOn_fderivWithin (ClosedData.unique h) (by simp)).comp
      (lift_continuous v).continuousOn fun _ hz => ⟨hz.1,mem_univ _⟩
  have hg : ContinuousOn (fun z => B.g (Φ.point v z)) (Icc s₀ s₁ ×ˢ univ) :=
    (regular B.smooth_g).continuousOn.comp (Φ.point_continuous v)
      fun z hz => ⟨Φ.mem hz.1,mem_univ _⟩
  let w (i : Fin 2) : ℝ × X := (0,split (0,EuclideanSpace.single i 1))
  let E (i j : Fin 2) (z : ℝ × Plane) := CoordinateDensity.matrix (d := 2)
    (inducedField S₂ S (plane (Φ.map z.1) v) (B.leafMetric z.1)) z.2 i j
  have hE (i j : Fin 2) : ContinuousOn (E i j) (Icc s₀ s₁ ×ˢ univ) := by
    have hw (l : Fin 2) : ContinuousOn (fun z => D z (w l)) (Icc s₀ s₁ ×ˢ univ) :=
      hD.clm_apply continuousOn_const
    refine ContinuousOn.congr ((hg.clm_apply (hw i)).clm_apply (hw j)) fun z hz => ?_
    have hz' : (z.1,split (v,z.2)) ∈ Icc s₀ s₁ ×ˢ (univ : Set X) := ⟨hz.1,mem_univ _⟩
    refine (CoordinateDensity.matrix_apply (d := 2) _ z.2 i j).trans
      ((plane_form (Φ.map z.1) (B.leafMetric z.1) v z.2 _ _).trans ?_)
    have hm := Φ.map_deriv h hz'
    change B.g (z.1,Φ.map z.1 (split (v,z.2))) (mfderiv S S (Φ.map z.1) (split (v,z.2)) _)
      (mfderiv S S (Φ.map z.1) (split (v,z.2)) _) = _
    rw [hm]
    rfl
  refine (((hE 0 0).mul (hE 1 1)).sub ((hE 0 1).mul (hE 1 0))).sqrt.congr fun z _ => ?_
  exact congrArg Real.sqrt (Matrix.det_fin_two _)

end Regular

private theorem product_eq : (volume.restrict (Icc s₀ s₁)).prod (volume : Measure Plane) =
    (volume.prod volume).restrict (Icc s₀ s₁ ×ˢ univ) := by
  rw [← Measure.prod_restrict,Measure.restrict_univ]

private theorem aemeasurable_of {F : Type*} [TopologicalSpace F] [MeasurableSpace F] [BorelSpace F]
    {f : ℝ × Plane → F} (hf : ContinuousOn f (Icc s₀ s₁ ×ˢ univ)) :
    AEMeasurable f ((volume.restrict (Icc s₀ s₁)).prod (volume : Measure Plane)) := by
  rw [product_eq]
  exact hf.aemeasurable (measurableSet_Icc.prod MeasurableSet.univ)

theorem point_measurable :
    AEMeasurable (Φ.point v) ((volume.restrict (Icc s₀ s₁)).prod (volume : Measure Plane)) :=
  aemeasurable_of (Φ.point_continuous v)

private theorem interval_zero (h : s₀ = s₁) : volume.restrict (Icc s₀ s₁) = 0 := by
  rw [Measure.restrict_eq_zero,h,Icc_self,Real.volume_singleton]

/-- The measure of a singleton family is zero. -/
theorem sheet_singleton (h : s₀ = s₁) : Φ.sheet v = 0 := by
  rw [sheet,interval_zero h,Measure.zero_prod,withDensity_zero_left,Measure.map_zero]

/-- The measure `dt dA_t` integrates Borel functions over the planes and then in time. -/
theorem sheet_lintegral {F : ChartPoint → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂Φ.sheet v = ∫⁻ t in Icc s₀ s₁, ∫⁻ x, F (t,x) ∂Φ.area v t := by
  rcases Φ.order.eq_or_lt with h | h
  · rw [Φ.sheet_singleton v h,interval_zero h,lintegral_zero_measure,lintegral_zero_measure]
  have hd : AEMeasurable (fun z => ENNReal.ofReal (Φ.density v z))
      ((volume.restrict (Icc s₀ s₁)).prod (volume : Measure Plane)) :=
    (aemeasurable_of (Φ.density_continuous v h)).ennreal_ofReal
  have hp := Φ.point_measurable v
  have hc : AEMeasurable (fun z => F (Φ.point v z))
      ((volume.restrict (Icc s₀ s₁)).prod (volume : Measure Plane)) := hF.comp_aemeasurable hp
  rw [sheet,lintegral_map' hF.aemeasurable (hp.mono_ac (withDensity_absolutelyContinuous _ _)),
    lintegral_withDensity_eq_lintegral_mul₀ hd hc,lintegral_prod _ (hd.mul hc)]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have hm : Measurable (plane (Φ.map t) v) := (plane_smooth (Φ.map t) v).continuous.measurable
  have hs : Measurable fun x : X => F (t,x) := hF.comp measurable_prodMk_left
  have hr : Measurable fun u : Plane => F (t,plane (Φ.map t) v u) := hs.comp hm
  change _ = ∫⁻ x, F (t,x) ∂(Measure.map (plane (Φ.map t) v) _)
  rw [lintegral_map hs hm,lintegral_withDensity_eq_lintegral_mul _
    (Φ.slice_density v ht).measurable.ennreal_ofReal hr]
  rfl

theorem sheet_mem : ∀ᵐ z ∂Φ.sheet v, z ∈ (Icc s₀ s₁ ×ˢ univ : Set ChartPoint) := by
  have hp := (Φ.point_measurable v).mono_ac (withDensity_absolutelyContinuous _
    fun z => ENNReal.ofReal (Φ.density v z))
  refine (ae_map_iff hp (measurableSet_Icc.prod MeasurableSet.univ)).mpr
    ((withDensity_absolutelyContinuous _ _).ae_le ?_)
  rw [product_eq]
  exact (ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)).mono
    fun z hz => ⟨hz.1,mem_univ _⟩

/-- The norm for the measure `dt dA_t` is the iterated norm. -/
theorem sheet_norm {f : ChartPoint → ℝ} (hf : ContinuousOn f (Icc s₀ s₁ ×ˢ univ)) {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hp : p ≠ ⊤) : eLpNorm f p (Φ.sheet v) =
      eLpNorm (fun t => eLpNorm (fun x => f (t,x)) p (Φ.area v t)) p
        (volume.restrict (Icc s₀ s₁)) := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  let Q : Set ChartPoint := Icc s₀ s₁ ×ˢ univ
  have hQ : MeasurableSet Q := measurableSet_Icc.prod MeasurableSet.univ
  let N (z : ChartPoint) := ‖f z‖ₑ ^ p.toReal
  have hF : Measurable (Q.indicator N) := by
    classical
    rw [← piecewise_eq_indicator]
    exact ContinuousOn.measurable_piecewise
      (ENNReal.continuous_rpow_const.comp_continuousOn hf.enorm) continuousOn_const hQ
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp,eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp]
  refine congrArg (· ^ (1 / p.toReal)) ?_
  have h₁ : ∫⁻ z, ‖f z‖ₑ ^ p.toReal ∂Φ.sheet v = ∫⁻ z, Q.indicator N z ∂Φ.sheet v :=
    lintegral_congr_ae ((Φ.sheet_mem v).mono fun z hz => (indicator_of_mem (s := Q) hz N).symm)
  rw [h₁,Φ.sheet_lintegral v hF]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  have h₂ (x : X) : Q.indicator N (t,x) = ‖f (t,x)‖ₑ ^ p.toReal :=
    indicator_of_mem (s := Q) (a := (t,x)) ⟨ht,mem_univ _⟩ N
  simp only [h₂]
  rw [enorm_eq_self,eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp,← ENNReal.rpow_mul,
    one_div_mul_cancel hr.ne',ENNReal.rpow_one]

end ChartFamily
end Curvature.Optical.Lapse.Data
