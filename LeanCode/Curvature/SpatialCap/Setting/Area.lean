import Curvature.SpatialCap.Setting.Face
import Curvature.Bel.Phase.Patch

/-!
# Measures of spatial sections and full faces

Definition 128.1 (`st:spatial-cap:setting`), (C6) and (C8).
Parametrize each section by its last two plane coordinates and the
whole face by time and those two coordinates. The area weight is the
square root of the determinant of the induced metric. Restricting
the image measure to a closed section preserves the full rim.
-/

open Filter MeasureTheory Metric Module Set
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.SpatialCap
open Bel (ChartPoint ChartSpace ChartSmooth)
open Harmonic (X)
open ScalarRegion (column areaWeight timeAxis)
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,X)

namespace Face

open Bel.Phase (Plane split)
variable {p : Parameters} {C : Cylinder p} (H : Face C)

def parameter (s : ℝ) (u : Plane) := (H.y s).symm (split (H.v,u))

def chart (z : ℝ × Plane) : ChartPoint := (z.1,H.parameter z.1 z.2)

def strip : Set (ℝ × Plane) := times ×ˢ univ

theorem image {s : ℝ} (hs : s ∈ times) : range (H.parameter s) = H.sectionAt s := by
  ext x
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨⟨hs,trivial⟩,?_⟩
    dsimp only [parameter]
    rw [Diffeomorph.apply_symm_apply]
    simp [split,Bel.LevelCoordinate.insert]
  · intro hx
    refine ⟨(split.symm (H.y s x)).2,?_⟩
    have he : (split.symm (H.y s x)).1 = H.v := hx.2
    rw [parameter,← he,Prod.mk.eta,ContinuousLinearEquiv.apply_symm_apply,
      Diffeomorph.symm_apply_apply]

theorem chart_smooth : ContDiffOn ℝ ∞ H.chart strip := by
  have hc : ContDiff ℝ ∞ (fun w : ℝ × Plane => (w.1,split (H.v,w.2))) :=
    contDiff_fst.prodMk (split.contDiff.comp (contDiff_const.prodMk contDiff_snd))
  exact contDiffOn_fst.prodMk
    (H.inverse.smoothOn.comp hc.contDiffOn fun _ hw => ⟨hw.1,trivial⟩)

theorem chart_in : MapsTo H.chart strip slab := fun _ hz => ⟨hz.1,trivial⟩

def gram (z : ℝ × Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => C.slice (H.chart z)
    (fderiv ℝ (H.parameter z.1) z.2 (axis i)) (fderiv ℝ (H.parameter z.1) z.2 (axis j))

def weight (z : ℝ × Plane) := √(H.gram z).det

def area (s : ℝ) : Measure X :=
  (volume.withDensity fun u => ENNReal.ofReal (H.weight (s,u))).map (H.parameter s)

def measure : Measure ChartPoint :=
  ((volume.restrict strip).withDensity fun z => ENNReal.ofReal (H.weight z)).map H.chart

private theorem slot {z : ℝ × Plane} (hz : z ∈ strip) (i : Fin 2) :
    fderivWithin ℝ H.chart strip z (0,axis i) =
      (0,fderiv ℝ (H.parameter z.1) z.2 (axis i)) := by
  let f : Plane → ℝ × Plane := fun y => (z.1,y)
  have he : HasFDerivAt f (ContinuousLinearMap.inr ℝ ℝ Plane) z.2 :=
    (hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id _)
  have hp := (H.chart_smooth.differentiableOn (by simp) _ hz).hasFDerivWithinAt
  have hh := hp.comp_hasFDerivAt (f := f) z.2 he (.of_forall fun _ => ⟨hz.1,trivial⟩)
  have hd : DifferentiableAt ℝ (H.parameter z.1) z.2 :=
    (ContinuousLinearMap.snd ℝ ℝ X).differentiableAt.comp _ hh.differentiableAt
  have hv := (hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk hd.hasFDerivAt
  exact DFunLike.congr_fun (hh.unique hv) (axis i)

theorem weight_continuous : ContinuousOn H.weight strip := by
  have hu : UniqueDiffOn ℝ strip :=
    (uniqueDiffOn_Icc (by norm_num : (-1:ℝ) < 0)).prod uniqueDiffOn_univ
  have hd := H.chart_smooth.continuousOn_fderivWithin hu (by simp)
  have hg := C.smoothg.smoothOn.continuousOn.comp H.chart_smooth.continuousOn H.chart_in
  have he (i j : Fin 2) : ContinuousOn (fun z => H.gram z i j) strip := by
    refine ((hg.clm_apply (hd.clm_apply (continuousOn_const (c := (0,axis i))))).clm_apply
      (hd.clm_apply (continuousOn_const (c := (0,axis j))))).congr ?_
    intro z hz
    dsimp only [Function.comp_apply]
    rw [H.slot hz,H.slot hz]
    rfl
  apply ContinuousOn.sqrt
  simp only [Matrix.det_apply']
  exact continuousOn_finsetSum _ fun _ _ => continuousOn_const.mul
    (continuousOn_finsetProd _ fun _ _ => he _ _)

theorem parameter_continuous (s : ℝ) : Continuous (H.parameter s) :=
  (H.y s).symm.continuous.comp (split.continuous.comp (continuous_const.prodMk continuous_id))

theorem area_integral {s : ℝ} (hs : s ∈ times) {f : X → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, f x ∂H.area s) =
      ∫⁻ u, ENNReal.ofReal (H.weight (s,u)) * f (H.parameter s u) := by
  have hw : Continuous (fun u => H.weight (s,u)) :=
    H.weight_continuous.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hs,trivial⟩)
  rw [area,lintegral_map hf (H.parameter_continuous s).measurable]
  exact lintegral_withDensity_eq_lintegral_mul _ hw.measurable.ennreal_ofReal
    (hf.comp (H.parameter_continuous s).measurable)

theorem measure_integral {f : ChartPoint → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂H.measure) = ∫⁻ s in times, ∫⁻ x, f (s,x) ∂H.area s := by
  have hm : MeasurableSet strip := measurableSet_Icc.prod MeasurableSet.univ
  have hc := H.chart_smooth.continuousOn.aemeasurable (μ := volume) hm
  have hw := (H.weight_continuous.aemeasurable (μ := volume) hm).ennreal_ofReal
  rw [measure,lintegral_map' hf.aemeasurable (hc.mono_ac (withDensity_absolutelyContinuous _ _)),
    lintegral_withDensity_eq_lintegral_mul₀ hw (g := fun z => f (H.chart z))
      (hf.comp_aemeasurable hc)]
  refine (setLIntegral_prod (μ := volume) (ν := volume) (s := times)
    (t := (univ : Set Plane)) _ (hw.mul (hf.comp_aemeasurable hc))).trans ?_
  apply setLIntegral_congr_fun measurableSet_Icc
  intro s hs
  rw [Measure.restrict_univ]
  exact (H.area_integral (f := fun x => f (s,x)) hs
    (hf.comp (measurable_const.prodMk measurable_id))).symm

end Face
end Curvature.SpatialCap
