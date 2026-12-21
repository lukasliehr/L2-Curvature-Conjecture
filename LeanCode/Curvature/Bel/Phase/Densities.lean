import Curvature.Bel.Phase.Screen

/-!
# Geometric interpretation of the two optical densities

For `st:fd021-1:phase`, identify the two measures in the full
time-slice formula with the transverse volume and the induced
two-dimensional area, respectively.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel.Phase

private theorem weighted_chart {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] {L : Cuts.Level n V}
    (C : L.Param) {O : Set V} (ho : MeasurableSet O) {w : V → ℝ} (hw : ContinuousOn w O)
    {f : V → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p in C.e.target, f p ∂(L.σ.restrict O).withDensity (fun p => ENNReal.ofReal (w p))) =
      ∫⁻ y in C.Y, ENNReal.ofReal (C.density y) *
        O.indicator (fun p => ENNReal.ofReal (w p) * f p) (C.X y) := by
  let k := fun p => ENNReal.ofReal (w p) * f p
  have hm : Measurable (O.indicator k) :=
    measurable_indicator ho (hw.restrict.measurable.ennreal_ofReal.mul (hf.comp measurable_subtype_coe))
  rw [← lintegral_sigma C hm,lintegral_indicator ho,
    restrict_withDensity C.e.open_target.measurableSet,Measure.restrict_restrict C.e.open_target.measurableSet,
    Measure.restrict_restrict ho,inter_comm]
  exact lintegral_withDensity_eq_lintegral_mul₀
    ((hw.mono inter_subset_left).aemeasurable (ho.inter C.e.open_target.measurableSet)).ennreal_ofReal
    hf.aemeasurable

variable {R : Region} {P : Phase R} {v : ℝ} {f : ChartPoint → ℝ≥0∞}

open scoped Classical in
theorem measure_chart (A : (P.ambient v).Param) (hf : Measurable f) :
    (∫⁻ p in A.e.target, f p ∂P.measure v) =
      ∫⁻ y in A.Y, if h : A.X y ∈ R.O then
        ENNReal.ofReal (BoundaryAlgebra.weight (R.flat h) (R.T (A.X y)) (A.tangent y)) * f (A.X y)
      else 0 := by
  rw [measure,weighted_chart A (measurable_O R) P.weight_continuous hf]
  apply setLIntegral_congr_fun A.openY.measurableSet
  intro y hy
  dsimp only
  split
  · rename_i h
    rw [indicator_of_mem h,transverse_density A hy h,mul_comm (_ / _) (A.density _),
      ENNReal.ofReal_mul (A.density_pos hy).le,mul_assoc]
  · rename_i h
    rw [indicator_of_notMem h,mul_zero]

namespace Patch

open Sobolev (axis)

variable (C : Patch P v) {t : ℝ} {y : Plane}

def slice (t : ℝ) (y : Plane) := (t,(C.spatialParam t).X y)

theorem slice_eq (hy : (t,y) ∈ C.Y) :
    C.slice t y = C.ambientParam.X (split (t,y)) := by
  rw [C.ambientParam_X,ContinuousLinearEquiv.symm_apply_apply]
  exact Prod.ext (C.X_time (y := (t,y)) hy).symm rfl

theorem slice_derivative (hy : (t,y) ∈ C.Y) (i : Fin 2) :
    fderiv ℝ (C.slice t) y (axis i) =
      C.ambientParam.tangent (split (t,y)) i.succ := by
  let B (z : Plane) : ChartPoint := (0,split (t,z))
  have hs : split (t,y) ∈ C.ambientParam.Y := by
    rw [C.ambientParam_Y,mem_preimage,ContinuousLinearEquiv.symm_apply_apply]; exact hy
  have hd := (C.ambientParam.smooth.contDiffAt
    (C.ambientParam.e.open_source.mem_nhds (C.ambientParam.zero_mem hs))).differentiableAt (by simp)
  have he : C.slice t =ᶠ[𝓝 y] C.ambientParam.e ∘ B :=
    ((C.spatialParam t).openY.eventually_mem hy).mono fun _ hz => C.slice_eq hz
  have hr : HasFDerivAt (fun z : Plane => (t,z)) (ContinuousLinearMap.inr ℝ ℝ Plane) y :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have hb := (hasFDerivAt_const (0:ℝ) y).prodMk (split.hasFDerivAt.comp y hr)
  have ha : split (0,axis i) = axis i.succ := by
    ext j; cases j using Fin.cases <;> simp [split,LevelCoordinate.insert,axis,Pi.single_apply]
  rw [he.fderiv_eq]
  refine (DFunLike.congr_fun (hd.hasFDerivAt.comp y hb).fderiv (axis i)).trans ?_
  exact congrArg (fun z => fderiv ℝ C.ambientParam.e (0,split (t,y)) (0,z)) ha

def inducedArea (t : ℝ) (y : Plane) : ℝ :=
  Real.sqrt (Matrix.of fun i j : Fin 2 => R.g (C.slice t y)
    (fderiv ℝ (C.slice t) y (axis i)) (fderiv ℝ (C.slice t) y (axis j))).det

theorem area_column (hy : (t,y) ∈ C.Y) (hp : C.slice t y ∈ R.O) :
    (C.spatialParam t).density y *
      (R.density (C.slice t y) / P.b (C.slice t y) / R.n (C.slice t y)) =
      C.inducedArea t y := by
  have hs : split (t,y) ∈ C.ambientParam.Y := by
    rw [C.ambientParam_Y,mem_preimage,ContinuousLinearEquiv.symm_apply_apply]; exact hy
  rw [C.slice_eq hy] at hp
  have he := (transverse_density C.ambientParam hs hp).symm.trans (C.area_factor hs hp)
  simp only [inducedArea,C.slice_eq hy,C.slice_derivative hy,C.density_eq t y hy]
  rw [← mul_div_assoc,mul_comm,he,mul_div_cancel_left₀ _ (R.lapse _ hp).1.ne']
  rfl

theorem area_chart (t : ℝ) (hf : Measurable f) :
    (∫⁻ p in C.e.target, f p ∂P.area t v) =
      ∫⁻ y in (C.spatialParam t).Y, R.O.indicator
        (fun _ => ENNReal.ofReal (C.inducedArea t y) * f (C.slice t y)) (C.slice t y) := by
  let X := fun x : ChartSpace => (t,x)
  have hx : MeasurableEmbedding X := measurableEmbedding_prodMk_left _
  have hc : Continuous X := continuous_const.prodMk continuous_id
  have hw : ContinuousOn (fun x => R.density (t,x) / P.b (t,x) / R.n (t,x))
      (R.spatialSlice t) := (P.weight_continuous.comp hc.continuousOn (fun _ h => h)).div
    (R.smoothn.smoothOn.continuousOn.comp hc.continuousOn (fun _ h => h))
    (fun _ h => (R.lapse _ h).1.ne')
  rw [area,Measure.restrict_map hx.measurable C.e.open_target.measurableSet,hx.lintegral_map]
  refine (weighted_chart (C.spatialParam t) (R.toShape.spatialSlice_open R.openW t).measurableSet
    hw (hf.comp hx.measurable)).trans ?_
  apply setLIntegral_congr_fun (C.spatialParam t).openY.measurableSet
  intro y hy
  dsimp only
  by_cases hp : C.slice t y ∈ R.O
  · rw [indicator_of_mem (show (C.spatialParam t).X y ∈ R.spatialSlice t from hp),
      indicator_of_mem hp,← mul_assoc,← ENNReal.ofReal_mul ((C.spatialParam t).density_pos hy).le]
    exact congrArg (fun r => ENNReal.ofReal r * f (C.slice t y)) (C.area_column hy hp)
  · rw [indicator_of_notMem (show (C.spatialParam t).X y ∉ R.spatialSlice t from hp),
      indicator_of_notMem hp,mul_zero]

end Patch
end Curvature.Bel.Phase
