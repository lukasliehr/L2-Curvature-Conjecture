import Curvature.SpatialCap.Setting.Norms
import Curvature.SpatialCap.Setting.Area

/-!
# Reference cylinder and comparison region

Definition 128.1 (`st:spatial-cap:setting`). The index type of full
faces need not be finite or nonempty. Every object in the setting
uses the same cylinder. The volume formula includes the lapse, while
the integral on a full face uses time times induced area.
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

structure Setting (p : Parameters) (ι : Type*) where
  cylinder : Cylinder p
  region : Region cylinder
  faces : ι → Face cylinder
  small : cylinder.Small

variable {p : Parameters}

theorem Cylinder.density_continuous (C : Cylinder p) : ContinuousOn C.ρ slab := by
  apply ContinuousOn.sqrt
  simp only [Matrix.det_apply',Matrix.of_apply]
  exact continuousOn_finsetSum _ fun _ _ => continuousOn_const.mul
    (continuousOn_finsetProd _ fun _ _ =>
      (C.smoothg.smoothOn.continuousOn.clm_apply continuousOn_const).clm_apply continuousOn_const)

theorem Cylinder.volume_integral (C : Cylinder p) {f : ChartPoint → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ z, f z ∂C.dV) = ∫⁻ s in times, ∫⁻ x in ball (0:X) p.R₂,
      ENNReal.ofReal (C.n (s,x)) * f (s,x) ∂C.μ s := by
  have hw : AEMeasurable (fun z => ENNReal.ofReal (C.n z * C.ρ z)) (volume.restrict p.K) :=
    ((C.n_smooth.smoothOn.continuousOn.mul
    (C.density_continuous.mono p.subset)).aemeasurable (μ := volume) p.measurable).ennreal_ofReal
  rw [Cylinder.dV,lintegral_withDensity_eq_lintegral_mul₀ hw hf.aemeasurable]
  refine (setLIntegral_prod (μ := volume) (ν := volume) (s := times)
    (t := ball (0:X) p.R₂) _ (hw.mul hf.aemeasurable)).trans ?_
  apply setLIntegral_congr_fun measurableSet_Icc
  intro s hs
  have hρ : Continuous (fun x => C.ρ (s,x)) :=
    C.density_continuous.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _ => ⟨hs,trivial⟩)
  dsimp only
  rw [Cylinder.μ,restrict_withDensity measurableSet_ball,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hρ.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply setLIntegral_congr_fun measurableSet_ball
  intro x hx
  dsimp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (C.lapse_pos (z := (s,x)) ⟨hs,hx⟩).le]
  ac_rfl

end Curvature.SpatialCap
