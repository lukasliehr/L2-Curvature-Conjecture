import Curvature.Bel.Phase.Weighted
import Curvature.Bel.Cuts.FaceDensity.Partial

/-!
# Disintegration over every time slice of the optical level

Lemma 19.39 (`st:fd021-1:phase`). The Jacobian of each restriction
is the reciprocal of the same absolute spatial partial derivative
that computes the ambient chart Jacobian.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Bel.Phase

variable {R : OpticalChart} {P : Phase R} {v : ℝ}

theorem Patch.density_eq (C : Patch P v) (t : ℝ) (y : Plane) (hy : (t,y) ∈ C.Y) :
    (C.spatialParam t).density y = C.ambientParam.density (split (t,y)) := by
  have ha : split (t,y) ∈ C.ambientParam.Y := by
    rw [C.ambientParam_Y,mem_preimage,ContinuousLinearEquiv.symm_apply_apply]
    exact hy
  have hs : y ∈ (C.spatialParam t).Y := hy
  rw [(C.spatialParam t).density_spatial rfl C.i (C.spatialParam_coordinates t) hs,
    C.ambientParam.density_spacetime rfl C.i C.ambientParam_coordinates ha,
    C.ambientParam_X,ContinuousLinearEquiv.symm_apply_apply]
  have hx : (t,(C.spatialParam t).X y) = C.X (t,y) :=
    Prod.ext (C.X_time (y := (t,y)) hy).symm rfl
  change |fderiv ℝ (fun x => P.defining v (t,x)) ((C.spatialParam t).X y)
      (Sobolev.axis C.i)|⁻¹ = |fderiv ℝ (P.defining v) (C.X (t,y)) (0,Sobolev.axis C.i)|⁻¹
  rw [P.slice_deriv t v ((C.spatialParam t).X_level hs).1,
    P.defining_deriv v (C.X_level hy).1,hx]
  rfl

variable (P v)

theorem disintegrate {f : ChartPoint → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun t => ∫⁻ p, f p * ENNReal.ofReal (R.n p) ∂P.area t v) ∧
      (∫⁻ p, f p ∂P.measure v) =
      ∫⁻ t, ∫⁻ p, f p * ENNReal.ofReal (R.n p) ∂P.area t v :=
  P.weighted_coarea v Patch.density_eq hf

theorem null_time (t : ℝ) : P.measure v (R.leaf t) = 0 := by
  let A := {p : ChartPoint | p.1 = t}
  have hm : MeasurableSet A := (measurableSet_singleton t).preimage measurable_fst
  refine measure_mono_null (show R.leaf t ⊆ A from fun _ hx => hx.2) ?_
  have hi : Measurable (A.indicator (1 : ChartPoint → ℝ≥0∞)) := measurable_const.indicator hm
  rw [← lintegral_indicator_one hm,P.weighted_integral v hi,
    (P.coarea_sigma v Patch.density_eq (P.weighted_measurable hi)).2]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [Measure.ae_ne MeasureTheory.volume t] with s hs
  change (∫⁻ x, P.weighted (A.indicator (fun _ => 1)) (s,x) ∂(P.spatial s v).σ) = 0
  simp [weighted,A,Set.indicator,hs]

end Curvature.Bel.Phase
