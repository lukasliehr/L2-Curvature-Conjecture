import Curvature.Registration.Family.Phases.Chart
import Curvature.SpatialCap.Setting.Face

/-!
# Comparing the phase and normal metrics

The normal derivative and the inverse phase chart derivative compose
to the differential of the original spatial diffeomorphism preceded
by the inverse rotation. Consequently the metric comparison retains
its constant on the complete spatial coordinate domain.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.UnitPhase

open Harmonic (X)
open Temporal (Model)
open Angular (Sphere)
open SpatialCap (slab times Cylinder Comparable)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
variable {R : UnitSlab true} (P : UnitPhase R) (θ : Sphere)
    {p : SpatialCap.Parameters} (C : Cylinder p) (hG : C.g = R.coordMetric)

include hG in
theorem normalChart_metric (s : R.J) (x v : X) :
    pullForm (fderiv ℝ (P.normalChart θ s.val).symm x)
      (C.slice (s.val,(P.normalChart θ s.val).symm x)) v v =
      inducedField S S (P.chart θ s).symm (R.γ s) ((rotate θ).symm x)
        ((rotate θ).symm v) ((rotate θ).symm v) := by
  let y := (P.normalChart θ s.val).symm x
  let u := fderiv ℝ (P.normalChart θ s.val).symm x v
  change C.g (s.val,y) (0,u) (0,u) = _
  rw [hG,R.coordMetric_apply]
  refine (R.frame_spatial_norm s y u).trans ?_
  have h := mfderiv_comp_apply x ((R.label s).contMDiff.mdifferentiable (by simp) _)
    ((P.normalChart θ s.val).symm.contMDiff.mdifferentiable (by simp) x) v
  rw [mfderiv_eq_fderiv] at h
  have he : R.label s ∘ (P.normalChart θ s.val).symm =
      (P.chart θ s).symm ∘ (rotate θ).symm := funext (P.normalChart_backward θ s)
  rw [inducedField_apply,inducedField_apply]
  change R.γ s ((R.label s ∘ (P.normalChart θ s.val).symm) x)
    (mfderiv S S (R.label s) y u) (mfderiv S S (R.label s) y u) = _
  rw [show mfderiv S S (R.label s) y u =
    mfderiv S S (R.label s ∘ (P.normalChart θ s.val).symm) x v from h.symm,he]
  let Q : X →L[ℝ] X := (rotate θ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd := mfderiv_comp_apply x ((P.chart θ s).symm.contMDiff.mdifferentiable (by simp) _)
    Q.differentiableAt.mdifferentiableAt v
  rw [mfderiv_eq_fderiv,Q.fderiv] at hd
  erw [hd]
  rfl

include hG in
theorem normalChart_comparison {M η : ℝ} (hb : P.Bounds M η) (hM : 1 ≤ M) (hΛ : M ≤ p.Λ)
    (t : ℝ) (ht : t ∈ times) (x : X) :
    Comparable p.Λ (pullForm (fderiv ℝ (P.normalChart θ t).symm x)
      (C.slice (t,(P.normalChart θ t).symm x))) := by
  let s : R.J := ⟨t,ht⟩
  intro v
  rw [P.normalChart_metric θ C hG s]
  have h := hb.metric θ s ((rotate θ).symm x) ((rotate θ).symm v)
  rw [LinearIsometryEquiv.norm_map] at h
  have hi := (inv_le_inv₀ p.Λ_pos (zero_lt_one.trans_le hM)).mpr hΛ
  exact ⟨(mul_le_mul_of_nonneg_right hi (sq_nonneg _)).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right hΛ (sq_nonneg _))⟩

end Curvature.Registration.UnitPhase
