import Curvature.Registration.Family.Geometry.Cone

/-!
# The lateral side is spacelike and strictly future-outflow

The retained inequality uses R(τ) − ‖x‖ ≥ 0. Its gradient points
to the future. Every nonzero causal tangent to a time-oriented
curve directed to the future strictly decreases this defining
function at the side, including at a corner of the comparison region.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration
open Harmonic (X)
open Temporal (Leaf Model)
open Extension.Classical (Choices Setup ReferenceData)
open ScalarRegion (column)
local notation "A" => 𝓡∂ 4
local notation "S" => 𝓘(ℝ,X)
local notation "D₄" => 𝓘(ℝ,Model)

open ScalarRegion (causal)

namespace FamilyGeometry
variable {K v₀ : ℝ} {W : StripWindow K v₀} {F : FamilyConstants}
    {R : UnitSlab true} {ψ : StripCap W R} (G : FamilyGeometry W F R ψ)

variable {z v : Model}

def side := {z ∈ G.Ω | ‖z.2‖ = F.radius W.d z.1}

def defining (_G : FamilyGeometry W F R ψ) (z : Model) := F.radius W.d z.1 - ‖z.2‖

def sideGradient (z : Model) := (R.coordMetric z).inverse (fderiv ℝ G.defining z)

theorem side_mem (hz : z ∈ G.side) : z ∈ SpatialCap.slab :=
  G.domain_sub (G.region_subset hz.1)

theorem side_ne (hz : z ∈ G.side) : z.2 ≠ 0 := by
  have ht := G.radius_bounds (u := z.1) ⟨hz.1.1,hz.1.2.1.2⟩
  exact norm_pos_iff.mp ((half_pos (add_pos F.R₁_pos F.pos)).trans_le
    (ht.1.trans_eq hz.2.symm))

theorem side_smooth (hz : z ∈ G.side) : ContDiffAt ℝ ∞ G.defining z := by
  apply ContDiffAt.sub _ (contDiffAt_snd.norm ℝ (G.side_ne hz))
  unfold FamilyConstants.radius
  fun_prop

theorem defining_derivative (hz : z ∈ G.side) (v : Model) :
    fderiv ℝ G.defining z v =
      -(F.cb * v.1) - fderiv ℝ (fun x : X => ‖x‖) z.2 v.2 := by
  have hd : DifferentiableAt ℝ (fun x : X => ‖x‖) z.2 :=
    differentiableAt_id.norm ℝ (G.side_ne hz)
  have ht : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ X) z := hasFDerivAt_fst
  have H := (((ht.add_const (F.ℓ W.d)).const_mul F.cb).const_sub F.R₁).sub
    (hd.hasFDerivAt.comp z hasFDerivAt_snd)
  exact DFunLike.congr_fun H.fderiv v

theorem outflow_bound (hz : z ∈ G.side) (hv : causal (R.coordMetric z) (R.coordT z) v) :
    fderiv ℝ G.defining z v ≤ -(F.cb - F.C₀) * v.1 := by
  have hd : DifferentiableAt ℝ (fun x : X => ‖x‖) z.2 :=
    differentiableAt_id.norm ℝ (G.side_ne hz)
  have H := (fderiv ℝ (fun x : X => ‖x‖) z.2).le_opNorm v.2
  rw [norm_fderiv_norm hd,one_mul,Real.norm_eq_abs] at H
  rw [G.defining_derivative hz]
  linarith only [(abs_le.mp H).1,G.coordinate_speed (G.side_mem hz) hv]

theorem outflow (hz : z ∈ G.side) (hv : causal (R.coordMetric z) (R.coordT z) v) :
    fderiv ℝ G.defining z v < 0 :=
  (G.outflow_bound hz hv).trans_lt (mul_neg_of_neg_of_pos (neg_neg_of_pos (sub_pos.mpr F.speed))
    (R.coord_future (G.side_mem hz) hv.2.2))

theorem gradient_pair (hz : z ∈ G.side) (u : Model) :
    R.coordMetric z (G.sideGradient z) u = fderiv ℝ G.defining z u :=
  DFunLike.congr_fun ((R.coordMetric_invertible (G.side_mem hz)).self_apply_inverse _) u

theorem gradient_future (hz : z ∈ G.side) :
    R.coordMetric z (G.sideGradient z) (G.sideGradient z) < 0 ∧
    R.coordMetric z (G.sideGradient z) (R.coordT z) < 0 :=
  strict_dual (R.coordMetric_symm z) (R.coordT_unit (G.side_mem hz))
    (fun v hv => (G.gradient_pair hz v).trans_lt (G.outflow hz hv))

theorem side_regular (hz : z ∈ G.side) : fderiv ℝ G.defining z ≠ 0 := by
  have h := (G.gradient_future hz).2
  rw [G.gradient_pair hz] at h
  exact fun h0 => by simp [h0] at h

theorem side_spacelike (hz : z ∈ G.side) (hv : v ≠ 0)
    (ht : fderiv ℝ G.defining z v = 0) : 0 < R.coordMetric z v v := by
  by_contra! h
  have hs := G.side_mem hz
  rcases lt_trichotomy (R.coordMetric z v (R.coordT z)) 0 with hn|hn|hn
  · exact (G.outflow hz (v := v) ⟨hv,h,hn⟩).ne ht
  · rw [R.coordMetric_symm,R.coordT_pair hs,neg_mul,neg_eq_zero,mul_eq_zero] at hn
    exact h.not_gt (G.spatial_positive hs
      (hn.resolve_left (lapse_pos (R.slab.timelike _)).ne') hv)
  · have hh : causal (R.coordMetric z) (R.coordT z) (-v) := by
      refine ⟨neg_ne_zero.mpr hv,?_,?_⟩
      · rwa [map_neg (R.coordMetric z),neg_apply,map_neg,neg_neg]
      · rwa [map_neg (R.coordMetric z),neg_apply,neg_lt_zero]
    have H := G.outflow hz hh
    simp [ht] at H

end FamilyGeometry
end Curvature.Registration
