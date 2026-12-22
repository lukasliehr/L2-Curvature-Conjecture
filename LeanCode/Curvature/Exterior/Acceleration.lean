import Curvature.Einstein.BottomConstraints.Slices
import Curvature.Initial.LapseCoefficients.Tangent

/-!
# Normal acceleration on the closed slab

For `st:fd094-1:rescale` pair the acceleration with an arbitrary
four-vector. The time component cancels, leaving the spatial
differential of the logarithmic lapse. At a face this argument uses
an open representative and only differentiates the original lapse
along the spatial inclusion.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.Rescale

open Einstein (X SpatialVector Sym point spacePart)
open Einstein.BottomConstraints (Data NormalExtension ambient ambient_apply
  domain inclusion_derivative mem_domain)
open Parabolic.Graph (metricGradient)
open Sobolev (axis)
local notation "T" => Einstein.BottomConstraints.normal

variable {S t : ℝ} {n : X → ℝ} {g : X → Sym 3} {z : X} {x : SpatialVector}

private theorem time_column (n : X → ℝ) (g : X → Sym 3) (z v : X) :
    ambient n g z (axis 0) v = -(n z)^2 * v 0 := by
  rw [← Einstein.spacetime_time,Einstein.spacetime_apply]
  simp [ambient_apply]

private theorem column_derivative (A : NormalExtension S univ n g) (hz : z ∈ A.V)
    (u v : X) : fderiv ℝ (ambient A.N A.G) z u (axis 0) v =
      -2 * A.N z * fderiv ℝ A.N z u * v 0 := by
  have hn := A.openSet.mem_nhds hz
  have ha := (A.metric.smooth.contDiffAt hn).differentiableAt (by simp)
  have hd := (A.lapse.contDiffAt hn).differentiableAt (by simp)
  have he : (fun y => ambient A.N A.G y (axis 0) v) = fun y => -(A.N y)^2 * v 0 :=
    funext fun _ => time_column _ _ _ _
  rw [← NormalFoliation.form_derivative ha,he]
  erw [(((hd.hasFDerivAt.pow 2).neg).mul_const (v 0)).fderiv]
  simp only [neg_apply,smul_apply,smul_eq_mul,two_smul,Nat.reduceSub,pow_one]
  ring

private theorem acceleration_pair (A : NormalExtension S univ n g) (hz : z ∈ A.V) (v : X) :
    ambient A.N A.G z (fderiv ℝ (T A.N) z (T A.N z) +
      Chart.christoffel (ambient A.N A.G) z (T A.N z) (T A.N z)) v =
        (A.N z)⁻¹ * fderiv ℝ A.N z (point 0 (spacePart v)) := by
  have hp := A.positive _ hz
  have hd := (A.lapse.contDiffAt (A.openSet.mem_nhds hz)).differentiableAt (by simp)
  have hi := (hasDerivAt_inv hp.ne').comp_hasFDerivAt z hd.hasFDerivAt
  have hN : fderiv ℝ (T A.N) z =
      ((-(A.N z ^ 2)⁻¹) • fderiv ℝ A.N z).smulRight (axis 0 : X) :=
    (hi.smul_const _).fderiv
  have hv : point 0 (spacePart v) = v - v 0 • axis 0 := by
    ext i
    cases i using Fin.cases <;> simp [spacePart,axis]
  have h₀ : (axis 0 : X) 0 = 1 := by simp [axis]
  rw [hN,hv,Einstein.BottomConstraints.normal]
  simp only [map_add,add_apply,map_smul,smul_apply,ContinuousLinearMap.smulRight_apply,
    map_sub,smul_eq_mul,time_column,A.metric.christoffel_lower hz,column_derivative A hz,h₀]
  field_simp
  ring

private theorem spatial_log (A : NormalExtension S univ n g) (ht : t ∈ Icc 0 S)
    (hv : point t x ∈ A.V) (v : SpatialVector) :
    fderiv ℝ (fun y => Real.log (n (point t y))) x v =
      (A.N (point t x))⁻¹ * fderiv ℝ A.N (point t x) (point 0 v) := by
  have he : (fun y => Real.log (n (point t y))) =ᶠ[𝓝 x] Real.log ∘ A.N ∘ point t := by
    filter_upwards [(inclusion_derivative t x).continuousAt (A.openSet.mem_nhds hv)] with y hy
    simp only [Function.comp_apply,A.lapse_eq ⟨mem_domain.mpr ⟨ht,mem_univ y⟩,hy⟩]
  have hd := (A.lapse.contDiffAt (A.openSet.mem_nhds hv)).differentiableAt (by simp)
  have hl := (Real.hasDerivAt_log (A.positive _ hv).ne').comp_hasFDerivAt x
    (hd.hasFDerivAt.comp x (inclusion_derivative t x))
  rw [he.fderiv_eq (𝕜 := ℝ),hl.fderiv,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply]
  rfl

/-- Every ambient germ gives the same spatial gradient, including
at both ends of the time interval. -/
theorem acceleration (d : Data S univ n g) (A : NormalExtension S univ n g)
    (ht : t ∈ Icc 0 S) (hv : point t x ∈ A.V) :
    fderiv ℝ (T A.N) (point t x) (T A.N (point t x)) +
      Chart.christoffel (ambient A.N A.G) (point t x)
        (T A.N (point t x)) (T A.N (point t x)) =
    point 0 (metricGradient (fun y => (g (point t y)).val)
      (fun y => Real.log (n (point t y))) x) := by
  have hz : point t x ∈ domain S univ := mem_domain.mpr ⟨ht,mem_univ _⟩
  apply (A.metric.invertible _ hv).injective
  apply ContinuousLinearMap.ext
  intro v
  rw [acceleration_pair A hv,← spatial_log A ht hv,ambient_apply,Einstein.point_time,
    Einstein.spacePart_point,A.spatial_eq ⟨hz,hv⟩,zero_mul,mul_zero,zero_add]
  exact (Initial.LapseCoefficients.musical (d.definite _ hz)
    (fderiv ℝ (fun y => Real.log (n (point t y))) x) (spacePart v)).symm

end Curvature.Exterior.Rescale
