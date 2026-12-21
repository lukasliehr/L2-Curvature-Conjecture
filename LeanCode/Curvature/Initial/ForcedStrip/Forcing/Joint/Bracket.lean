import Curvature.Initial.ForcedStrip.Forcing.Cancellation.Basic
import Curvature.Initial.ForcedStrip.FirstNormal.Pointwise.Closed

/-!
# Scalar bracket and the divergence product rule

Lemma 49.16 (`st:initial-angular:r-forcing`). Insert the tangent
condition only in the divergence product and in the derivative
of the base normal. The normal component of the bracket itself
must be retained.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field form_symm)
open VectorTrace (covTwo)
open Low (kArray)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} (H : Datum τ CL ε g k F) (d : Direction w)

local notation "N" => F.N g w
local notation "W" => F.W w g d
local notation "a" => F.a g w
local notation "p" => F.dP g w (F.a g w)
local notation "q" => F.q g w
local notation "K" => F.kNN g k w
local notation "Dₙ" => F.nScalar g w
local notation "S" => F.S w
local notation "L" => (fun y => (F.a g w y)⁻¹)
local notation "Dₓ" => fderivWithin ℝ

def bracket (F : Phase) (g : Field) (w : Sphere) (d : Direction w) (x : Ambient) :=
  F.vectorN g w (F.W w g d) x - F.shape g w x (F.W w g d x)

include H

theorem divP_mul {f : Ambient → ℝ} {V : Ambient → Ambient} (hx : x ∈ S)
    (hf : DifferentiableWithinAt ℝ f S x) (hV : DifferentiableWithinAt ℝ V S x)
    (ht : F.du w x (V x) = 0) :
    F.divP g w (fun z => f z • V z) x =
      f x * F.divP g w V x + Dₓ f S x (V x) := by
  let e := F.leafFrame g w x
  have hp := H.ambient.data.positive
  have hn := F.projected_unit hp w x (V x) (H.inverse.unit hp w hx)
  rw [F.projection_fixed w hp H.inverse hx _ ht] at hn
  have hr := congrArg (Dₓ f S x) (LapseMultipliers.resolve H hx (V x))
  rw [hn,zero_smul,add_zero,map_sum] at hr
  simp only [map_smul,smul_eq_mul] at hr
  rw [Phase.divP,Phase.divP,← hr,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Phase.vectorD,fderivWithin_fun_smul (F.unique w x hx) hf hV,add_apply,
    smul_apply,ContinuousLinearMap.smulRight_apply,map_smul,map_add,smul_eq_mul]
  ring

theorem normal_bracket (hx : x ∈ S) :
    form (g x) (N x) (bracket F g w d x) = -form (g x) (F.alpha g w x) (W x) := by
  have hp := H.ambient.data.positive
  have hs := H.ambient.data.metric_symm x
  have hn := F.projected_unit hp w x (F.gradScalar g w (F.v w g d) x) (H.inverse.unit hp w hx)
  change form (g x) (F.dP g w (F.v w g d) x) (N x) = 0 at hn
  have ht := F.projected_unit hp w x (F.gradScalar g w (F.a g w) x) (H.inverse.unit hp w hx)
  change form (g x) (F.dP g w (F.a g w) x) (N x) = 0 at ht
  rw [bracket,FirstNormal.normal_eq H d hx,H.alpha_eq hx]
  simp only [map_add,map_sub,map_neg,map_smul,smul_apply,smul_eq_mul,
    FirstNormal.W_orthogonal H d hx,H.inverse.unit hp w hx,
    form_symm hs (N x) (F.dP g w (F.v w g d) x),hn,
    form_symm hs (N x) (p x),ht,form_symm hs (N x) (F.shape g w x (W x)),
    F.shape_pair hp,(F.theta_normal hp w H.inverse hx (W x)).2,form_symm hs (p x) (W x)]
  ring

theorem action_bracket {f : Ambient → ℝ} (hf : Regular S f) (hx : x ∈ F.inside w) :
    Dₙ (fun y => Dₓ f S y (W y)) x =
      Dₓ (Dₙ f) S x (W x) + Dₓ f S x (bracket F g w d x) := by
  have hp := H.ambient.data.positive
  have hd := (hf.differential (F.unique w)).smooth.differentiableOn (by simp) _ hx.1
  have hw := (H.inverse.regular_W H.ambient d).smooth.differentiableOn (by simp) _ hx.1
  have hn := ((H.inverse.joint_N H.ambient).restrict w).smooth.differentiableOn (by simp) _ hx.1
  have hS := F.strip_mem w hx
  have hs := ((hf.smooth.contDiffAt hS).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).isSymmSndFDerivAt (by simp)
  have he : Dₓ f S =ᶠ[𝓝 x] fderiv ℝ f := by
    filter_upwards [(F.open_inside w).mem_nhds hx] with y hy using
      fderivWithin_of_mem_nhds (F.strip_mem w hy)
  have hu : Dₓ (Dₓ f S) S x (N x) (W x) = Dₓ (Dₓ f S) S x (W x) (N x) := by
    rw [fderivWithin_of_mem_nhds hS,he.fderiv_eq]
    exact hs _ _
  have hb : bracket F g w d x = Dₓ W S x (N x) - Dₓ N S x (W x) := by
    have hh := (VectorTrace.tangent_normal_derivative H hx.1 (W x)
      (FirstNormal.W_tangent H d hx.1)).2
    rw [bracket,← hh,Phase.vectorN,Phase.vectorD,Phase.vectorD,
      (Local.of_radius H.ambient.data).patch.chart.christoffel_symm (mem_univ x)]
    abel
  have hg : Dₙ f = fun y => Dₓ f S y (N y) := funext fun y => F.nScalar_eq hp w y f
  rw [F.nScalar_eq hp,hg,fderivWithin_clm_apply (F.unique w _ hx.1) hd hw,
    fderivWithin_clm_apply (F.unique w _ hx.1) hd hn,hb]
  simp only [add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,hu,map_sub]
  ring

end Curvature.Initial.ForcedStrip.Forcing
