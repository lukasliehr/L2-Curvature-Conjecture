import Curvature.Initial.Incoming.Gradient.Square

/-!
# Fourth powers on the individual graph leaves

Differentiate along the actual graph at the chosen time.
The squared length is smooth even where the gradient vanishes.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Incoming
open Parabolic.Graph (Field Label Ambient Plane Φ)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  tensorLength derivativeLength)
open SpatialBounds (vLength DqLength DvLength D2aLength thetaSize v)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open Sobolev (axis)
open ForcedStrip.Norms (size)
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open GraphExtension (plus U)
open Parabolic.Graph (slope X speed slice_continuous)
open Propagation (gradientSize tangentSize Vanishes)

theorem fast {b s : ℝ} {F : Label → ℝ} (h : Vanishes b F) (hs : s ∈ times b) :
    Planar.Fast (fun y => F (s,y)) := by
  obtain ⟨A,hA⟩ := h
  exact ⟨slice_continuous hA.cont hs,A,hA.nonneg,fun _ => hA.bound _ ⟨hs,trivial⟩⟩

theorem fast_twice {F : Plane → ℝ} (h : Planar.Fast F) :
    Planar.Fast (fun y => 2 * F y) := by
  obtain ⟨A,hA,hb⟩ := h.decay
  refine ⟨continuous_const.mul h.continuous,2*A,by positivity,fun y => ?_⟩
  rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb y) (by norm_num)

variable {b c s : ℝ} {g k : Field} {f dt : Label → ℝ}
    (m : GraphMeasures.Data b g f dt)
    (h : GraphExtension.Chart g k b c (plus f))
    (p : Continuity.Prefix b f dt) (he : EqOn (speed (plus f)) dt (box b))
    (hs : s ∈ times b)
include m h p he hs

theorem leaf_fourth :
    eLpNorm (fun y => gradLength p.cap g f dt (s,y)) 4 volume ^ 4 ≤
      eLpNorm (fun y => gradLength p.cap g f dt (s,y)) 2 volume ^ 2 *
        eLpNorm (fun y => 2 * tangentLength p.cap g f dt (s,y)) 2 volume ^ 2 := by
  let G := fun y => Φ f (s,y)
  let W := fun y => gradLength p.cap g f dt (s,y)
  let T := fun y => tangentLength p.cap g f dt (s,y)
  have hg : ContDiff ℝ (∞:ℕ∞ω) G :=
    Parabolic.Graph.pointMap.contDiff.comp (contDiff_id.prodMk (m.spatial hs))
  have hm (y) : G y ∈ U c (plus f) := h.maps_original (show (s,y) ∈ box b from ⟨hs,trivial⟩)
  have hw (y) : W y = gradientSize c g (plus f) (G y) :=
    Propagation.grad_length h p m.span le_rfl he (show (s,y) ∈ box b from ⟨hs,trivial⟩)
  have ht (y) : T y = tangentSize c g (plus f) (G y) :=
    Propagation.tangent_length h p m.span le_rfl he (show (s,y) ∈ box b from ⟨hs,trivial⟩)
  have hh : (fun y => W y ^ 2) = squareGradient c g (plus f) ∘ G := by
    funext y
    rw [hw,squareGradient_eq h]
    rfl
  have ha : ContDiff ℝ 1 (fun y => W y ^ 2) := by
    rw [hh]
    exact ((squareGradient_smooth h).comp_contDiff hg hm).of_le (by simp)
  have hd (i : Fin 2) (y : Plane) :
      |Planar.D i (fun r => W r ^ 2) y| ≤ 2 * W y * (2 * T y) := by
    have hc := ((squareGradient_smooth h).contDiffAt (h.open_U.mem_nhds (hm y))).differentiableAt
      (by simp)
    have hG := hg.differentiable (by simp) y
    have heq : fderiv ℝ G y (axis i) = X (slope f (s,y)) i :=
      hG.lineDeriv_eq_fderiv.symm.trans (p.spatial_regular.graph_derivative hs y i).lineDeriv
    rw [Planar.D,hh,fderiv_comp _ hc hG,ContinuousLinearMap.comp_apply,heq,hw,ht]
    exact squareGradient_bound m h (show (s,y) ∈ box b from ⟨hs,trivial⟩) i
  exact (Planar.fourth_power (fast (PrefixTilt.grad_decay h p he) hs)
    (fast_twice (fast (PrefixTilt.tangent_decay h p he) hs)) (fun _ => Real.sqrt_nonneg _)
    (fun _ => mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) ha hd).1

end Curvature.Initial.Incoming
