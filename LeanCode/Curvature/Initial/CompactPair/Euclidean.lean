import Curvature.Initial.CompactPair.Basic
import Curvature.Initial.DiagonalCaps.Exterior

/-!
# The comparison pair in the Euclidean metric

The Euclidean directions satisfy the same strict transversality
by testing the given metric and phase outside the ball. Both
flat vector fields are constant at every point.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CompactPair
open Angular (Sphere Space)
open Parabolic.Graph (Ambient Field)
open DiagonalCaps (Geometry Caps Side pairing)
open Inversion (Seed Amplitude flat)
open Differentiate (unit normalization)
open StructuredSymbol (Pair Symbol S1)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable (P : Pair)

open scoped RealInnerProductSpace
open RicciCoordinates (form)

def euclidean : Geometry where
  R₀ := 1
  radius := le_rfl
  g _ := 1
  u := flat
  smooth_g := contDiff_const
  positive _ := Matrix.PosDef.one
  elliptic _ v := by
    rw [Parabolic.Graph.form_one,real_inner_self_eq_norm_sq]
    constructor <;> linarith only [sq_nonneg ‖v‖]
  smooth := Inversion.flat_smooth_phase.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 4)
  regular w x := by
    have he : (fun y => flat (y,w)) = ⇑(innerSL ℝ w.val) :=
      funext fun _ => real_inner_comm _ _
    rw [he,(innerSL ℝ w.val).fderiv]
    exact norm_pos_iff.mp (by rw [innerSL_apply_norm,norm_eq_of_mem_sphere]; exact one_pos)
  flat _ _ := rfl
  affine _ _ _ := rfl

theorem euclidean_volume : euclidean.volumeG = volume := by
  rw [euclidean.volume_eq,Continuity.dV]
  change volume.withDensity (fun _ : Ambient =>
    ENNReal.ofReal (Real.sqrt (1 : RicciCoordinates.Mat 3).det)) = volume
  simp

theorem flat_gradient (w : Sphere) (x : Ambient) :
    euclidean.metric.grad (euclidean.phase w).u x = w.val := by
  have he : (euclidean.phase w).u = ⇑(innerSL ℝ w.val) :=
    funext fun _ => real_inner_comm _ _
  apply (euclidean.metric.invertible (mem_univ x)).injective
  apply ContinuousLinearMap.ext
  intro v
  rw [euclidean.metric.gradient_pair (mem_univ x),he,(innerSL ℝ w.val).fderiv]
  exact (Parabolic.Graph.form_one w.val v).symm

theorem flat_a (w : Sphere) (x : Ambient) : euclidean.a w x = 1 := by
  rw [Geometry.a,Double.Phase.a,flat_gradient]
  change (Real.sqrt (form (1 : RicciCoordinates.Mat 3) w.val w.val))⁻¹ = 1
  rw [Parabolic.Graph.form_one,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,
    Real.sqrt_one,inv_one]

theorem flat_N (w : Sphere) (x : Ambient) : euclidean.N w x = w.val := by
  change euclidean.a w x • euclidean.metric.grad (euclidean.phase w).u x = _
  rw [flat_a,flat_gradient,one_smul]

theorem flat_connection (x u v : Ambient) : euclidean.metric.Γ x u v = 0 := by
  have he : euclidean.metric.dot = fun _ => form 1 := rfl
  apply (euclidean.metric.invertible (mem_univ x)).injective
  apply ContinuousLinearMap.ext
  intro t
  rw [euclidean.metric.lower (mem_univ x),he,fderiv_const_apply]
  simp

theorem flat_s (w z : Sphere) (x : Ambient) : euclidean.s w z x = ⟪w.val,z.val⟫ := by
  rw [Geometry.s,flat_N,flat_N]
  exact Parabolic.Graph.form_one _ _

theorem coincident_s {x : Ambient} (hx : P.G.R₀ ≤ ‖x‖) (w z : Sphere) :
    P.G.s w z x = euclidean.s w z x := by
  rw [Geometry.s,P.G.N_exterior w hx,P.G.N_exterior z hx,flat_s]
  change form (P.G.g x) w.val z.val = _
  rw [P.G.flat x hx,Parabolic.Graph.form_one]

theorem flat_open {w z : Sphere} (hw : w ∈ P.pair.left.cap) (hz : z ∈ P.pair.right.cap)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : (euclidean.pair w z r s hr hs).U = univ := by
  let y := P.G.R₀ • axis (0:Fin 3)
  have hy : P.G.R₀ ≤ ‖y‖ := by
    unfold y
    rw [norm_smul,Sobolev.norm_axis,mul_one,Real.norm_eq_abs]
    exact le_abs_self _
  apply eq_univ_of_forall
  intro x
  refine ⟨mem_univ _,?_⟩
  have he := P.h_pos hw hz y
  rw [Geometry.h,coincident_s P hy,flat_s] at he
  change 0 < 1 - euclidean.s w z x ^ 2
  rw [flat_s]
  exact he

end Curvature.Initial.CompactPair
