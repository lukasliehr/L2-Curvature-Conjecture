import Curvature.Initial.ForcedStrip.Forcing.Cancellation.Source
import Curvature.Initial.ForcedStrip.VectorTrace.Regular

/-!
# The scalar commutator flux on the closed strip

For `st:initial-angular:r-forcing`, construct the horizontal flux
before taking any derivative. It keeps both normal slots of θ zero
and is tangent on both caps as well as in the interior.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Forcing
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form field)
open VectorTrace (covTwo)
open Low (kArray)

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

open Norms (magnitude)
open Low (vectorSize)
open VectorTrace (covTwoL regular_prod regular_dP)
open VectorTrace.Elliptic (covTwo_theta covTwo_le shape_le)
open Continuity (frame length)
variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {x : Ambient} {f l : Ambient → ℝ} (H : Datum τ CL ε g k F) (d : Direction w)
    (hx : x ∈ F.inside w)

include H

theorem flux_regular (hf : Regular (F.S w) f) :
    Regular (F.S w) (flux F g w f) := by
  have ha := (H.inverse.joint_a H.ambient).restrict w
  have hm := (H.inverse.joint_H H.ambient).restrict w
  have hg := (H.ambient.joint_inverse F).restrict w
  have ht := (H.inverse.joint_thetaArray H.ambient).restrict w
  have hp := regular_dP H hf
  have hθ : Regular (F.S w) (fun y => F.shape g w y (F.dP g w f y)) := by
    simp_rw [FirstNormal.shape_eq (w := w) H]
    exact hg.apply ((ht.post covTwoL.contDiff).apply hp)
  exact (regular_prod (regular_prod ha hm) (regular_prod hp hθ)).post
    (φ := fun z => (z.1.1 * z.1.2) • z.2.1 - (2:ℝ) • (z.1.1 • z.2.2)) (by fun_prop)

theorem flux_tangent (hx : x ∈ F.S w) (f : Ambient → ℝ) :
    F.du w x (flux F g w f x) = 0 := by
  rw [flux,map_sub,map_smul,map_smul,map_smul,F.dP_tangent H.ambient.data.positive
    w H.inverse hx,Phase.shape,F.projected_tangent w H.ambient.data.positive H.inverse hx,
    smul_zero,smul_zero,smul_zero,sub_zero]

theorem mean_bound (w : Sphere) (x : Ambient) :
    |F.H g w x| ≤ 3 * magnitude g (F.thetaArray g w) x := by
  have hp := H.ambient.data.positive x
  have he (i) : length (g x) (frame (g x) i) = 1 := by
    rw [length,frame,Continuity.frame_pairing hp,real_inner_self_eq_norm_sq,
      Sobolev.norm_axis,one_pow,Real.sqrt_one]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have hi (i) : |F.theta g w x (frame (g x) i) (frame (g x) i)| ≤
      magnitude g (F.thetaArray g w) x := by
    have hh := covTwo_le hp (F.thetaArray g w x) (frame (g x) i) (frame (g x) i)
    rw [covTwo_theta,he,mul_one,mul_one] at hh
    exact hh
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)

theorem flux_length (hx : x ∈ F.S w) (ha : F.a g w x ≤ 3/2) (f : Ambient → ℝ) :
    vectorSize g (flux F g w f) x ≤
      8 * magnitude g (F.thetaArray g w) x * vectorSize g (F.dP g w f) x := by
  have hp := H.ambient.data.positive x
  have hn := H.inverse.a_pos H.ambient.data.positive w hx
  unfold vectorSize flux
  refine (FirstNormal.length_sub hp _ _).trans ?_
  rw [LapseMultipliers.length_smul hp,LapseMultipliers.length_smul hp,
    LapseMultipliers.length_smul hp,abs_mul,abs_of_pos hn,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he := mul_le_mul ha (mean_bound H w x) (abs_nonneg _) (by norm_num)
  have he' := mul_le_mul ha (shape_le H (w := w) x (F.dP g w f x))
    (Real.sqrt_nonneg _) (by norm_num)
  refine (add_le_add (mul_le_mul_of_nonneg_right he (show 0 ≤ length (g x) (F.dP g w f x) from Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left he' (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  have ht : 0 ≤ magnitude g (F.thetaArray g w) x := Norms.length_nonneg _ _
  have hd : 0 ≤ length (g x) (F.dP g w f x) := Real.sqrt_nonneg _
  linarith only [mul_nonneg ht hd]

end Curvature.Initial.ForcedStrip.Forcing
