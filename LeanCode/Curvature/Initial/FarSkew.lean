import Curvature.Initial.FarSkew.Matrix
import Curvature.Initial.FarSkew.Phase

/-!
# A uniform skew matrix on the opposite cap

Step 3 of `st:fd085-1:far`. Construct one matrix from the two
centers before choosing the spatial position or the direction
on the opposite cap. The angular increment estimate retains
the center distance in the error term.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.FarSkew
open Angular (Sphere Space planeAt)
open PacketInput (Parameters Input)
open DiagonalCaps (Geometry Caps Side)
open RicciCoordinates (Mat)
open CapTests (Z q Transverse)
open Sobolev (axis classicalGradient)
open Bounds (Φ deviation)
open AngularIncrement (spatial angular)
open Inversion (Seed)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))
variable {P : Parameters} {ε η : ℝ} {w ν : Sphere}

private theorem lower {v δ e a : Space} {k : ℝ} (hk : 0 ≤ k)
    (hu : ‖δ‖ ≤ 2*k*‖v‖) (ha : ‖a-e‖ ≤ k) (hb : ‖a‖ ≤ 1+k) :
    ⟪v,e⟫ - ‖v‖ * (k + 2*k*(1+k)) ≤ ⟪v+δ,a⟫ := by
  have hh := (abs_real_inner_le_norm v (a-e)).trans (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
  have hi := (abs_real_inner_le_norm δ a).trans
    (mul_le_mul hu hb (norm_nonneg _) (by positivity))
  rw [inner_sub_right] at hh
  rw [inner_add_left]
  linarith only [(abs_le.mp hh).1,(abs_le.mp hi).1]

private theorem budget {d k r : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ k)
    (hη : η ∈ Ioc (0:ℝ) 1) (hs : k ≤ η/64)
    (hr : 0 ≤ r) (ht : r ≤ 2*d) :
    r * (k + 2*k*(1+k)) ≤ η*d/8 := by
  have hb : k + 2*k*(1+k) ≤ 4*k := by
    have hu : k ≤ 1/2 := by linarith only [hs,hη.2]
    nlinarith only [mul_le_mul_of_nonneg_left hu hk]
  refine (mul_le_mul_of_nonneg_left hb hr).trans ?_
  exact (mul_le_mul ht (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 4))
    (by positivity) (by positivity)).trans_eq (by ring)

private theorem nearby {c z w : Sphere} {e : Space} (hη : η ∈ Ioc (0:ℝ) 1)
    (he : ‖e‖ = 1) (hp : η * dist c z / 2 ≤ ⟪z.val-c.val,e⟫)
    (hw : ‖w.val-z.val‖ ≤ η * dist c z / 8) :
    ‖w.val-c.val‖ ≤ 2 * dist c z ∧
      η * dist c z / 2 - η * dist c z / 8 ≤ ⟪w.val-c.val,e⟫ := by
  have hh : ‖z.val-c.val‖ = dist c z := by rw [Subtype.dist_eq,dist_eq_norm,norm_sub_rev]
  have hi := abs_real_inner_le_norm (w.val-z.val) e
  rw [he,mul_one] at hi
  rw [show w.val-c.val = w.val-z.val+(z.val-c.val) from (sub_add_sub_cancel ..).symm]
  constructor
  · have hs := mul_le_mul_of_nonneg_right hη.2 (dist_nonneg (x := c) (y := z))
    exact (norm_add_le ..).trans (by linarith only [hh,hs,hw,dist_nonneg (x := c) (y := z)])
  rw [inner_add_left]
  linarith only [hp,hw,(abs_le.mp hi).1]

theorem transverse (D : Input P ε) {A : Caps} (s t : Side A)
    (hη : η ∈ Ioc (0:ℝ) 1) (hs : P.C * ε ≤ η/64)
    (hd : η ≤ ‖s.center.val + t.center.val‖)
    (hsep : A.c * A.scale ≤ η * dist s.center t.center / 8) :
    ∃ Z, CapTests.Transverse D.geometry s t ((η/4)*dist s.center t.center) Z := by
  have hp : 0 < dist s.center t.center := by
    have hh := (mul_pos (zero_lt_one.trans_le A.radius) A.scale_pos).trans_le hsep
    exact pos_of_mul_pos_right (show 0 < η * dist s.center t.center by linarith only [hh]) hη.1.le
  obtain ⟨e,he,hce,hproj⟩ := axis_exists s.center t.center hη.1 hd hp
  let c := s.center.val
  let M := wedge c e
  have hc : ‖c‖ = 1 := norm_eq_of_mem_sphere _
  have hn := norm_wedge hc he hce
  have hM : euclideanOperator M c = e := by
    rw [show M = wedge c e from rfl,wedge_apply,real_inner_self_eq_norm_sq,
      hc,one_pow,one_smul,hce,zero_smul,sub_zero]
  refine ⟨M,skew _ _,hn,?_⟩
  intro x w hw
  have hk := mul_nonneg P.pos.le D.size.1.le
  let q₀ := q D.geometry s.center x
  let a := euclideanOperator M q₀
  let v := w.val - c
  let δ := (q D.geometry w x - w.val) - (q₀-c)
  have ha : ‖a-e‖ ≤ P.C*ε := by
    unfold a
    rw [← hM,← map_sub]
    exact ((euclideanOperator M).le_of_opNorm_le hn _).trans
      ((one_mul _).trans_le (error_bound D s.center x))
  have hb : ‖a‖ ≤ 1 + P.C*ε :=
    (norm_le_norm_sub_add a e).trans (by linarith only [ha,he])
  have ht := lower (v := v) (δ := δ) hk (increment D s.center w x) ha hb
  obtain ⟨hv,hw'⟩ := nearby hη he hproj (((A.mem_cap t.center w).mp hw).trans hsep)
  have hbudget := budget hp.le hk hη hs (norm_nonneg _) hv
  have hj : v + δ = q D.geometry w x - q₀ := by unfold v δ; abel
  have hzero : ⟪q₀,a⟫ = 0 := orthogonal c e q₀
  rw [hj,inner_sub_left (q D.geometry w x) q₀ a,hzero,sub_zero] at ht
  change _ ≤ ⟪q D.geometry w x,a⟫
  change η * dist s.center t.center / 2 - η * dist s.center t.center / 8 ≤ ⟪v,e⟫ at hw'
  change ‖v‖ * _ ≤ _ at hbudget
  linarith only [ht,hw',hbudget]

end Curvature.Initial.FarSkew
