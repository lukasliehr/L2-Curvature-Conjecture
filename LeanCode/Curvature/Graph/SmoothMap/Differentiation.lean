import Curvature.Graph.SmoothMap.Substitution

/-!
# Differentiating a multiplier in operator norm

Taylor's estimate is applied for each fixed input direction. Its
majorant has norm linear in that direction, so the resulting quadratic
remainder holds in operator norm. A simultaneous induction on the
target space then yields all orders.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Curvature.Weighted.Elliptic
noncomputable section

namespace Curvature.Graph.SmoothMap
open Spaces (Patch)
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 130000

variable {P : Patch} {β C : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {V : Set Jet} {R : ℝ}
namespace Row
set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

variable {K : ℕ → ℝ} {r : Factor P E B} {j : Input P β E C}
    (b : Row P β V r G K) (hj : Admissible j U V R)

def differential (hj : Admissible j U V R) (z : E) :=
  j.promote ((b.next hj.openV).substitute hj z)

theorem differential_ae {z : E} (hz : z ∈ U) (h v : E) :
    repr (b.differential hj z h v) =ᵐ[P.μ]
      fun x => fderiv ℝ (b.b x) (j.e z x) (j.e h x) (r.val v x) := by
  apply (j.promote_ae _ h v).trans
  filter_upwards [(b.next hj.openV).substitute_ae hj hz v] with x hx
  rw [hx]
  rfl

theorem differential_bound {z : E} (hz : z ∈ U) : ‖b.differential hj z‖ ≤ C * K 1 :=
  (j.promote_bound _).trans (mul_le_mul_of_nonneg_left
    ((b.next hj.openV).substitute_bound hj hz) j.nonneg)

theorem remainder {z h : E} (hz : z ∈ U) (hh : z+h ∈ U) :
    ‖b.substitute hj (z+h) - b.substitute hj z - b.differential hj z h‖ ≤
      C ^ 2 * K 2 * ‖h‖^2 := by
  have hc := j.nonneg
  have hk := b.nonneg 2
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  obtain ⟨m,hm,hsize,hb⟩ := b.estimate 2 v
  rw [← ofReal_norm,← ENNReal.ofReal_mul hk] at hsize
  refine le_trans (b := (C * ‖h‖)^2 * (K 2 * ‖v‖)) ?_ (by exact le_of_eq (by ring))
  refine dominated_norm _ hm hsize ?_ (sq_nonneg _) (by positivity)
  change ∀ᵐ x ∂P.μ,
    ‖repr (b.substitute hj (z+h) v - b.substitute hj z v - b.differential hj z h v) x‖ ≤ _
  filter_upwards [ae_restrict_mem P.D.isOpen.measurableSet,
    repr_sub (b.substitute hj (z+h) v - b.substitute hj z v) (b.differential hj z h v),
    repr_sub (b.substitute hj (z+h) v) (b.substitute hj z v),
    b.substitute_ae hj hh v,b.substitute_ae hj hz v,b.differential_ae hj hz h v] with x hx h1 h2 h3 h4 h5
  have ha := hj.permitted z hz x hx
  have ht := taylor_operator (h := r.val v x) hj.convexV ha (hj.permitted _ hh x hx)
    (fun y hy => (b.slice_smooth hx).contDiffAt (hj.openV.mem_nhds hy)) (hb x hx)
  have he : j.e (z+h) x - j.e z x = j.e h x := by rw [j.e_add _ _ hx,Pi.add_apply,add_sub_cancel_left]
  rw [he] at ht
  simp only [h1,h2,h3,h4,h5,Pi.sub_apply,value]
  refine ht.trans ?_
  rw [mul_comm (m x)]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (j.e_bound h _ hx) 2)
    (le_abs_self _) ((mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hb x hx _ ha)) (sq_nonneg _)

theorem hasDerivative {z : E} (hz : z ∈ U) :
    HasFDerivAt (b.substitute hj) (b.differential hj z) z := by
  refine quadratic_derivative (M := C ^ 2 * K 2) ?_
  have h : Tendsto (fun h => z + h) (𝓝 (0:E)) (𝓝 z) := by
    simpa using! (continuous_const.add continuous_id : Continuous (fun h => z + h)).tendsto 0
  exact (h.eventually (hj.openU.mem_nhds hz)).mono fun _ hh => b.remainder hj hz hh

theorem differentiable : DifferentiableOn ℝ (b.substitute hj) U :=
  fun _ hz => (b.hasDerivative hj hz).differentiableAt.differentiableWithinAt

theorem substitute_lipschitz {z w : E} (hz : z ∈ U) (hw : w ∈ U) :
    ‖b.substitute hj z - b.substitute hj w‖ ≤ C * K 1 * ‖z-w‖ :=
  hj.convexU.norm_image_sub_le_of_norm_fderiv_le
    (fun _ hx => (b.hasDerivative hj hx).differentiableAt)
    (fun _ hx => by rw [(b.hasDerivative hj hx).fderiv]; exact b.differential_bound hj hx)
    hw hz

theorem differential_lipschitz {z w : E} (hz : z ∈ U) (hw : w ∈ U) :
    ‖b.differential hj z - b.differential hj w‖ ≤ C ^ 2 * K 2 * ‖z-w‖ := by
  unfold differential
  rw [← map_sub]
  refine (j.promote_bound _).trans ((mul_le_mul_of_nonneg_left
    ((b.next hj.openV).substitute_lipschitz hj hz hw) j.nonneg).trans_eq ?_)
  ring

theorem smooth_substitution : ContDiffOn ℝ ∞ (b.substitute hj) U := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing G K with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact (b.differentiable hj).continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen hj.openU]
    refine ⟨b.differentiable hj,by simp,?_⟩
    exact ((j.promote (G := G)).contDiff.comp_contDiffOn (ih (b.next hj.openV))).congr
      fun _ hz => (b.hasDerivative hj hz).fderiv

end Row
end Curvature.Graph.SmoothMap
