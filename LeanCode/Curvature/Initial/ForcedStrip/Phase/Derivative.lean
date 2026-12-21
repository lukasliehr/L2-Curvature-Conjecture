import Curvature.Initial.ForcedStrip.Phase.Image
import Curvature.Initial.Continuity.Derivative

/-!
# Phase derivatives on both closed faces

The derivative of the rotated graph is onto even at its endpoints.
Consequently the inverse time has a unique within-strip differential
in the fixed Cartesian frame. Differentiating the inverse identity
within the original interval gives the speed rule at both ends.
-/

open Filter Set Matrix
open scoped Matrix.Norms.Frobenius ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.ForcedStrip
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Plane Label Φ slope point horizontal vertical)
open Continuity (box times Prefix box_unique box_mono)
open Sobolev (axis)

namespace Phase
variable (F : Phase) (w : Sphere) {z : Label}

theorem smooth_X : ContDiffOn ℝ ∞ (F.X w) (box 2) :=
  (euclideanOperator (F.Q w)).contDiff.comp_contDiffOn
    ((F.pre w).graph_smooth.mono (box_mono (F.pre w).le_cap))

theorem unique : UniqueDiffOn ℝ (F.S w) := by
  let L := euclideanOperator (F.Q w)
  let d := fderivWithin ℝ (Φ (F.f w)) (box (F.pre w).cap)
  refine (box_unique (by norm_num : (-2:ℝ) < 2)).image (f := F.X w)
    (f' := fun z => L.comp (d z)) ?_ ?_
  · intro z hz
    have hh := ((F.pre w).graph_smooth.differentiableOn (by simp) z
      (box_mono (F.pre w).le_cap hz)).hasFDerivWithinAt
    exact L.hasFDerivAt.comp_hasFDerivWithinAt z (hh.mono (box_mono (F.pre w).le_cap))
  · intro z hz
    refine Function.Surjective.denseRange fun v => ?_
    obtain ⟨u,hu⟩ := (Local.iso (F.orthogonal w)).surjective v
    exact ⟨_,(congrArg L ((F.pre w).inverse_direction hz u)).trans hu⟩

theorem time_derivative (hz : z ∈ box 2) :
    HasDerivWithinAt (fun t => F.X w (t,z.2)) (F.dt w z • w.val) (times 2) z.1 := by
  have he (t : ℝ) : F.X w (t,z.2) =
      EntireGraph.base (F.Q w) z.2 + F.f w (t,z.2) • w.val := by
    rw [← F.last w]
    exact EntireGraph.graph_eq (F.Q w) (fun y => F.f w (t,y)) z.2
  simp_rw [he]
  exact (((F.pre w).time.derivative z.1 hz.1 z.2).smul_const w.val).const_add _

end Phase

namespace S2
variable {F : Phase} (h : S2 F) (w : Sphere) {x : Ambient} {z : Label}
include h

theorem smooth_u : ContDiffOn ℝ ∞ (fun y => F.u (y,w)) (F.S w) := by
  intro x hx
  obtain ⟨O,v,ho,hxO,hv,he⟩ := h.local_u w x hx
  have hc : ContDiffAt ℝ ∞ (fun y : Ambient => (y,w.val)) x :=
    contDiffAt_id.prodMk contDiffAt_const
  have ha := (hv.contDiffAt (ho.mem_nhds hxO)).comp x hc
  refine ha.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (hc.continuousAt.preimage_mem_nhds (ho.mem_nhds hxO))] with y hy hy'
  exact he (y,w) hy hy'

theorem smooth_du : ContDiffOn ℝ ∞ (F.du w) (F.S w) :=
  (h.smooth_u w).fderivWithin (F.unique w) (by simp)

theorem smooth_labels : ContDiffOn ℝ ∞ (F.labels w) (F.S w) :=
  (h.smooth_u w).prodMk (EntireGraph.foot_smooth _).contDiffOn

theorem du_time (hz : z ∈ box 2) :
    F.du w (F.X w z) (F.dt w z • w.val) = 1 := by
  have hd := ((h.smooth_u w).differentiableOn (by simp) _ (F.mem w hz)).hasFDerivWithinAt
  have ht := F.time_derivative w hz
  have hm : MapsTo (fun t => F.X w (t,z.2)) (times 2) (F.S w) :=
    fun t h => F.mem w ⟨h,trivial⟩
  have he := hd.comp_hasDerivWithinAt z.1 ht hm
  have hh : HasDerivWithinAt (fun t : ℝ => t) (F.du w (F.X w z) (F.dt w z • w.val))
      (times 2) z.1 :=
    he.congr (fun t ht => (F.u_X w (z := (t,z.2)) ⟨ht,trivial⟩).symm)
      (F.u_X w hz).symm
  have hu := uniqueDiffOn_Icc (by norm_num : (-2:ℝ) < 2) _ hz.1
  exact (hh.derivWithin hu).symm.trans ((hasDerivAt_id' _).hasDerivWithinAt.derivWithin hu)

theorem vertical (hz : z ∈ box 2) :
    F.du w (F.X w z) w.val = (F.dt w z)⁻¹ := by
  have he := h.du_time w hz
  rw [map_smul,smul_eq_mul] at he
  exact eq_inv_of_mul_eq_one_right he

end S2
end Curvature.Initial.ForcedStrip
