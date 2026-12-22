import Curvature.Initial.AngularDecay.Joint

/-!
# Euclidean exterior of the graph

The metric, its inverse and the connection are fixed smooth fields.
Beyond the unit horizontal disk their pullbacks are exactly the
Euclidean values in the original axes.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.AngularDecay
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (times box)
open ForcedStrip (Phase Direction S2 Regular JointRegular AmbientTensor)
open Sobolev (axis)
open RicciCoordinates (Mat form field)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}
variable {V E G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Parabolic.Graph (Data form_one)
theorem connection_zero (hg : Data 1 g k) {x : Ambient} (hx : 1 < ‖x‖) :
    Chart.christoffel (field g) x = 0 := by
  have he : field g =ᶠ[𝓝 x] fun _ => form 1 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)]
      with y hy using congrArg form (hg.exterior y hy).1
  apply ContinuousLinearMap.ext
  intro X
  apply ContinuousLinearMap.ext
  intro Y
  have hz : Chart.koszul (fderiv ℝ (field g) x) X Y = 0 := by
    rw [he.fderiv_eq]
    ext Z
    simp [Chart.koszul_apply]
  rw [Chart.christoffel_apply,hz,map_zero,zero_apply,zero_apply]

namespace ArcChart

variable (B : ArcChart F w d)

theorem exterior {u : Ambient → V} (hu : ContDiff ℝ ∞ u) {a : V}
    (he : ∀ x : Ambient, 1 < ‖x‖ → u x = a) :
    B.Joint (fun _ => u) (fun _ => a) := by
  refine ⟨JointRegular.fixed hu,(Fast.const a).left ⟨1,fun z hz hr => ?_⟩⟩
  have hc : Continuous (fun p : Space => ‖p.2.2‖) := continuous_snd.snd.norm
  filter_upwards [B.open_set.eventually_mem (B.mem hz),
    (hc.continuousAt (x := atZero z)).eventually (lt_mem_nhds hr)]
    with p hp ht using he _ (B.large hp ht)

variable (hg : Data 1 g k)
include hg

theorem metric : B.Joint (fun _ => field g) (fun _ => form 1) :=
  B.exterior (contDiffOn_univ.mp (Local.of_radius hg).patch.chart.smooth)
    (fun x hx => congrArg form (hg.exterior x hx).1)

theorem inverse_metric : B.Joint (fun _ x => (form (g x)).inverse)
    (fun _ => (form 1).inverse) :=
  B.exterior (contDiffOn_univ.mp (Local.of_radius hg).patch.chart.smooth_inverse)
    (fun x hx => congrArg (fun G => (form G).inverse) (hg.exterior x hx).1)

theorem symbols : B.Joint (fun _ => Chart.christoffel (field g)) (fun _ => 0) :=
  B.exterior (contDiffOn_univ.mp (Local.of_radius hg).patch.chart.smooth_christoffel)
    (fun _ hx => connection_zero hg hx)

omit hg
variable (hs : S2 F)
include hs

theorem phase : B.Joint (rest F) (fun _ => 0) := by
  have hh : JointRegular F (fun z x => ⟪x,z.val⟫) := by
    intro z x _
    exact ⟨univ,fun p => ⟪p.1,p.2⟫,isOpen_univ,mem_univ _,
      (contDiff_fst.inner ℝ contDiff_snd).contDiffOn,fun _ _ _ _ => rfl⟩
  have hk := (Fast.const (0:ℝ)).sub B.fast
  simp only [sub_zero] at hk
  refine ⟨hs.joint_u.sub hh,hk.left (Tail.all fun z hz => ?_)⟩
  filter_upwards [B.open_set.eventually_mem (B.mem hz)] with p hp
  change F.u (B.X p,d.arc p.1) - ⟪B.X p,(d.arc p.1).val⟫ = 0 - (B.f p - p.2.1)
  rw [B.height hp,X,(B.inverse p hp).2]
  ring

theorem du :
    B.Joint F.du (fun t => form 1 (d.arc t).val) := by
  have hh := (B.phase hs).differential hs
  have ha := Fast.curve (a := fun t => form (1:Mat 3) (d.arc t).val)
    ((form (1:Mat 3)).contDiff.comp d.arc_smooth).contDiffAt
  have hu := Fast.add hh.limit ha
  simp only [zero_add] at hu
  refine ⟨hs.joint_du,hu.left (Tail.all fun z hz => ?_)⟩
  filter_upwards [B.open_set.eventually_mem (B.mem hz)] with p hp
  let x := B.X p
  let v := d.arc p.1
  have hx : x ∈ F.inside v := B.inside hp
  have hm : F.S v ∈ 𝓝 x := mem_of_superset ((F.open_inside v).mem_nhds hx) fun _ hy => hy.1
  have hd := ((hs.smooth_u v).contDiffAt hm).differentiableAt (by simp)
  have he : rest F v = (fun y => F.u (y,v)) - ⇑(form 1 v.val) := by
    funext y
    rw [Pi.sub_apply,rest,form_one,real_inner_comm]
  change F.du v x = fderivWithin ℝ (rest F v) (F.S v) x + form 1 v.val
  rw [Phase.du,he,fderivWithin_of_mem_nhds hm,fderivWithin_of_mem_nhds hm,
    (hd.hasFDerivAt.sub (form 1 v.val).hasFDerivAt).fderiv,sub_add_cancel]

end ArcChart
end Curvature.Initial.AngularDecay
