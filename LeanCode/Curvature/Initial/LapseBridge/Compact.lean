import Curvature.Initial.LapseBridge.Decay
import Curvature.Initial.NormalLapseEstimate.Geometry

/-!
# Compact horizontal support and the incoming values

The ambient coefficients are flat on the exterior. No compact
support of the lapse itself is required.
-/

open Filter Module MeasureTheory Set IsManifold Manifold
open scoped ContDiff Topology Real InnerProductSpace Manifold Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.LapseBridge
open Parabolic
open Parabolic.Graph (Field Ambient Label Plane Φ speed slope strip labels)
open RicciCoordinates (Mat form)
open Continuity (times box Incoming)
open Local (rotate)
open BranchEnergy (Scalar spatial)
open Sobolev (axis)

local notation "I" => 𝓘(ℝ,Ambient)
local notation "P" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C ε b d : ℝ} {g₀ k₀ : Field} {Q : Mat 3} {S : WithTop ℝ}
    {u : Incoming (rotate Q g₀) (rotate Q k₀) S}
    (H : TrialPrefix C ε g₀ k₀ Q u b d)

open GraphExtension.Decay (Fast)
open MeasurableScale (Data)

theorem p_zero (y : Plane) : p H (-2) y = 0 := by
  have hc := Continuity.Flat.collar u H.rotated.local_data
    ((WithTop.coe_le_coe.mpr H.interval.1).trans_lt H.before)
  have hw : ((-2:ℝ),y) ∈ box (-1) := ⟨by norm_num [times],trivial⟩
  rw [p_eq H (Continuity.box_mono H.interval.1 hw).1,Continuity.Na]
  exact Continuity.Flat.cartesian_const (H.interval.1.trans H.prefix.le_cap) hw
    (fun _ hz => hc.unit_lapse hz) _

theorem ricci_flat {x : Ambient} (hx : 1 < ‖x‖) :
    Chart.ricci (RicciCoordinates.field (g H)) x = 0 := by
  let G := RicciCoordinates.field (g H)
  have hΓ : Chart.christoffel G =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with z hz
    have hg : G =ᶠ[𝓝 z] fun _ => form (1:Mat 3) :=
      (continuous_norm.continuousAt.eventually (lt_mem_nhds hz)).mono
        fun _ hy => congrArg form ((chart H).prepared.exterior _ hy).1
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    have hk : Chart.koszul (fderiv ℝ G z) v w = 0 := by
      ext t
      simp [Chart.koszul_apply,hg.fderiv_eq]
    rw [Chart.christoffel_apply,hk,map_zero]
    rfl
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have he : Chart.ricciEnd G x v w = 0 := by
    ext z
    simp [Chart.ricciEnd_apply,Chart.curvatureOp_apply,hΓ.eq_of_nhds,hΓ.fderiv_eq]
  change Chart.ricci G x v w = _
  rw [Chart.ricci_apply,he]
  simp

theorem T_zero {x : Ambient} (hx : x ∈ U H) (ho : 1 < ‖x‖) (v w : Ambient) :
    T H x v w = 0 := by
  have hk (z : Ambient) (hz : 1 < ‖z‖) (v w : TangentSpace I z) :
      tensor H z v w = 0 := by
    change form (k H z) v w = _
    rw [show k H z = 0 from ((chart H).prepared.exterior _ hz).2]
    simp [RicciCoordinates.form_apply]
  let V : TangentField Ambient Ambient := fun _ => v
  let W : TangentField Ambient Ambient := fun _ => w
  have hV : SmoothOn V (U H) := contMDiffOn_vectorSpace_iff_contDiffOn.mpr contDiffOn_const
  have hW : SmoothOn W (U H) := contMDiffOn_vectorSpace_iff_contDiffOn.mpr contDiffOn_const
  have he : (fun z => tensor H z (V z) (W z)) =ᶠ[𝓝 x] fun _ => 0 :=
    (continuous_norm.continuousAt.eventually (lt_mem_nhds ho)).mono fun _ hz => hk _ hz _ _
  have hn := (levels H).normalK_action (tensor H) (k_regular H)
    (geometry H).isOpen Subset.rfl hx hV hW
  rw [hk _ ho,hk _ ho,sub_zero,sub_zero] at hn
  unfold LocalLevels.normalAction act mvfderiv at hn
  rw [mfderiv_eq_fderiv,he.fderiv_eq,fderiv_const_apply] at hn
  change (levels H).normalK (tensor H) x v w = 0 at hn
  have hr : (levels H).metric.ricciValue x v w = 0 :=
    (NormalLapseEstimate.ricci_apply (chart H) x v w).trans (by rw [ricci_flat H ho]; rfl)
  exact ((levels H).combined_apply (tensor H) x v w).trans (by rw [hr,add_zero]; exact hn)

theorem F_off (i : Fin 2) {s : ℝ} (hs : s < c H) {y : Plane} (ho : 1 < ‖X H s y‖) :
    F H i s y = 0 := by
  simp [F,J,T_zero H (mem H hs y) ho]

theorem F_zero (i : Fin 2) (y : Plane) : F H i (-2) y = 0 := by
  have hs : (-2:ℝ) ∈ times b := left_mem_Icc.mpr (by linarith [H.interval.1])
  apply F_off H i (before H hs)
  rw [X_eq H hs,Φ,H.prefix.start]
  have hh := Parabolic.Graph.point_norm_sq y (-2)
  nlinarith [sq_nonneg ‖y‖,norm_nonneg (Graph.point y (-2))]

theorem data_F (i : Fin 2) : Data b (Function.uncurry (F H i)) := by
  refine HeatRecovery.data_of_fast (data_p H).lower H.interval.2 (chart H).rising.open_strip
    (chart H).subset (smooth_F H i) ((chart H).flat_germ (Fast.const (0:ℝ)) ?_)
  intro w hw ht
  exact F_off H i hw.1 (GraphExtension.Chart.large (f := f H) ht)

theorem regular_F (i : Fin 2) : BranchEnergy.Regular b (F H i) :=
  BranchEnergy.Regular.of_decay (data_F H i)

end Curvature.Initial.LapseBridge
