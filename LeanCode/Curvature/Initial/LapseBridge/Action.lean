import Curvature.Initial.LapseBridge.Smooth

/-!
# Scalar derivatives in the extended graph labels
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

open Parabolic.Graph (horizontal)

variable {s : ℝ} (V : Ambient → ℝ) (hv : ContDiffOn ℝ ∞ V (U H))

theorem normal_eq (hs : s < c H) (y : Plane) :
    N H (X H s y) = Parabolic.Graph.normal (g H) (f H) (s,y) :=
  PrefixLevels.normal_eq (chart H).rising (smoothData H)
    (show (s,y) ∈ domain H from ⟨hs,trivial⟩)

theorem lapse_eq (hs : s < c H) (y : Plane) :
    LocalLevels.lapse (ambient H) (phase H) (X H s y) = a H s y := by
  have hw : (s,y) ∈ domain H := ⟨hs,trivial⟩
  exact (PrefixLevels.lapse_eq (chart H).rising (smoothData H) hw).trans
    ((chart H).rising.lapse_value (g H) hw)

theorem a_pos (hs : s < c H) (y : Plane) : 0 < a H s y :=
  ((levels H).lapse_pos (mem H hs y)).trans_eq (lapse_eq H hs y)

theorem q_eq (x : Ambient) (hx : x ∈ U H) :
    LocalLevels.q (ambient H) (phase H) x = GraphExtension.Na (c H) (g H) (f H) x := by
  have hl : LocalLevels.lapse (ambient H) (phase H) =ᶠ[𝓝 x]
      GraphExtension.lapse (c H) (g H) (f H) := by
    filter_upwards [(geometry H).isOpen.eventually_mem hx]
    rintro _ ⟨⟨t,z⟩,htz,rfl⟩
    exact (lapse_eq H htz.1 z).trans ((chart H).lapse_value htz).symm
  have hn : (N H x : Ambient) = GraphExtension.normal (c H) (g H) (f H) x := by
    obtain ⟨⟨t,z⟩,htz,rfl⟩ := hx
    exact (normal_eq H htz.1 z).trans ((chart H).normal_value htz).symm
  unfold LocalLevels.q LocalLevels.normalAction act mvfderiv
  rw [mfderiv_eq_fderiv,hl.fderiv_eq]
  exact congrArg (fderiv ℝ _ x) hn

include hv in
theorem spatial_pull (hs : s < c H) (y : Plane) (i : Fin 2) :
    spatial i (fun z => V (X H s z)) y = fderiv ℝ V (X H s y) (Xj H i s y) := by
  have hd := (hv.contDiffAt ((geometry H).isOpen.mem_nhds (mem H hs y))).differentiableAt (by simp)
  have he := ((chart H).rising.spatial.contDiff_graph hs).differentiable one_ne_zero y
  have he' := he.hasFDerivAt.hasLineDerivAt (axis i)
  have hh := he'.unique ((chart H).rising.spatial.graph_derivative hs y i)
  change fderiv ℝ (V ∘ fun z => Φ (f H) (s,z)) y (axis i) = _
  rw [fderiv_comp _ (f := fun z => Φ (f H) (s,z)) hd he,ContinuousLinearMap.comp_apply,hh]
  rfl

theorem phase_normal (hs : s < c H) (y : Plane) :
    fderiv ℝ (phase H) (X H s y) (N H (X H s y)) = (a H s y)⁻¹ := by
  have hh := (levels H).differential (mem H hs y) (N H (X H s y))
  rw [(levels H).unit (mem H hs y),mul_one,lapse_eq H hs y,mvfderiv,mfderiv_eq_fderiv] at hh
  exact hh

theorem phase_horizontal (x : Ambient) (hx : x ∈ U H) :
    (phase H x, horizontal x) = labels (Iio (c H)) (f H) x := by
  apply Prod.ext
  · rw [phase,GraphExtension.time,Graph.phase,zero_add]
  exact (Graph.labels_horizontal hx).symm

include hv in
theorem normal_action (hs : s < c H) (y : Plane) :
    a H s y * LocalLevels.normalAction (ambient H) (phase H) V (X H s y) =
      time (fun t z => V (X H t z)) s y +
        ∑ i, β H i s y * spatial i (fun z => V (X H s z)) y := by
  let L : Ambient → Label := fun x => (phase H x,horizontal x)
  let W := V ∘ Φ (f H)
  let x := X H s y
  have hx : x ∈ U H := mem H hs y
  have hw : (s,y) ∈ domain H := ⟨hs,trivial⟩
  have he : L x = (s,y) := (phase_horizontal H x hx).trans ((chart H).left hw)
  have hvw : V =ᶠ[𝓝 x] W ∘ L := by
    filter_upwards [(geometry H).isOpen.eventually_mem hx] with z hz
    change V z = V (Φ (f H) (phase H z,horizontal z))
    rw [phase_horizontal H z hz,Graph.labels_right hz]
  have hw' : DifferentiableAt ℝ W (s,y) :=
    ((hv.comp (geometry H).forward (chart H).maps).contDiffAt
      ((chart H).rising.open_strip.mem_nhds hw)).differentiableAt (by simp)
  have hd : HasFDerivAt L ((fderiv ℝ (phase H) x).prod horizontal) x :=
    (((geometry H).time_smooth.contDiffAt ((geometry H).isOpen.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt.prodMk horizontal.hasFDerivAt
  have hW : HasFDerivAt W (fderiv ℝ W (s,y)) (L x) := he.symm ▸ hw'.hasFDerivAt
  have ht : time (fun t z => V (X H t z)) s y = fderiv ℝ W (s,y) (1,0) :=
    by
      have hh := hw'.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id' s).prodMk (hasDerivAt_const s y))
      exact hh.deriv
  have hz (i : Fin 2) : spatial i (fun z => V (X H s z)) y = fderiv ℝ W (s,y) (0,axis i) :=
    by
      have hh := hw'.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) s y)
      exact DFunLike.congr_fun hh.fderiv (axis i)
  unfold LocalLevels.normalAction act mvfderiv
  rw [mfderiv_eq_fderiv]
  change a H s y * fderiv ℝ V x (N H x) = _
  rw [hvw.fderiv_eq,(hW.comp x hd).fderiv,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply,phase_normal H hs y,StripParabolic.differential,
    mul_add,mul_inv_cancel_left₀ (a_pos H hs y).ne',ht,Finset.mul_sum]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [hz,β,normal_eq H hs y,Graph.horizontal_apply,mul_assoc]

end Curvature.Initial.LapseBridge
