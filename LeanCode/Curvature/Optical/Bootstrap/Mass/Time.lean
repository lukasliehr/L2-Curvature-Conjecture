import Curvature.Optical.Bootstrap.Mass.Weighted
import Curvature.Optical.Bootstrap.Face
import Curvature.Optical.Hodge.TraceGradient.Riccati

/-!
# Time derivative of the mass in the original graph labels

Differentiate the expansion in the incoming ambient direction before
restricting it. In the open cylinder the time derivative of this
restricted mass is n times the L derivative.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Bootstrap.SmallFace

open ClosedData NormalFoliation Atlas
open Hodge.Geometry (inside)
open Sharp (X Cutoff)
open Angular (Space)
open Heat (Profiles)

variable {s h η K₀ : ℝ} {C : Cutoff} {p : Profiles}
    (A : SmallFace C p K₀ h η s) {z : PlaneEvent}

local notation "S" => 𝓘(ℝ,Space)
local notation "U" => Sharp.openSlab s
local notation "W" => ClosedData.cylinder 0 s Space
local notation "J" => ClosedData.cylinder 0 s X

set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false

theorem mass_at (hz : z ∈ U) :
    A.mass z = A.B.d.interior.mu (A.setting.point z hz.1) := by
  let G := A.setting
  let q := G.point z hz.1
  let ξ := chartAt Space (G.x z)
  have hξ : ξ ∈ maximalAtlas S ∞ Space := chart_mem_maximalAtlas (G.x z)
  have hx : G.x z ∈ ξ.source := mem_chart_source _ _
  have hb : q ∈ (box q.1 ξ).source := by rw [box_source]; exact ⟨mem_univ _,hx⟩
  have hn : W ∈ 𝓝 (box q.1 ξ q) := cylinder_nhds ξ q
  have hq := G.point_domain hz.1
  have he : G.d.interior.tau =ᶠ[𝓝 q] G.d.tauIn ξ ∘ box q.1 ξ := by
    filter_upwards [G.d.interior.isOpen.mem_nhds hq,(box q.1 ξ).open_source.mem_nhds hb]
      with r hr hs
    exact (G.d.tau_interior hr).symm.trans (G.d.tau_coordinates hξ (G.d.interior_mem hr) hs.2)
  have hf : DifferentiableAt ℝ (G.d.tauIn ξ) (box q.1 ξ q) :=
    (((G.d.tauIn_ext hξ (G.mem (inside hz.1)) hx).regular
      (G.P.maps ξ (inside hz.1))).contDiffAt hn).differentiableAt (by simp)
  have hB : differential (box_atlas q.1 hξ) hb (G.d.interior.B q) = G.d.B (includeInterior q) := by
    rw [box_deriv q.1 hξ,G.d.B_interior hq]
    change ((G.d.interior.B q).1,mfderiv S S id _ (G.d.interior.B q).2) = _
    rw [mfderiv_id]
    rfl
  change fderivWithin ℝ (G.d.tauIn ξ) W (box q.1 ξ q) (G.d.B (includeInterior q)) -
    G.d.nu (includeInterior q) * G.τ z = G.d.interior.mu q
  rw [Negative.mu,Pi.sub_apply,Pi.mul_apply,G.d.nu_interior hq,G.tau_open hz.1,
    act_coord (box_atlas q.1 hξ) hb he hf,hB,fderivWithin_of_mem_nhds hn]

theorem mass_regular (hz : z ∈ U) :
    ContDiffAt ℝ ∞ A.mass z ∧ fderiv ℝ A.mass z (1,0) =
      A.setting.n z * act A.B.d.interior.L A.B.d.interior.mu (A.setting.point z hz.1) := by
  let G := A.setting
  let q := G.point z hz.1
  let ξ := chartAt Space (G.x z)
  let χ := box q.1 ξ
  let g := G.d.interior.mu ∘ χ.symm
  have hξ : ξ ∈ maximalAtlas S ∞ Space := chart_mem_maximalAtlas (G.x z)
  have hx : G.x z ∈ ξ.source := mem_chart_source _ _
  have hb : q ∈ χ.source := by rw [show χ = _ from rfl,box_source]; exact ⟨mem_univ _,hx⟩
  have hq := G.point_domain hz.1
  have he : G.d.interior.mu =ᶠ[𝓝 q] g ∘ χ := by
    filter_upwards [χ.open_source.mem_nhds hb] with r hr
    exact (congrArg G.d.interior.mu (χ.left_inv hr)).symm
  have hg : ContDiffAt ℝ ∞ g (χ q) := by
    apply contMDiffAt_iff_contDiffAt.mp
    have hh := G.d.interior.smooth_mu.contMDiffAt (G.d.interior.isOpen.mem_nhds hq)
    exact hh.comp_of_eq (contMDiffAt_symm_of_mem_maximalAtlas (box_atlas q.1 hξ)
      (χ.map_source hb)) (χ.left_inv hb)
  have hL : differential (box_atlas q.1 hξ) hb (G.d.interior.L q) = G.d.LIn ξ (G.P.ΦIn ξ z) := by
    rw [box_deriv q.1 hξ]
    exact (G.d.outgoing.agrees ξ hξ q hq hx).symm
  have hJ : J ∈ 𝓝 z := prod_mem_nhds (Icc_mem_nhds hz.1.1 hz.1.2) univ_mem
  have hΦ := ((G.P.smooth_ΦIn hξ (G.on_face (inside hz.1)) hx).regular (inside hz.1)).contDiffAt hJ
  have hh : A.mass =ᶠ[𝓝 z] g ∘ G.P.ΦIn ξ := by
    filter_upwards [(Sharp.openSlab s).isOpen.mem_nhds hz] with y hy
    have h : G.point y hy.1 ∈ χ.source := by
      change G.point y hy.1 ∈ (box q.1 ξ).source
      rw [box_source]
      exact ⟨mem_univ _,mem_univ _⟩
    exact (A.mass_at hy).trans (congrArg G.d.interior.mu (χ.left_inv h)).symm
  have hv : fderiv ℝ (G.P.ΦIn ξ) z (1,0) = G.n z • G.d.LIn ξ (G.P.ΦIn ξ z) := by
    rw [← fderivWithin_of_mem_nhds hJ]
    exact G.P.time_ΦIn hξ (G.on_face (inside hz.1)) hx
  have hg' : ContDiffAt ℝ ∞ g (G.P.ΦIn ξ z) := hg
  refine ⟨(hg'.comp z hΦ).congr_of_eventuallyEq hh,?_⟩
  change _ = G.n z * act G.d.interior.L G.d.interior.mu q
  rw [hh.fderiv_eq,fderiv_comp _ (hg'.differentiableAt (by simp)) (hΦ.differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply,hv,map_smul,smul_eq_mul,
    act_coord (box_atlas q.1 hξ) hb he (hg.differentiableAt (by simp)),hL]
  rfl

end Curvature.Optical.Bootstrap.SmallFace
