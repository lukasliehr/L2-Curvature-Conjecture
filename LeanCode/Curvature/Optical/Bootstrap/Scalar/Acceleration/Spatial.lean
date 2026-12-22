import Curvature.Optical.Bootstrap.Resolvent.Data
import Curvature.Optical.Bootstrap.Torsion.Rows.Gradient
import Curvature.Optical.Potential

/-!
# Comparing the acceleration covector on each section

For step 3 of `st:fd112-2:scalar`, a spatial derivative of a
transported column contributes exactly its projected Christoffel
correction. The lapse derivative then restores the weighted covector
used by the acceleration potential.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology InnerProductSpace Manifold
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData
open Sharp (X)
open SectionCurl.Commutator (D Γ)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X} {ξ : OpenPartialHomeomorph M E}

local notation "C" => ClosedData.cylinder 0 s X
local notation "S" => 𝓘(ℝ,E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

theorem kappaBar_project (hξ : ξ ∈ maximalAtlas S ∞ M) (hz : z ∈ C)
    (hx : G.x z ∈ ξ.source) (u : ℝ × E) :
    G.d.kappaBarIn ξ (G.P.ΦIn ξ z) (G.d.projIn ξ (G.P.ΦIn ξ z) u) =
      G.d.kappaBarIn ξ (G.P.ΦIn ξ z) u := by
  simp only [kappaBarIn,Pi.sub_apply,sub_apply,G.d.kappaIn_apply,vIn,dPIn,
    ContinuousLinearMap.comp_apply,Transported.ΦIn,G.d.projIn_eq hξ (G.mem hz) hx,
    (G.d.screenIn_valid hξ (G.mem hz) hx).proj_proj]

theorem spatial_kappaBar_chart (hξ : ξ ∈ maximalAtlas S ∞ M) (hz : z ∈ C)
    (hx : G.x z ∈ ξ.source) (a b : X) :
    oneFormEquiv X (G.spatial G.kappaBar hz.1 z.2 a) b =
      G.d.gradOneIn ξ (G.d.kappaBarIn ξ) (G.P.ΦIn ξ z)
        (G.P.ZIn ξ z a) (G.P.ZIn ξ z b) := by
  have hΦ := (G.P.along hξ (G.on_face hz) hx).df
  have hd := (((G.P.smooth_ZIn hξ (G.on_face hz) hx).regular hz).clm_apply
    (contDiffWithinAt_const (c := b))).differentiableWithinAt (by simp)
  have hF := ((G.d.kappaBarIn_ext hξ (G.mem hz) hx).regular
    (G.P.maps ξ hz)).differentiableWithinAt (by simp)
  have he : (fun y => oneFormEquiv X (G.kappaBar y) b) =ᶠ[𝓝[C] z]
      fun y => (G.d.kappaBarIn ξ ∘ G.P.ΦIn ξ) y (G.P.ZIn ξ y b) := by
    filter_upwards [G.P.near (G.on_face hz) hx] with y hy
    exact G.kappaBar_chart hξ hy.1.1 hy.2 b
  rw [G.spatial_one G.kappaBar_smooth hz,G.kappaBar_chart hξ hz hx,← G.projected_nablaZ hξ hz hx,
    G.kappaBar_project hξ hz hx]
  change fderivWithin ℝ (fun y => oneFormEquiv X (G.kappaBar y) b) C z (0,a) - _ = _
  rw [he.fderivWithin_eq (he.eq_of_nhdsWithin hz),fderivWithin_clm_apply
    (ClosedData.unique G.d.lt z hz) (hF.comp z hΦ (G.P.maps ξ)) hd,
    fderivWithin_comp z hF hΦ (G.P.maps ξ) (ClosedData.unique G.d.lt z hz)]
  simp only [gradOneIn,nablaZ,Transported.Along.cov,add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,Function.comp_apply,map_add]
  exact add_sub_add_left_eq_sub _ _ _

end Curvature.Optical.Hodge.Geometry

namespace Curvature.Optical.Bootstrap.Scalar

open Sharp (X Cutoff)
open Tensor (oneFormEquiv)
open Heat (Profiles)
open Massive.FaceTraces.Inputs (grad)
open Potential (parallelFrame)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)
    {z : PlaneEvent}

local notation "e" => A.setting.e (Prod.fst z) (Prod.snd z)
local notation "f" => parallelFrame A.broad

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

theorem grad_entry (hz : z ∈ Planar.strip s) (i j : Fin 2) :
    oneFormEquiv X (A.setting.spatial A.setting.kappaBar hz.1 z.2 (e i)) (e j) =
      grad A.setting (A.setting.list A.setting.kappaBar) z i ![j] := by
  have hs := (A.family.leaf ⟨z.1,hz.1⟩).spatial_apply
    (A.setting.kappaBar_smooth.slice hz.1) z.2 (e i)
  have he := congrArg (fun u : Sharp.Frame.ListSpace 1 => u ![j]) hs
  rw [Defect.one] at he
  exact he

theorem spatial_entry (hz : z ∈ Planar.strip s) (i j : Fin 2) :
    Resolvent.gradient A (A.setting.list A.setting.kappaBar) z i ![j] =
      (f).spatial i j z := by
  let c := Potential.coordinates A.broad.toChart hz
  have hc : z ∈ ClosedData.cylinder 0 s X := hz
  have hs := A.setting.spatial_kappaBar_chart c.atlas hz c.mem (e i) (e j)
  rw [Resolvent.gradient,Torsion.grad_product A
      (Massive.Commutator.list_smooth A.setting A.setting.kappaBar_smooth) hz,
    PiLp.add_apply,PiLp.smul_apply,PiLp.smul_apply,smul_eq_mul,smul_eq_mul,
    ← grad_entry A hz,hs,Potential.Frame.spatial,dif_pos hc,(f).spatialAt_apply c hc]
  rw [Hodge.Setting.list,Hodge.Setting.list,Defect.one,Defect.one,BroadFace.Chart.dP_apply]
  rfl

end Curvature.Optical.Bootstrap.Scalar
