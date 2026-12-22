import Curvature.Optical.Hodge.Codazzi.Basic
import Curvature.Optical.Acceleration.Bridge

/-!
# Transported derivative of torsion

In `st:hodge:codazzi`, the ambient time derivative uses the full
velocity nL. The correction on the covector slot is the projected
derivative of the corresponding parameter column.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData
open Sharp (X)
open Sharp.Frame (basis)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X} {ξ : OpenPartialHomeomorph M E}

local notation "C" => ClosedData.cylinder 0 s X
local notation "W" => ClosedData.cylinder 0 s E
local notation "S" => 𝓘(ℝ,E)

theorem zeta_project (hξ : ξ ∈ maximalAtlas S ∞ M) (hz : z ∈ C)
    (hx : G.x z ∈ ξ.source) (u : ℝ × E) :
    G.d.zetaIn ξ (G.P.ΦIn ξ z) (G.d.projIn ξ (G.P.ΦIn ξ z) u) =
      G.d.zetaIn ξ (G.P.ΦIn ξ z) u := by
  simp only [zetaIn,Pi.add_apply,add_apply,G.d.kappaIn_apply,dPIn,ContinuousLinearMap.comp_apply,
    Transported.ΦIn,G.d.projIn_eq hξ (G.mem hz) hx,(G.d.screenIn_valid hξ (G.mem hz) hx).proj_proj]

theorem zeta_column_deriv (hξ : ξ ∈ maximalAtlas S ∞ M) (hz : z ∈ C)
    (hx : G.x z ∈ ξ.source) (u : X) :
    HasDerivWithinAt (fun t => oneFormEquiv X (G.zeta (t,z.2)) u)
      (G.n z * G.d.gradOneIn ξ (G.d.zetaIn ξ) (G.P.ΦIn ξ z)
        (G.d.LIn ξ (G.P.ΦIn ξ z)) (G.P.ZIn ξ z u) + oneFormEquiv X (G.zeta z) (G.A z u))
      (Icc 0 s) z.1 := by
  have hΦ := (G.P.along hξ (G.on_face hz) hx).df
  have hd := (((G.P.smooth_ZIn hξ (G.on_face hz) hx).regular hz).clm_apply
    (contDiffWithinAt_const (c := u))).differentiableWithinAt (by simp)
  have hF := ((G.d.zetaIn_ext hξ (G.mem hz) hx).regular (G.P.maps ξ hz)).differentiableWithinAt
    (by simp)
  have hc := hF.comp z hΦ (G.P.maps ξ)
  have ht := time_derivative (hc.clm_apply hd)
  refine HasDerivWithinAt.congr_deriv (ht.congr_of_eventuallyEq_of_mem ?_ hz.1) ?_
  · have hm : MapsTo (fun t => (t,z.2)) (Icc 0 s) C := fun _ h => ClosedData.mem h
    have h₀ : Tendsto (fun t => (t,z.2)) (𝓝[Icc 0 s] z.1) (𝓝[C] z) :=
      (continuous_id.prodMk continuous_const).continuousWithinAt.tendsto_nhdsWithin hm
    filter_upwards [h₀.eventually (G.P.near (G.on_face hz) hx)] with t h
    exact G.zeta_chart hξ h.1.1 h.2 u
  have hv : fderivWithin ℝ (G.P.ΦIn ξ) C z (1,0) =
      G.n z • G.d.LIn ξ (G.P.ΦIn ξ z) := G.P.time_ΦIn hξ (G.on_face hz) hx
  have hp : G.d.projIn ξ (G.P.ΦIn ξ z) (G.P.derivativeZ ξ z u) =
      G.P.ZIn ξ z (G.A z u) := G.P.projected_derivativeZ hξ (G.on_face hz) hx u
  rw [G.zeta_chart hξ hz hx,← hp,G.zeta_project hξ hz hx,
    fderivWithin_clm_apply (ClosedData.unique G.d.lt z hz) hc hd,
    fderivWithin_comp z hF hΦ (G.P.maps ξ) (ClosedData.unique G.d.lt z hz)]
  simp only [gradOneIn,Transported.derivativeZ,Transported.Along.cov,Transported.Along.tangent,
    add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,Function.comp_apply,
    hv,map_smul,smul_apply,smul_eq_mul,map_add]
  ring

theorem time_chart (hξ : ξ ∈ maximalAtlas S ∞ M) (hz : z ∈ C)
    (hx : G.x z ∈ ξ.source) (u : X) :
    oneFormEquiv X (G.Dt G.zeta z) u =
      G.n z * G.d.gradOneIn ξ (G.d.zetaIn ξ) (G.P.ΦIn ξ z)
        (G.d.LIn ξ (G.P.ΦIn ξ z)) (G.P.ZIn ξ z u) := by
  let p := G.P.ΦIn ξ z
  let L := G.d.LIn ξ p
  let F := G.d.zetaIn ξ
  let C₁ := (fderivWithin ℝ F W p L - (F p).comp (G.d.Γ ξ p L)).comp (G.P.ZIn ξ z)
  have he : oneFormEquiv X (G.Dt G.zeta z) = G.n z • C₁.toLinearMap := by
    apply basis.ext
    intro i
    rw [Dt,G.P.Dt_dual,(G.zeta_column_deriv hξ hz hx (basis i)).derivWithin
      (uniqueDiffOn_Icc G.d.lt _ hz.1),add_sub_cancel_right]
    rfl
  rw [he]
  rfl

end Curvature.Optical.Hodge.Geometry
