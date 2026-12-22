import Curvature.Optical.Hodge.Codazzi.Components
import Curvature.Optical.Negative.Incoming.Operations

/-!
# Restricting the torsion gradient to the transported section

For step 1 of `st:fd112-2:torsion`, differentiate the covector on
a spatial parameter column. The projected derivative of the column
is the section Christoffel correction. The first slot of the resulting
tensor is the differentiating direction.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData NormalFoliation
open Sharp (X)
open Sharp.Frame (basis SlabField Smooth)
open SectionCurl.Commutator (D Γ D_eval)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X} {ξ : OpenPartialHomeomorph M E}

local notation "C" => ClosedData.cylinder 0 s X
local notation "J₀" => Time.Domain.closedInterval G.d.lt
local notation "S" => 𝓘(ℝ,E)
local notation "A₀" => 𝓘(ℝ,ℝ × E)
local notation "B₀" => finBasis ℝ (ℝ × E)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

theorem spatial_one {F : SlabField 0 1} (hF : Smooth s F) (hz : z ∈ C) (a b : X) :
    oneFormEquiv X (G.spatial F hz.1 z.2 a) b =
      D J₀ (SectionCurl.Commutator.Z a) (fun y => oneFormEquiv X (F y) b) z -
        oneFormEquiv X (F z) (Γ G.γ z a b) := by
  let u := fun y => (oneFormEquiv X (F y)).toContinuousLinearMap
  have hu : ContDiffOn ℝ ∞ u C := by
    refine contDiffOn_clm_apply.mpr fun v => ?_
    have he (y) : u y v = ∑ i, basis.repr v i • oneFormEquiv X (F y) (basis i) := by
      conv_lhs => rw [← basis.sum_repr v]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul (u y) _ _
    simp only [he]
    exact ContDiffOn.sum fun i _ => (contDiffOn_const (c := basis.repr v i)).smul (one_smooth hF i)
  have he : SectionCurl.Commutator.covector u = F := by
    funext y
    exact (oneFormEquiv X).symm_apply_apply (F y)
  have hs := SectionCurl.Commutator.spatial_covector (J := J₀) (γ := G.γ)
    hu hz (G.γ_metric hz.1) a
  rw [he] at hs
  erw [spatial,hs,LinearEquiv.apply_symm_apply]
  exact congrArg (· - u z (Γ G.γ z a b)) (D_eval (J := J₀)
    (SectionCurl.Commutator.Z a) hz hu b).symm

theorem spatial_zeta_chart (hξ : ξ ∈ maximalAtlas S ∞ M) (hz : z ∈ C)
    (hx : G.x z ∈ ξ.source) (a b : X) :
    oneFormEquiv X (G.spatial G.zeta hz.1 z.2 a) b =
      G.d.gradOneIn ξ (G.d.zetaIn ξ) (G.P.ΦIn ξ z)
        (G.P.ZIn ξ z a) (G.P.ZIn ξ z b) := by
  have hΦ := (G.P.along hξ (G.on_face hz) hx).df
  have hd := (((G.P.smooth_ZIn hξ (G.on_face hz) hx).regular hz).clm_apply
    (contDiffWithinAt_const (c := b))).differentiableWithinAt (by simp)
  have hF := ((G.d.zetaIn_ext hξ (G.mem hz) hx).regular
    (G.P.maps ξ hz)).differentiableWithinAt (by simp)
  have he : (fun y => oneFormEquiv X (G.zeta y) b) =ᶠ[𝓝[C] z]
      fun y => (G.d.zetaIn ξ ∘ G.P.ΦIn ξ) y (G.P.ZIn ξ y b) := by
    filter_upwards [G.P.near (G.on_face hz) hx] with y hy
    exact G.zeta_chart hξ hy.1.1 hy.2 b
  rw [G.spatial_one G.zeta_smooth hz,G.zeta_chart hξ hz hx,← G.projected_nablaZ hξ hz hx,
    G.zeta_project hξ hz hx]
  change fderivWithin ℝ (fun y => oneFormEquiv X (G.zeta y) b) C z (0,a) - _ = _
  rw [he.fderivWithin_eq (he.eq_of_nhdsWithin hz),fderivWithin_clm_apply
    (ClosedData.unique G.d.lt z hz) (hF.comp z hΦ (G.P.maps ξ)) hd,
    fderivWithin_comp z hF hΦ (G.P.maps ξ) (ClosedData.unique G.d.lt z hz)]
  simp only [gradOneIn,nablaZ,Transported.Along.cov,add_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,Function.comp_apply,map_add]
  exact add_sub_add_left_eq_sub _ _ _

theorem spatial_zeta_open (ht : z.1 ∈ Ioo 0 s) (a b : X) :
    letI := tangent_finite A₀ (G.point z ht)
    let l := G.openLift z ht
    bilinear (G.d.interior.torsionGradient B₀ (G.point z ht)) (l a).val (l b).val =
      oneFormEquiv X (G.spatial G.zeta (Ioo_subset_Icc_self ht) z.2 a) b := by
  letI := tangent_finite A₀ (G.point z ht)
  let Y : TangentField (ℝ × E) (times 0 s × M) := fun _ => ((G.openLift z ht a).val : ℝ × E)
  have hY : Y (G.point z ht) = (G.openLift z ht a).val := rfl
  have hξ := chart_mem_maximalAtlas (I := S) (n := ∞) (G.x z)
  have hx := mem_chart_source E (G.x z)
  have hq := G.point_domain ht
  have hd := G.d.oneDerivative_open hξ hq hx (G.d.interior.isForm_zeta B₀)
    (G.d.zetaIn_ext hξ (G.d.interior_mem hq) hx)
    (fun _ hw hw' y => G.zeta_open_chart hξ hw hw' y) Y (G.openLift z ht b)
  dsimp only
  rw [Negative.torsionGradient,← hY,G.d.interior.screen.gradient_apply B₀ _ Y
    (G.openLift z ht a).property,hd,hY]
  erw [G.openLift_chart ht hξ hx,G.openLift_chart ht hξ hx,G.spatial_zeta_chart hξ (inside ht) hx]
  rfl

end Curvature.Optical.Hodge.Geometry
