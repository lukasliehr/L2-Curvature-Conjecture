import Curvature.Optical.PreparedInitial.Basis
import Curvature.Optical.PreparedInitial.Spatial

/-!
# The angular and spatial derivatives in the affine exterior

For `sc:optical:prepared-initial` equality on an open spatial
neighbourhood gives the first two spatial jets. Equality at the
fixed point for all angles gives the entire angular derivative.
-/

open Filter Set Manifold Module
open scoped ContDiff Manifold Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Optical.PreparedInitial

open Angular (Sphere Space planeAt identifyPlane tangentIncl)

def AffineOutside (u : Space × Sphere → ℝ) (K : Set Space) : Prop :=
  ∀ x ∉ K, ∀ w : Sphere, u (x,w) = ⟪x,w.val⟫

variable {u : Space × Sphere → ℝ} {K : Set Space} {x : Space}

theorem angular_exterior (ha : AffineOutside u K) (hx : x ∉ K) (w : Sphere)
    (v : planeAt w) : angular u w x v = ⟪x,v.val⟫ := by
  obtain ⟨z,rfl⟩ := (identifyPlane w).surjective v
  let L := innerSL ℝ x
  have he : (fun y : Sphere => u (x,y)) = L ∘ Subtype.val :=
    funext fun y => ha x hx y
  have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ,Space) (Subtype.val : Sphere → Space) w :=
    (contMDiff_coe_sphere (m := 1) w).mdifferentiableAt one_ne_zero
  have hl : MDifferentiableAt 𝓘(ℝ,Space) 𝓘(ℝ,ℝ) L w.val :=
    L.differentiableAt.mdifferentiableAt
  have H := mfderiv_comp_apply w hl hd z
  rw [mfderiv_eq_fderiv,L.fderiv] at H
  rw [angular_apply,he]
  exact H

theorem spatial_exterior (hk : IsCompact K) (ha : AffineOutside u K) (hx : x ∉ K)
    (w : Sphere) : Dx u w x = innerSL ℝ w.val ∧ Dxx u w x = 0 := by
  have he : (fun y => u (y,w)) =ᶠ[𝓝 x] innerSL ℝ w.val := by
    filter_upwards [hk.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact (ha y hy w).trans (real_inner_comm _ _)
  have hh : Dx u w =ᶠ[𝓝 x] fun _ => innerSL ℝ w.val := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with y hy
    exact hy.trans ((innerSL ℝ w.val).fderiv)
  exact ⟨hh.eq_of_nhds,by rw [Dxx,hh.fderiv_eq,fderiv_const_apply]⟩

theorem exterior (hk : IsCompact K) (ha : AffineOutside u K) (hx : x ∉ K)
    {w : Sphere} (b : Frame w) :
    Dx u w x = innerSL ℝ w.val ∧ Dxx u w x = 0 ∧
    chart u b x = WithLp.toLp 2 ![⟪x,w.val⟫,⟪x,(b 0).val⟫,⟪x,(b 1).val⟫] := by
  obtain ⟨h₁,h₂⟩ := spatial_exterior hk ha hx w
  exact ⟨h₁,h₂,by rw [chart_apply,ha _ hx,angular_exterior ha hx,angular_exterior ha hx]⟩

end Curvature.Optical.PreparedInitial
