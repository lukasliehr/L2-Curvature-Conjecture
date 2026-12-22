import Curvature.Optical.Hodge.Codazzi.Interior

/-!
# Comparing horizontal derivatives on the open interval

For `st:hodge:codazzi`, a single differential of the spatial chart
identifies the section inputs. The lapse enters once in the time
derivative and does not enter the spatial derivative.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData NormalFoliation
open Sharp (X)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X} {ξ : OpenPartialHomeomorph M E}

local notation "S" => 𝓘(ℝ,E)
local notation "A₀" => 𝓘(ℝ,ℝ × E)
local notation "B₀" => finBasis ℝ (ℝ × E)

set_option backward.isDefEq.respectTransparency false

theorem zeta_open_chart (hξ : ξ ∈ maximalAtlas S ∞ M) {q : times 0 s × M}
    (hq : includeInterior q ∈ G.d.Ω) (hx : q.2 ∈ ξ.source) (v : TangentSpace A₀ q) :
    oneFormEquiv _ (G.d.interior.zeta q) v =
      G.d.zetaIn ξ (coords ξ (includeInterior q)) (linear hξ hx v) := by
  have h := G.d.zeta_coordinates hξ (G.d.interior_mem hq) hx v
  rw [G.d.zeta_interior hq] at h
  exact h

theorem Dt_zeta_open (ht : z.1 ∈ Ioo 0 s) (v : X) :
    oneFormEquiv X (G.Dt G.zeta z) v =
      G.n z * oneFormEquiv _ (G.d.interior.screen.derivative B₀
        G.d.interior.L G.d.interior.zeta (G.point z ht)) (G.openLift z ht v).val := by
  have hξ := chart_mem_maximalAtlas (I := S) (n := ∞) (G.x z)
  have hx := mem_chart_source E (G.x z)
  have hq := G.point_domain ht
  have h₁ := G.d.oneDerivative_open hξ hq hx (G.d.interior.isForm_zeta B₀)
    (G.d.zetaIn_ext hξ (G.d.interior_mem hq) hx)
    (fun _ hw hw' y => G.zeta_open_chart hξ hw hw' y) G.d.interior.L (G.openLift z ht v)
  have hL : linear hξ hx (G.d.interior.L (G.point z ht)) =
      G.d.LIn (chartAt E (G.x z)) (G.P.ΦIn (chartAt E (G.x z)) z) :=
    (G.d.outgoing.agrees _ hξ _ hq hx).symm
  erw [G.time_chart hξ (inside ht) hx,h₁,hL,G.openLift_chart ht hξ hx]
  rfl

theorem spatial_chi_open (ht : z.1 ∈ Ioo 0 s) (a b c : X) :
    let f := G.d.interior
    let l := G.openLift z ht
    value (f.screen.screenDerivative B₀ f.chi (G.point z ht)) ![(l a).val,(l b).val,(l c).val] =
      bilinear (G.spatial G.χ (Ioo_subset_Icc_self ht) z.2 a) b c := by
  letI := tangent_finite A₀ (G.point z ht)
  let Y : TangentField (ℝ × E) (times 0 s × M) := fun _ => ((G.openLift z ht a).val : ℝ × E)
  have hY : Y (G.point z ht) = (G.openLift z ht a).val := rfl
  have hξ := chart_mem_maximalAtlas (I := S) (n := ∞) (G.x z)
  have hx := mem_chart_source E (G.x z)
  have hq := G.point_domain ht
  have hd := G.d.twoDerivative_open hξ hq hx (G.d.interior.phase.isForm_chi B₀)
    (G.d.chiIn_ext hξ (G.d.interior_mem hq) hx)
    (fun r hr hr' u w => by
      letI := tangent_finite A₀ r
      rw [← bilinear_apply,G.d.chi_open_chart hξ hr hr']) Y
    (G.openLift z ht b) (G.openLift z ht c)
  dsimp only
  rw [← hY,G.d.interior.screen.screenDerivative_two B₀ _ Y (G.openLift z ht a).property,
    hd,hY]
  erw [G.openLift_chart ht hξ hx,G.openLift_chart ht hξ hx,G.openLift_chart ht hξ hx,
    G.spatial_chart hξ (inside ht) hx]
  rfl

end Curvature.Optical.Hodge.Geometry
