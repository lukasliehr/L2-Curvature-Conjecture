import Curvature.Optical.Hodge.Codazzi.Spatial
import Curvature.Optical.Hodge.Codazzi.Time
import Curvature.Optical.Negative.Rows.Divergence
import Curvature.Optical.Negative.Torsion

/-!
# The open-interval screen at a transported point

For `st:hodge:codazzi`, lift the section basis to the intrinsic screen
of the given negative phase. Both projected tensor derivatives can
then be evaluated by the coordinate bridge at the same point.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Hodge.Geometry

open ClosedData NormalFoliation
open Sharp (X)
open Sharp.Frame (Basis₂)
open Tensor (oneFormEquiv)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s : ℝ} (G : Geometry s E M) {z : ℝ × X} {ξ : OpenPartialHomeomorph M E}

local notation "C" => ClosedData.cylinder 0 s X
local notation "S" => 𝓘(ℝ,E)
local notation "A₀" => 𝓘(ℝ,ℝ × E)

def point (z : ℝ × X) (ht : z.1 ∈ Ioo 0 s) : times 0 s × M :=
  (⟨z.1,ht⟩,G.x z)

theorem inside (ht : z.1 ∈ Ioo 0 s) : z ∈ C := ClosedData.mem (Ioo_subset_Icc_self ht)

theorem point_domain (ht : z.1 ∈ Ioo 0 s) : includeInterior (G.point z ht) ∈ G.d.Ω :=
  (G.mem (inside ht)).2

def openLift (z : ℝ × X) (ht : z.1 ∈ Ioo 0 s) :
    X ≃ₗ[ℝ] (G.d.interior.screen.fibre (G.point z ht)).plane := by
  let p := G.point z ht
  let L : X →ₗ[ℝ] TangentSpace A₀ p := G.lifted z
  have hm (u : X) : L u ∈ (G.d.interior.screen.fibre p).plane := by
    have hh := G.lifted_mem (inside ht) u
    have he := G.d.proj_interior (G.point_domain ht) (L u)
    exact (he.symm.trans ((G.d.screen (G.Φ z) (G.mem (inside ht))).proj_eq hh)) ▸
      (G.d.interior.screen.validAt (G.point_domain ht)).proj_mem (L u)
  let L' := L.codRestrict _ hm
  have hi : Function.Injective L' := by
    intro x y he
    have h : G.lifted z x = G.lifted z y := congrArg Subtype.val he
    exact G.P.immersion z (G.on_face (inside ht)) (congrArg Prod.snd h)
  letI := tangent_finite A₀ p
  have hr : finrank ℝ X = finrank ℝ (G.d.interior.screen.fibre p).plane :=
    (show finrank ℝ X = 2 from finrank_euclideanSpace_fin).trans
      (G.d.interior.screen_rank (G.point_domain ht)).symm
  exact LinearEquiv.ofBijective L' ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L') hr).mp hi⟩

theorem openLift_apply (ht : z.1 ∈ Ioo 0 s) (u : X) :
    (G.openLift z ht u).val = (0,G.Z z u) := rfl

theorem openLift_chart (ht : z.1 ∈ Ioo 0 s) (hξ : ξ ∈ maximalAtlas S ∞ M)
    (hx : G.x z ∈ ξ.source) (u : X) :
    linear hξ hx (G.openLift z ht u).val = G.P.ZIn ξ z u :=
  G.lift_coordinates hξ (inside ht) hx u

theorem openLift_ortho (ht : z.1 ∈ Ioo 0 s) {e : Basis₂}
    (he : Observer.OrthoFrame (G.γ z).toBilinForm e) :
    Observer.OrthoFrame (G.d.interior.screen.fibre (G.point z ht)).gamma
      (e.map (G.openLift z ht)) := by
  intro i j
  rw [Basis.map_apply,Basis.map_apply,G.d.interior.gamma_eq]
  exact he i j

theorem chi_open (ht : z.1 ∈ Ioo 0 s) (u v : X) :
    letI := tangent_finite A₀ (G.point z ht)
    bilinear (G.d.interior.chi (G.point z ht)) (G.openLift z ht u).val (G.openLift z ht v).val =
      bilinear (G.χ z) u v := by
  letI := tangent_finite S (G.Φ z).2
  have h := G.chi_lift (inside ht) u v
  erw [G.d.chi_interior (G.point_domain ht)] at h
  exact h

theorem kappa_open (ht : z.1 ∈ Ioo 0 s) (u : X) :
    oneFormEquiv _ (G.d.interior.kappa (G.point z ht)) (G.openLift z ht u).val =
      oneFormEquiv X (G.kappa z) u := by
  have h := G.kappa_lift (inside ht) u
  erw [G.d.kappa_interior (G.point_domain ht)] at h
  exact h

theorem kappaBar_open (ht : z.1 ∈ Ioo 0 s) (u : X) :
    oneFormEquiv _ (G.d.interior.kappaBar (G.point z ht)) (G.openLift z ht u).val =
      oneFormEquiv X (G.kappaBar z) u := by
  have h := G.kappaBar_lift (inside ht) u
  erw [G.d.kappaBar_interior (G.point_domain ht)] at h
  exact h

theorem zeta_open (ht : z.1 ∈ Ioo 0 s) (u : X) :
    oneFormEquiv _ (G.d.interior.zeta (G.point z ht)) (G.openLift z ht u).val =
      oneFormEquiv X (G.zeta z) u := by
  have h := G.zeta_lift (inside ht) u
  erw [G.d.zeta_interior (G.point_domain ht)] at h
  exact h

theorem tau_open (ht : z.1 ∈ Ioo 0 s) :
    G.d.interior.tau (G.point z ht) = G.τ z :=
  (G.d.tau_interior (G.point_domain ht)).symm.trans (G.tau_lift (inside ht)).symm

end Curvature.Optical.Hodge.Geometry
