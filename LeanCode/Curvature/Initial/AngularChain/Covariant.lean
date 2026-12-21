import Curvature.Initial.AngularChain.Round

/-!
# Projection and the covariant sphere slot

Lemma 49.4 (`st:fm062-1:angular-chain`). Test the formula against
any local tangent field. Subtracting the derivative of that field
projected to the sphere gives exactly the ambient correction in `H`.
-/

open Filter Set Manifold
open scoped RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.AngularChain

open Angular (Sphere Space planeAt identifyPlane tangentIncl)
open Coercivity (radial radial_smooth radial_unit symbol)
open CapArea (project)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : Sphere → E} {w : Sphere}

theorem projected {Y : Sphere → Space} (hY : ContMDiffAt (𝓡 2) 𝓘(ℝ,Space) ∞ Y w)
    (ht : ∀ᶠ q in 𝓝 w, ⟪q.val,Y q⟫ = 0) (u : TangentSpace (𝓡 2) w) :
    (project w (mfderiv (𝓡 2) 𝓘(ℝ,Space) Y w u)).val =
      d Y w (identifyPlane w u) + symbol w.val (tangentIncl w u) (Y w) := by
  have hp : ContMDiffAt (𝓡 2) 𝓘(ℝ,Space) ∞ (Subtype.val : Sphere → Space) w :=
    contMDiff_coe_sphere w
  have h₁ := (extension hp).differentiableAt (by simp)
  have h₂ := (extension hY).differentiableAt (by simp)
  have hh := Coercivity.projected_derivative (w := w) h₁ h₂
    (by simp) ((radial_smooth w).continuousAt.eventually (by rwa [radial_unit]))
    (tangentIncl w u)
  have hi : fderiv ℝ ((Subtype.val : Sphere → Space) ∘ radial) w.val (tangentIncl w u) =
      tangentIncl w u := first_eq hp u
  rw [hi,Function.comp_apply,radial_unit] at hh
  rw [← first_eq hY]
  exact hh

theorem covariant (hz : ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ z w)
    {Y : Sphere → Space} (hY : ContMDiffAt (𝓡 2) 𝓘(ℝ,Space) ∞ Y w)
    (ht : ∀ᶠ q in 𝓝 w, ⟪q.val,Y q⟫ = 0)
    (u : TangentSpace (𝓡 2) w) (e : planeAt w) (he : Y w = e.val) :
    H z w (identifyPlane w u) e =
      (show E from mfderiv (𝓡 2) 𝓘(ℝ,E) (fun q : Sphere => fderiv ℝ (z ∘ radial) q.val (Y q)) w u) -
        d z w (project w (mfderiv (𝓡 2) 𝓘(ℝ,Space) Y w u)) := by
  have h₁ := ((extension hz).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h₂ := (extension hY).differentiableAt (by simp)
  have hd := h₁.hasFDerivAt.clm_apply h₂.hasFDerivAt
  have hh := restrict hd.differentiableAt u
  rw [show (fun x => fderiv ℝ (z ∘ radial) x ((Y ∘ radial) x)) ∘ (Subtype.val : Sphere → Space) =
    (fun q : Sphere => fderiv ℝ (z ∘ radial) q.val (Y q)) by
      funext q; simp only [Function.comp_apply,radial_unit]] at hh
  rw [← hh,hd.fderiv,d,projected hY ht]
  simp only [d,H,Angular.identifyPlane_coe,ContinuousLinearMap.comp_apply,add_apply,
    ContinuousLinearMap.flip_apply,Function.comp_apply,radial_unit,he,map_add]
  abel

end Curvature.Initial.AngularChain
