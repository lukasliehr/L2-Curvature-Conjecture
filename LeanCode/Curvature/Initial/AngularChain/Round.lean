import Curvature.Initial.Coercivity.Setting.Round

/-!
# The angular differential of a vector-valued map

For Lemma 49.4 (`st:fm062-1:angular-chain`) the ambient derivative
of the radial extension agrees with the manifold differential. In
the scalar case the second derivative is the existing round jet.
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

def d (z : Sphere → E) (w : Sphere) (v : planeAt w) : E :=
  fderiv ℝ (z ∘ radial) w.val v.val

def H (z : Sphere → E) (w : Sphere) (v e : planeAt w) : E :=
  fderiv ℝ (fderiv ℝ (z ∘ radial)) w.val v.val e.val -
    fderiv ℝ (z ∘ radial) w.val (symbol w.val v.val e.val)

theorem extension (hz : ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ z w) :
    ContDiffAt ℝ ∞ (z ∘ radial) w.val := by
  have he : ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ z (radial w.val) := by rwa [radial_unit]
  exact (he.comp _ (radial_smooth w)).contDiffAt

theorem restrict {Z : Space → E} (hZ : DifferentiableAt ℝ Z w.val)
    (u : TangentSpace (𝓡 2) w) :
    fderiv ℝ Z w.val (tangentIncl w u) =
      mfderiv (𝓡 2) 𝓘(ℝ,E) (Z ∘ (Subtype.val : Sphere → Space)) w u := by
  have hd : MDifferentiableAt (𝓡 2) 𝓘(ℝ,Space) (Subtype.val : Sphere → Space) w :=
    (contMDiff_coe_sphere (m := 1) w).mdifferentiableAt one_ne_zero
  have he := mfderiv_comp_apply w hZ.mdifferentiableAt hd u
  rw [mfderiv_eq_fderiv] at he
  exact he.symm

theorem first_eq (hz : ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ z w)
    (u : TangentSpace (𝓡 2) w) :
    d z w (identifyPlane w u) = mfderiv (𝓡 2) 𝓘(ℝ,E) z w u := by
  have he := restrict ((extension hz).differentiableAt (by simp)) u
  rw [show (z ∘ radial) ∘ (Subtype.val : Sphere → Space) = z by
    funext y; simp only [Function.comp_apply,radial_unit]] at he
  exact he

theorem scalar {f : Sphere → ℝ} (hf : ContMDiffAt (𝓡 2) 𝓘(ℝ,ℝ) ∞ f w)
    (v e : planeAt w) :
    Coercivity.jet f 1 w.val ![v.val] = d f w v ∧
    Coercivity.jet f 2 w.val ![v.val,e.val] = H f w v e := by
  constructor
  · rw [Coercivity.jet_first]; rfl
  · exact Coercivity.jet_second ((extension hf).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) _ _

end Curvature.Initial.AngularChain
