import Curvature.Initial.AngularChain.Calculus
import Curvature.Initial.AngularChain.Cone
import Curvature.Initial.AngularChain.Intrinsic

/-!
# Covariant chain rule into a vector space

Lemma 49.4 (`st:fm062-1:angular-chain`). For the round Levi-Civita
connection, `covariant` identifies the ambient computation with
differentiating along the first slot and correcting the second slot.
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
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {O : Set E} {V : Set Sphere} {A : E → F}

theorem first_at (hA : ContDiffAt ℝ ∞ A (z w)) (hz : ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ z w)
    (v : planeAt w) : d (A ∘ z) w v = fderiv ℝ A (z w) (d z w v) := by
  have ha : DifferentiableAt ℝ A ((z ∘ radial) w.val) := by
    rw [Function.comp_apply,radial_unit]
    exact hA.differentiableAt (by simp)
  have he := fderiv_comp _ ha ((extension hz).differentiableAt (by simp))
  rw [Function.comp_apply,radial_unit] at he
  exact DFunLike.congr_fun he v.val

theorem second_at (hA : ContDiffAt ℝ ∞ A (z w)) (hz : ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ z w)
    (v e : planeAt w) : H (A ∘ z) w v e =
      fderiv ℝ (fderiv ℝ A) (z w) (d z w v) (d z w e) +
        fderiv ℝ A (z w) (H z w v e) := by
  have hl := ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  have ha : ContDiffAt ℝ 2 A ((z ∘ radial) w.val) := by
    rw [Function.comp_apply,radial_unit]
    exact hA.of_le hl
  have he := corrected ha ((extension hz).of_le hl) v.val e.val (symbol w.val v.val e.val)
  simp only [Function.comp_apply,radial_unit] at he
  exact he

theorem chain (ho : IsOpen O) (hv : IsOpen V) (hA : ContDiffOn ℝ ∞ A O)
    (hz : ContMDiffOn (𝓡 2) 𝓘(ℝ,E) ∞ z V) (hi : MapsTo z V O)
    (hw : w ∈ V) (v e : planeAt w) :
    d (A ∘ z) w v = fderiv ℝ A (z w) (d z w v) ∧
    H (A ∘ z) w v e = fderiv ℝ (fderiv ℝ A) (z w) (d z w v) (d z w e) +
      fderiv ℝ A (z w) (H z w v e) := by
  have ha := hA.contDiffAt (ho.mem_nhds (hi hw))
  have hs := hz.contMDiffAt (hv.mem_nhds hw)
  exact ⟨first_at ha hs v,second_at ha hs v e⟩

end Curvature.Initial.AngularChain
