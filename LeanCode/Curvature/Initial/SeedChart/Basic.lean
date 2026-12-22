import Curvature.Initial.SelectedRound
import Curvature.Analysis.GlobalInverse
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# The spatial chart of a smooth seed

Lemma 66.9 (`st:fd089-2:seed`). Identify the angular dual with
the actual Euclidean tangent plane. The derivative estimates are
on the entire spatial domain in the original axes.
-/

open Filter Set Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SeedChart
open Angular (Sphere planeAt identifyPlane tangentIncl)
open Parabolic.Graph (Ambient)
open SelectedAngular (Seed globalSize mixed mixedSize)
open Bounds (Φ deviation)
open Optical (Dx angular)
open Inversion (flat flat_smooth_phase)

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false


structure Result (u : Seed) (w : Sphere) (b : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ (Φ u w)
  inverse : ∃ G : Ambient → Ambient, Function.LeftInverse G (Φ u w) ∧
    Function.RightInverse G (Φ u w) ∧ ContDiff ℝ ∞ G
  derivative : ∀ x, ‖fderiv ℝ (Φ u w) x - ContinuousLinearMap.id ℝ Ambient‖ ≤ b
  differential : ∀ x v, (1-b) * ‖v‖ ≤ ‖fderiv ℝ (Φ u w) x v‖ ∧
    ‖fderiv ℝ (Φ u w) x v‖ ≤ (1+b) * ‖v‖
  det : ∀ x, (1-b)^3 ≤ |(fderiv ℝ (Φ u w) x).toLinearMap.det|
  inverse_norm : ∀ x, ‖(fderiv ℝ (Φ u w) x).inverse‖ ≤ (1-b)⁻¹

namespace Result
variable {u : Seed} {w : Sphere} {b : ℝ} (h : Result u w b)

def diffeomorph : Ambient ≃ₘ[ℝ] Ambient where
  toFun := Φ u w
  invFun := h.inverse.choose
  left_inv := h.inverse.choose_spec.1
  right_inv := h.inverse.choose_spec.2.1
  contMDiff_toFun := h.smooth.contMDiff
  contMDiff_invFun := h.inverse.choose_spec.2.2.contMDiff

theorem diffeomorph_apply (x : Ambient) : h.diffeomorph x = Φ u w x := rfl
end Result

def sharp (w : Sphere) : (planeAt w →L[ℝ] ℝ) →L[ℝ] Ambient :=
  (planeAt w).subtypeL.comp
    (InnerProductSpace.toDual ℝ (planeAt w)).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem sharp_norm (w : Sphere) (L : planeAt w →L[ℝ] ℝ) : ‖sharp w L‖ = ‖L‖ :=
  (InnerProductSpace.toDual ℝ (planeAt w)).symm.norm_map L

theorem sharp_pair (w : Sphere) (L : planeAt w →L[ℝ] ℝ) (v : planeAt w) :
    ⟪sharp w L,v.val⟫ = L v := by
  change ⟪(InnerProductSpace.toDual ℝ (planeAt w)).symm L,v⟫ = L v
  exact InnerProductSpace.toDual_symm_apply

theorem sharp_tangent (w : Sphere) (L : planeAt w →L[ℝ] ℝ) :
    ⟪w.val,sharp w L⟫ = 0 := by
  rw [← Submodule.mem_orthogonal_singleton_iff_inner_right,← Angular.planeAt_eq]
  exact ((InnerProductSpace.toDual ℝ (planeAt w)).symm L).property

variable {u : Seed} {b : ℝ} (hs : ContMDiff I 𝓘(ℝ,ℝ) ∞ u)
    (hb : b ∈ Icc (0:ℝ) (1/8))
    (h : globalSize (deviation u) ≤ ENNReal.ofReal b)
include hs

theorem angular_smooth (x : Ambient) :
    ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun z => u (x,z)) :=
  hs.comp (contMDiff_const.prodMk contMDiff_id)

theorem spatial_smooth (w : Sphere) : ContDiff ℝ ∞ (fun x => u (x,w)) :=
  (hs.comp (contMDiff_id.prodMk contMDiff_const)).contDiff

theorem smooth_angular (w : Sphere) : ContDiff ℝ ∞ (angular u w) :=
  contDiff_iff_contDiffAt.mpr fun x => SelectedRound.angular_smooth (hs (x,w))

theorem gradient_angular (w : Sphere) (x : Ambient) :
    Coercivity.angularD (fun z => u (x,z)) w = angular u w x := by
  ext v
  obtain ⟨y,rfl⟩ := (identifyPlane w).surjective v
  rw [Optical.angular_apply]
  exact Coercivity.angularD_eq ((angular_smooth hs x).of_le (by simp)) w y

theorem sharp_angular (w : Sphere) (x : Ambient) :
    sharp w (angular u w x) = (Coercivity.gradient (fun z => u (x,z)) w).val := by
  rw [Coercivity.gradient,gradient_angular hs]
  rfl

theorem chart_formula (w : Sphere) (x : Ambient) :
    Φ u w x = u (x,w) • w.val + sharp w (angular u w x) := by
  rw [Φ,sharp_angular hs]

end Curvature.Initial.SeedChart
