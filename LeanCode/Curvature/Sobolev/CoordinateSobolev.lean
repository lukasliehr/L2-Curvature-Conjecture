import Curvature.Sobolev.GridLines
import Curvature.Sobolev.SchwartzCoordinates
import Curvature.Measure.ProductVolume

/-!
# The scalar endpoint in Euclidean coordinates

Transfer from three product variables to the usual Euclidean domain,
preserving both volume and the order of the three coordinate directions.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Curvature.Sobolev

namespace Grid

def plane : (ℝ × ℝ) ≃L[ℝ] Domain 2 :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
    (OrthonormalBasis.singleton (Fin 1) ℝ).repr.toContinuousLinearEquiv).trans (prependTime 1)

def space : Triple ≃L[ℝ] Domain 3 :=
  ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr plane).trans (prependTime 2)

theorem volume_plane : MeasurePreserving plane volume volume :=
  (measurePreserving_prependTime 1).comp ((MeasurePreserving.id volume).prod
    (OrthonormalBasis.singleton (Fin 1) ℝ).repr.measurePreserving)

theorem volume_space : MeasurePreserving space volume volume :=
  (measurePreserving_prependTime 2).comp ((MeasurePreserving.id volume).prod volume_plane)

private theorem next {b : ℕ} (x : ℝ) (y : Domain b) (j : Fin b) :
    prependTime b (x,y) (Fin.natAdd 1 j) = y j :=
  concat_natAdd ((OrthonormalBasis.singleton (Fin 1) ℝ).repr x) y j

theorem space_zero (p : Triple) : space p 0 = p.1 := prependTime_first _ _

theorem space_one (p : Triple) : space p 1 = p.2.1 :=
  (next p.1 (plane p.2) 0).trans (prependTime_first _ _)

theorem space_two (p : Triple) : space p 2 = p.2.2 :=
  (next p.1 (plane p.2) 1).trans ((next p.2.1
    ((OrthonormalBasis.singleton (Fin 1) ℝ).repr p.2.2) 0).trans
      (OrthonormalBasis.singleton_repr _ _))

theorem space_axis :
    space (1,0,0) = axis 0 ∧ space (0,1,0) = axis 1 ∧ space (0,0,1) = axis 2 := by
  have h (x y : Domain 3) (a : x 0 = y 0) (b : x 1 = y 1) (c : x 2 = y 2) : x = y := by
    ext j
    rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) j with rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
  refine ⟨?_,?_,?_⟩ <;> apply h <;>
    simp [space_zero, space_one, space_two, axis,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

theorem eLpNorm_derivative {v : Domain 3 → ℝ} (hv : ContDiff ℝ 1 v) (u : Triple) :
    eLpNorm (fun q ↦ fderiv ℝ (v ∘ space) q u) 1 volume =
      eLpNorm (fun x ↦ fderiv ℝ v x (space u)) 1 volume := by
  have hc := (hv.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := space u))
  rw [← eLpNorm_comp_measurePreserving hc.aestronglyMeasurable volume_space]
  apply eLpNorm_congr_ae
  filter_upwards with q
  rw [fderiv_comp q (hv.differentiable one_ne_zero _) space.differentiableAt, space.fderiv]
  rfl

end Grid

/-- The full-space assertion of `st:fm004-1:coordinate-sobolev`. -/
theorem coordinate_sobolev {v : Domain 3 → ℝ} (hv : ContDiff ℝ 1 v) (hK : HasCompactSupport v) :
    eLpNorm v (3 / 2) volume ≤
      ∏ j : Fin 3, (eLpNorm (fun x ↦ fderiv ℝ v x (axis j)) 1 volume) ^ (1 / 3 : ℝ) := by
  have h := Grid.coordinate_sobolev_triple (hv.comp Grid.space.contDiff)
    (hK.comp_homeomorph Grid.space.toHomeomorph)
  dsimp only at h
  rw [eLpNorm_comp_measurePreserving hv.continuous.aestronglyMeasurable Grid.volume_space,
    Grid.eLpNorm_derivative hv, Grid.eLpNorm_derivative hv, Grid.eLpNorm_derivative hv,
    Grid.space_axis.1, Grid.space_axis.2.1, Grid.space_axis.2.2] at h
  rw [ENNReal.prod_rpow_of_nonneg (by norm_num), Fin.prod_univ_three]
  exact h

end Curvature.Sobolev
