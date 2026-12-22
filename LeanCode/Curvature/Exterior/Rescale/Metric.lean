import Curvature.Exterior.Rescale.Affine

/-!
# Metric and connection of the rescaled chart

For `st:fd094-1:rescale`, the constant scale on the two slots of
the pulled back metric cancels the normalizing factor. The formulas
below apply to any open representative. The derivatives within the
closed domain are handled separately.
-/

open scoped Matrix.Norms.L2Operator

namespace Curvature.Exterior.Rescale

open Einstein (X SpatialVector Sym)
open Einstein.BottomConstraints (ambient normal)

theorem ambient_comp (n : X → ℝ) (g : X → Sym 3) (R : ℝ) (c : SpatialVector) :
    ambient (n ∘ placement R c) (g ∘ placement R c) = ambient n g ∘ placement R c := rfl

theorem normal_comp (n : X → ℝ) (R : ℝ) (c : SpatialVector) :
    normal (n ∘ placement R c) = normal n ∘ placement R c := rfl

theorem metric_pullback (n : X → ℝ) (g : X → Sym 3) {R : ℝ} (hR : 0 < R)
    (c : SpatialVector) (z u v : X) :
    ambient (n ∘ placement R c) (g ∘ placement R c) z u v =
      (lengthScale R ^ 2)⁻¹ * ambient n g (placement R c z)
        (fderiv ℝ (placement R c) z u) (fderiv ℝ (placement R c) z v) := by
  have hl := (scale_pos hR).ne'
  simp only [ambient_comp,Function.comp_apply,placement_deriv_apply,
    map_smul,smul_apply,smul_eq_mul]
  field_simp

theorem normal_pushforward (n : X → ℝ) (R : ℝ) (c : SpatialVector) (z : X) :
    fderiv ℝ (placement R c) z (normal (n ∘ placement R c) z) =
      lengthScale R • normal n (placement R c z) :=
  placement_deriv_apply _ _ _ _

private theorem koszul_smul (d : X →L[ℝ] Chart.Form X) (a : ℝ) (u v : X) :
    Chart.koszul (a • d) u v = a • Chart.koszul d u v := by
  apply ContinuousLinearMap.ext
  intro w
  simp only [Chart.koszul_apply,smul_apply,smul_eq_mul]
  ring

theorem connection (G : X → Chart.Form X) (R : ℝ) (c : SpatialVector) (z : X) :
    Chart.christoffel (G ∘ placement R c) z =
      lengthScale R • Chart.christoffel G (placement R c z) := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [Chart.christoffel_apply,derivative,koszul_smul,map_smul]
  rfl

/-- In the transformation law for a connection the placement contributes
no second derivative, since its differential is constant. -/
theorem connection_pullback (G : X → Chart.Form X) (R : ℝ) (c : SpatialVector) (z u v : X) :
    fderiv ℝ (placement R c) z (Chart.christoffel (G ∘ placement R c) z u v) =
      Chart.christoffel G (placement R c z)
        (fderiv ℝ (placement R c) z u) (fderiv ℝ (placement R c) z v) := by
  simp only [placement_deriv_apply,connection,map_smul,smul_apply]

theorem curvature (G : X → Chart.Form X) (R : ℝ) (c : SpatialVector) (z u v w : X) :
    Chart.curvatureOp (Chart.christoffel (G ∘ placement R c)) z u v w =
      lengthScale R ^ 2 • Chart.curvatureOp (Chart.christoffel G) (placement R c z) u v w := by
  have he : Chart.christoffel (G ∘ placement R c) =
      lengthScale R • (Chart.christoffel G ∘ placement R c) := funext (connection G R c)
  have hd : fderiv ℝ (Chart.christoffel (G ∘ placement R c)) z =
      lengthScale R • (lengthScale R • fderiv ℝ (Chart.christoffel G) (placement R c z)) := by
    rw [he]
    exact (congrFun (fderiv_const_smul_field (𝕜 := ℝ)
      (f := Chart.christoffel G ∘ placement R c) (lengthScale R)) z).trans
      (congrArg (lengthScale R • ·) (derivative (Chart.christoffel G) R c z))
  rw [Chart.curvatureOp_apply,Chart.curvatureOp_apply,hd,connection]
  simp only [smul_apply,map_smul,sq,mul_smul,smul_add,smul_sub]

theorem ricci (G : X → Chart.Form X) (R : ℝ) (c : SpatialVector) (z : X) :
    Chart.ricci (G ∘ placement R c) z =
      lengthScale R ^ 2 • Chart.ricci G (placement R c z) := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  have he : Chart.ricciEnd (G ∘ placement R c) z v w =
      lengthScale R ^ 2 • Chart.ricciEnd G (placement R c z) v w :=
    ContinuousLinearMap.ext fun u => curvature G R c z u v w
  change Chart.traceL (E := X) (Chart.ricciEnd (G ∘ placement R c) z v w) = _
  rw [he,map_smul]
  rfl

end Curvature.Exterior.Rescale
