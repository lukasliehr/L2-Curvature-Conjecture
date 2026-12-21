import Curvature.Registration.Strip.Chart
import Curvature.Harmonic.ChartBounds.Coordinates

/-!
# Pulling a terminal reference form back to the physical chart

For `st:fm188-1:family` and `st:a2-registered-family:windows`,
evaluate both tangent slots at the differential of y/4. The tensor
on the reference cap can carry a separate scalar factor, equal to
one for the metric and four for the second form.
-/

open Filter MeasureTheory Module Set Metric Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Family
open Harmonic (X metricMatrix)
open Extension.Classical (Sym matrixField)
open Extension.Classical.Final (metricField)
local notation "S" => 𝓘(ℝ,X)
variable {K v₀ : ℝ} {W : StripWindow K v₀} {R : UnitSlab true}
    {y : OpenPartialHomeomorph (W.Original W.b) X}

def divide : X →L[ℝ] X := (4:ℝ)⁻¹ • ContinuousLinearMap.id ℝ X

theorem chart_value {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold S ∞ M]
    {χ : OpenPartialHomeomorph M X} (hχ : χ ∈ maximalAtlas S ∞ M)
    {k : BilinearField S M} {u : X → Sym} {x : M} (hx : x ∈ χ.source)
    (hu : matrixField u (χ x) = metricMatrix χ k (χ x)) (v w : TangentSpace S x) :
    metricField u (χ x) (mfderiv S S χ x v) (mfderiv S S χ x w) = k x v w := by
  let L := Atlas.differential hχ hx
  have he : RicciCoordinates.form (matrixField u (χ x)) = Atlas.coefficients χ k (χ x) := by
    rw [hu]
    exact congrFun (Harmonic.field_metricMatrix χ k) (χ x)
  change RicciCoordinates.form (matrixField u (χ x)) (L v) (L w) = _
  rw [he,Atlas.coefficients_apply hχ hx]
  exact congrArg₂ (fun a b => k x a b) (L.symm_apply_apply v) (L.symm_apply_apply w)

theorem quarter_differential (R : UnitSlab true) (hy : y ∈ maximalAtlas S ∞ (W.Original W.b))
    {x : W.Original W.b} (hx : x ∈ y.source) (v : TangentSpace S x) :
    mfderiv S S (quarter W R y) x v =
      mfderiv S S R.ι (divide (y x)) (divide (mfderiv S S y x v)) := by
  have hd := (contMDiffAt_of_mem_maximalAtlas hy hx).mdifferentiableAt (by simp)
  have he : ⇑(quarter W R y) = R.ι ∘ divide ∘ y := rfl
  rw [he,mfderiv_comp_apply _ (R.ι.mdifferentiable (by simp) _)
    (divide.differentiableAt.mdifferentiableAt.comp _ hd),
    mfderiv_comp_apply _ divide.differentiableAt.mdifferentiableAt hd,
    mfderiv_eq_fderiv,divide.fderiv]
  rfl

theorem quarter_pullback (hy : y ∈ maximalAtlas S ∞ (W.Original W.b))
    (d : ℝ) (u : X → Sym) (k : BilinearField S (W.Original W.b))
    (L : BilinearField S (R.Slice (UnitTime.zero true)))
    (hL : inducedField S S R.ι L = fun x => d • metricField u ((4:ℝ) • x))
    (he : EqOn (matrixField u) (metricMatrix y k) (closedBall 0 1))
    (x : W.Original W.b) (hx : x ∈ (quarter W R y).source) :
    inducedField S S (quarter W R y) L x = (d/16) • k x := by
  rw [StripChart.source] at hx
  have H := chart_value hy hx.1 (he (ball_subset_closedBall hx.2))
  have h₀ : (4:ℝ) • divide (y x) = y x := smul_inv_smul₀ (by norm_num : (4:ℝ) ≠ 0) _
  ext v w
  rw [inducedField_apply,quarter_differential R hy hx.1,quarter_differential R hy hx.1]
  change inducedField S S R.ι L (divide (y x)) (divide (mfderiv S S y x v))
    (divide (mfderiv S S y x w)) = _
  rw [hL]
  dsimp only
  rw [h₀]
  change d * metricField u (y x) ((4:ℝ)⁻¹ • mfderiv S S y x v)
    ((4:ℝ)⁻¹ • mfderiv S S y x w) = d/16 * k x v w
  rw [map_smul (metricField u (y x)),smul_apply,map_smul,H]
  simp only [smul_eq_mul]
  ring

end Curvature.Registration.Family
