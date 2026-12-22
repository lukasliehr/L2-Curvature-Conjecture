import Curvature.Optical.CutTrace.Transport
import Curvature.Optical.Estimates.Abelian
import Curvature.Optical.Hodge.Analysis.Frame

/-!
# Rotation form in the given parameter coordinates

Use the positive frame in the Hodge chart rather than choosing a
new frame for the curvature formula. The formula is pointwise on
the parameter plane at every time, including either cap.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Optical.CutTrace

open Sharp (X time slab)
open Sharp.Frame (basis)
open Atlas

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {s t : ℝ} (H : Hodge.Setting s E M) (ht : t ∈ Icc 0 s)

local notation "I" => 𝓘(ℝ,X)
local notation "ξ" => OpenPartialHomeomorph.refl X

def planeFrame : Surface.Frame (E := X) (M := X) (fun x => H.γ (t,x)) univ where
  dimension := finrank_euclideanSpace_fin
  metric := H.γ_metric ht
  isOpen := isOpen_univ
  e := H.axis t
  smooth i := (H.axis_smooth ht i).contMDiffOn
  ortho x _ := H.parallel.ortho _ ht x

private theorem standard_vector (Y : TangentField X X) :
    vectorCoords ξ Y = fun y => (Y y : X) := by
  funext y
  have hc : ξ ∈ maximalAtlas I ∞ X := chart_mem_maximalAtlas 0
  change vectorCoords ξ Y (ξ y) = _
  rw [vectorCoords_apply hc (mem_univ _)]
  change mfderiv I I (id : X → X) y (Y y) = _
  rw [mfderiv_id]
  rfl

theorem axis_derivative (x u : X) (i : Pair) :
    (H.γ_metric ht).vectorDerivative (H.axis t i) x u =
      fderiv ℝ (fun y => H.e t y i) x u +
        Chart.christoffel (fun y => H.γ (t,y)) x u (H.e t x i) := by
  have hc : ξ ∈ maximalAtlas I ∞ X := chart_mem_maximalAtlas 0
  have hd := (H.γ_metric ht).vectorDerivative_inChart hc (p := x) (mem_univ _)
    ((H.axis_smooth ht i).mdifferentiable (by simp) x) u
  have he : coefficients ξ (fun y => H.γ (t,y)) = fun y => H.γ (t,y) :=
    Temporal.Interior.coefficients_refl _
  have hi (v : TangentSpace I x) : differential hc (show x ∈ (ξ).source from mem_univ _) v = v := by
    change mfderiv I I (id : X → X) x v = _
    rw [mfderiv_id]
    rfl
  rw [standard_vector,he,hi,hi,hi] at hd
  exact hd

theorem rotation_component (i : Pair) :
    Abelian.component (planeFrame H ht) i = fun x => rotation H i (t,x) := by
  funext x
  exact congrArg (fun w : X => H.γ (t,x) w (H.e t x 1)) (axis_derivative H ht x (basis i) 0)

include ht in
theorem weightedGauss_eq (x : X) :
    weightedGauss H (t,x) =
      fderiv ℝ (fun y => rotation H 0 (t,y)) x (Sobolev.axis 1) -
      fderiv ℝ (fun y => rotation H 1 (t,y)) x (Sobolev.axis 0) := by
  have hc : ξ ∈ maximalAtlas I ∞ X := chart_mem_maximalAtlas 0
  have he : coefficients ξ (fun y => H.γ (t,y)) = fun y => H.γ (t,y) :=
    Temporal.Interior.coefficients_refl _
  have hi (v : TangentSpace I x) : differential hc (show x ∈ (ξ).source from mem_univ _) v = v := by
    change mfderiv I I (id : X → X) x v = _
    rw [mfderiv_id]
    rfl
  have hk : (planeFrame H ht).K x = gauss H (t,x) := by
    have h := (H.γ_metric ht).four_inChart hc (p := x) (mem_univ _)
      (H.e t x 0) (H.e t x 1) (H.e t x 0) (H.e t x 1)
    rw [he,hi,hi] at h
    exact h
  have hf : Abelian.frameMatrix (planeFrame H ht) x = Tensor.transition (H.e t x) basis := by
    ext i j
    rw [Tensor.transition_apply,Basis.dualBasis_apply]
    simp only [basis,OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr]
    rfl
  have hm : Abelian.metricMatrix (fun y => H.γ (t,y)) x = H.gram (t,x) := by
    ext i j
    rw [H.gram_apply]
    rfl
  have hb (i : Pair) : basis i = Sobolev.axis i := by simp [basis,Sobolev.axis]
  have h := Abelian.coordinates (planeFrame H ht) x
  rw [hf,Real.sign_of_pos (H.positive t ht x),hk,hm,rotation_component H ht,
    rotation_component H ht,hb 0,hb 1] at h
  rw [weightedGauss,Hodge.Geometry.J]
  linarith only [h]

end Curvature.Optical.CutTrace
