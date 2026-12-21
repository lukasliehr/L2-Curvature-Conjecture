import Curvature.Regional.ChartMeasures.Leaf
import Curvature.Registration.Family.Caps.Transfer

/-!
# Leaf metric in the parameters of a regional chart

Differentiate the spatial inclusion at fixed time. The ambient
derivative is taken within the parameter domain, which also gives
the stated formula for a chart ending on the last time face.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Regional.Balance.Chart
open Registration
open Bel (ChartPoint ChartSpace Region)
local notation "L" => 𝓡∂ 4
local notation "D₄" => 𝓘(ℝ,ChartPoint)
local notation "S" => 𝓘(ℝ,ChartSpace)
local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {terminal : Bool} {R : UnitSlab terminal} {B : Region} (A : Chart R B) (r : R.J)
    {x : ChartSpace}

def leafCoordinates : MetricCoordinates S (R.Slice r) :=
  MetricCoordinates.ofOpen (A.leafChart r) ((A.leafChart_smooth r).of_le (by simp))
    ((A.leafChart_inverse r).of_le (by simp))

theorem leaf_tangent (hx : x ∈ B.spatialSlice r.val) (v : ChartSpace) :
    mfderiv S L (R.j r) (A.leafChart r x) (mfderiv S S (A.leafChart r) x v) =
      A.dY (r.val,x) (0,v) := by
  let i : ChartSpace → ChartPoint := fun y => (r.val,y)
  have hn := (A.leafChart r).open_source.mem_nhds hx
  have hi : HasFDerivAt i (ContinuousLinearMap.inr ℝ ℝ ChartSpace) x :=
    (hasFDerivAt_const (𝕜 := ℝ) r.val x).prodMk (hasFDerivAt_id _)
  have hp := ((A.leafChart_smooth r).contMDiffAt hn).mdifferentiableAt (by simp)
  have hd : MDifferentiableWithinAt D₄ L A.Y B.O (i x) :=
    (A.smooth _ hx).mdifferentiableWithinAt (by simp)
  have H := mfderivWithin_comp (f := i) x hd hi.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
    (show MapsTo i (A.leafChart r).source B.O from fun _ h => h)
    (uniqueDiffWithinAt_of_mem_nhds (𝕜 := ℝ) hn).uniqueMDiffWithinAt
  have he : A.Y ∘ i =ᶠ[𝓝 x] R.j r ∘ A.leafChart r :=
    eventually_of_mem hn fun _ hy => (A.leafChart_apply r hy).symm
  have hj : ContMDiff S L ∞ (R.j r) := (R.slab.level r).smooth
  rw [mfderivWithin_of_mem_nhds hn,mfderivWithin_of_mem_nhds hn,mfderiv_eq_fderiv,hi.fderiv,
    he.mfderiv_eq,mfderiv_comp _ (hj.mdifferentiable (by simp) _) hp] at H
  exact DFunLike.congr_fun H v

theorem leaf_metric (hx : x ∈ B.spatialSlice r.val) (v w : ChartSpace) :
    inducedField S S (A.leafChart r) (R.γ r) x v w = B.g (r.val,x) (0,v) (0,w) := by
  rw [inducedField_apply,UnitSlab.γ,inducedField_apply,A.leaf_tangent r hx,A.leaf_tangent r hx]
  change R.g (A.leafChart r x).val _ _ = _
  rw [A.leafChart_apply r hx]
  exact A.metric _ hx _ _

theorem leaf_density (hx : x ∈ B.spatialSlice r.val) :
    B.leafDensity (r.val,x) = (A.leafCoordinates r).density b₀ (R.γ r) x := by
  have he : (A.leafCoordinates r).paramD x = mfderiv S S (A.leafChart r) x :=
    mfderivWithin_of_mem_nhds ((A.leafChart r).open_source.mem_nhds hx)
  have hr : IsRiemannian S (R.γ r) := (R.slab.level r).spatial
  rw [hr.chart_density b₀ _ (show x ∈ (A.leafCoordinates r).source from hx),
    Region.leafDensity]
  congr 2
  ext i j
  simp only [Matrix.of_apply,Bel.Region.basis_succ,Chart.gram_apply,
    OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,MetricCoordinates.form_apply,he]
  exact (A.leaf_metric r hx (Sobolev.axis i) (Sobolev.axis j)).symm

end Curvature.Regional.Balance.Chart
