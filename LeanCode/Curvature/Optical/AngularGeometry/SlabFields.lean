import Curvature.Geometry.Clock
import Curvature.Geometry.LapseEquation
import Curvature.Optical.AngularGeometry.Riemann
import Curvature.Optical.AngularGeometry.Slab

/-!
# First order fields on a normal product

For `st:fm114-1:geometry`. The tangent space at `(t,x)` is `ℝ × T_xΣ` and `T_xΣ` is the model
space, read in the preferred chart at x. Differentials and covariant derivatives are taken within
the slab in that chart, so they are one-sided at an included endpoint. The second form has the
sign `k(X,Y) = -g(D_X T,Y)`. Vacuum and maximality are predicates on the slab.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.AngularGeometry.NormalSlab

open Atlas (coefficients differential coefficients_apply)
open Chart (Form Lin traceL)
open ClosedData (productForm productForm_apply coords)
open Slab (side coord)
open scoped NormalFoliation

variable {J : Time.Domain} {E M F Θ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]

local notation "𝓢" => 𝓘(ℝ,E)

section Representatives

/-- The differential of a product chart. The time component is unchanged. -/
def frame (χ : OpenPartialHomeomorph M E) (p : ℝ × M) : Lin (ℝ × E) (ℝ × E) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (mfderiv 𝓢 𝓢 χ p.2 : E →L[ℝ] E)

/-- The components of a vector field in a product chart. -/
def rep (χ : OpenPartialHomeomorph M E) (Y : ℝ × M → ℝ × E) (z : ℝ × E) : ℝ × E :=
  frame χ (z.1,χ.symm z.2) (Y (z.1,χ.symm z.2))

/-- The spacetime differential of a function, within the slab. -/
def diff (J : Time.Domain) (f : ℝ × M → F) (p : ℝ × M) : Lin (ℝ × E) F :=
  fderivWithin ℝ (coord (chartAt E p.2) f) (side J.carrier E) (coords (chartAt E p.2) p)

end Representatives

variable (D : NormalSlab J E M) (p : ℝ × M)

/-- The spacetime metric at a point. -/
def metric : Form (ℝ × E) := productForm (D.n p) (D.h p.1 p.2)

/-- The future unit normal `n⁻¹∂_t`. -/
def T : ℝ × E := ((D.n p)⁻¹,0)

/-- The derivative `Tf` along the unit normal. -/
def rate (f : ℝ × M → ℝ) : ℝ := (D.n p)⁻¹ * derivWithin (fun s => f (s,p.2)) J.carrier p.1

/-- The slice gradient of a function. -/
def grad (f : ℝ × M → ℝ) : E := gradient 𝓢 (D.h p.1) (fun x => f (p.1,x)) p.2

/-- The length of a slice vector. -/
def length (v : E) : ℝ := √(D.h p.1 p.2 v v)

/-- The connection coefficients in a product chart. -/
def ΓIn (χ : OpenPartialHomeomorph M E) (z : ℝ × E) : Lin (ℝ × E) (Lin (ℝ × E) (ℝ × E)) :=
  (ContinuousLinearMap.compL ℝ (ℝ × E) (Lin (ℝ × E) ℝ) (ℝ × E) (D.metricIn χ z).inverse).comp
    (Chart.koszul (fderivWithin ℝ (D.metricIn χ) (side J.carrier E) z))

/-- The covariant derivative in a product chart. -/
def covIn (χ : OpenPartialHomeomorph M E) (Y : ℝ × E → ℝ × E) (z : ℝ × E) :
    Lin (ℝ × E) (ℝ × E) :=
  fderivWithin ℝ Y (side J.carrier E) z + (D.ΓIn χ z).flip (Y z)

/-- The covariant derivative `X ↦ D_X Y` of the spacetime metric. -/
def cov (Y : ℝ × M → ℝ × E) : Lin (ℝ × E) (ℝ × E) :=
  D.covIn (chartAt E p.2) (rep (chartAt E p.2) Y) (coords (chartAt E p.2) p)

/-- The second form `k(X,Y) = -g(D_X T,Y)` on slice vectors. -/
def k : Form E := -((ContinuousLinearMap.inr ℝ ℝ E).precomp ℝ).comp
  ((D.metric p).comp ((D.cov p D.T).comp (.inr ℝ ℝ E)))

/-- The slice metric at a point. -/
def slice : Form E := D.h p.1 p.2

/-- The mean curvature `tr k` for the slice metric. -/
def mean : ℝ := traceL ((D.slice p).inverse.comp (D.k p))

/-- Every slice is maximal, the ones at the included endpoints too. -/
def Maximal : Prop := ∀ p : ℝ × M, p.1 ∈ J.carrier → D.mean p = 0

variable [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The vacuum equation on the open time interior. By `ricci_zero` the one-sided Ricci
form is also zero at an included endpoint. -/
def Vacuum : Prop := D.ambient.smooth.Vacuum

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem metric_apply (u v : ℝ × E) :
    D.metric p u v = -(D.n p)^2 * u.1 * v.1 + D.h p.1 p.2 u.2 v.2 := productForm_apply _ _ _ _

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem k_apply (u v : E) : D.k p u v = -D.metric p (D.cov p D.T (0,u)) (0,v) := rfl

omit [TopologicalSpace M] [ChartedSpace E M] in
private theorem ricci_near {g g' : E → Form E} {x : E} (he : g =ᶠ[𝓝 x] g') :
    Chart.ricci g x = Chart.ricci g' x := by
  have hc : Chart.christoffel g =ᶠ[𝓝 x] Chart.christoffel g' := by
    filter_upwards [eventually_eventually_nhds.mpr he] with y hy
    change g =ᶠ[𝓝 y] g' at hy
    rw [Chart.christoffel,Chart.christoffel,hy.eq_of_nhds,hy.fderiv_eq]
  rw [Chart.ricci,Chart.ricci,Chart.ricciEnd,Chart.ricciEnd,Chart.curvatureOp,Chart.curvatureOp,
    hc.eq_of_nhds,hc.fderiv_eq]

variable {D} {χ : OpenPartialHomeomorph M E} {Ξ : Set Θ}

theorem chart_ricci (hv : D.Vacuum) (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hΞ : IsOpen Ξ) :
    ∀ z ∈ (D.chart hχ hΞ).interiorSet, Chart.ricci (D.chart hχ hΞ).g z = 0 := by
  rintro z ⟨hz,-,hy⟩
  have ht : z.1 ∈ interior J.carrier := by
    rw [show (D.chart hχ hΞ).S = J.carrier ×ˢ univ from rfl,interior_prod_eq] at hz
    exact hz.1
  let s : times J := ⟨z.1,ht⟩
  let q : times J × M := (s,χ.symm z.2)
  have hq : q ∈ (NormalFoliation.box s χ).source := by
    rw [NormalFoliation.box_source]
    exact ⟨mem_univ _,χ.map_target hy⟩
  have hc : NormalFoliation.box s χ q = z := Prod.ext rfl (χ.right_inv hy)
  have h := D.ambient.vacuum_inChart s hχ hq (hv q)
  rw [hc] at h
  have he : coefficients (NormalFoliation.box s χ) D.ambient.metric =ᶠ[𝓝 z] D.metricIn χ := by
    filter_upwards [(NormalFoliation.box s χ).open_target.mem_nhds
      (hc ▸ (NormalFoliation.box s χ).map_source hq)] with w hw
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    exact (D.ambient.box_formula s hχ hw u v).trans (D.metricIn_apply χ w u v).symm
  exact (ricci_near he).symm.trans h

/-- In a vacuum the one-sided Ricci form is zero at every point of the slab. -/
theorem ricci_zero (hv : D.Vacuum) (hχ : χ ∈ maximalAtlas 𝓢 ∞ M) (hΞ : IsOpen Ξ) {z : ℝ × E}
    (hz : z.1 ∈ J.carrier ∧ z.2 ∈ χ.target) (Y Z : ℝ × E) :
    (D.chart hχ hΞ).ricci z Y Z = 0 :=
  LocalMetric.ricci_zero (P := D.chart hχ hΞ) (chart_ricci hv hχ hΞ) (mem_patchK.mpr hz) Y Z

end Curvature.Optical.AngularGeometry.NormalSlab
