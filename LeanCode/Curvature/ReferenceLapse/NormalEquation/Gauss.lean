import Curvature.DivCurl.Components.Derivative
import Curvature.Optical.AngularGeometry.SlabCurvature
import Curvature.ReferenceLapse.NormalEquation

/-!
# The Gauss equations on the leaves of a slab

For `st:fd109-1:lapse-leaf` and the later leaf inputs. The curvature of a slab at a point, one-sided
at an included face, is the curvature of a local extension. The uncontracted Gauss equation and, in
a maximal vacuum slab, the contracted one then hold on every leaf, the faces included.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.ReferenceLapse.NormalEquation
open Atlas (coefficients coefficients_apply differential)
open Chart (Form Lin)
open Harmonic (X)
open NormalFoliation (slice space spaceL time k mean shape square)
open Optical.AngularGeometry (NormalSlab)
open Optical.AngularGeometry.NormalSlab
open Optical.ClosedData (coords)
open Optical.Slab (side)

local notation "I" => 𝓘(ℝ,X)

variable {J : Time.Domain} {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    {χ : OpenPartialHomeomorph M X} {W : Set (ℝ × X)} {n : ℝ × X → ℝ} {h : ℝ × X → Form X}
    {g : ℝ × X → Form (ℝ × X)} {z : ℝ × X} {t : ℝ} {x : M} {D : NormalSlab J X M}

namespace Extends
variable (e : Extends D χ W n h g)
include e

/-- The one-sided curvature in a chart is the curvature of the extension. -/
theorem curvature (hz : z ∈ side J.carrier X ∩ W) (a b c d : ℝ × X) :
    Chart.curvatureValue g z a b c d = D.metricIn χ z (D.RopIn χ z a b d) c := by
  have hc : EqOn (Chart.christoffel g) (D.ΓIn χ) (side J.carrier X ∩ W) := fun y hy =>
    (e.connection hy).symm
  rw [Chart.curvatureValue,RopIn,e.within hc e.block.ambient.smooth_christoffel hz,
    e.connection hz,← e.metric hz]
  rfl

variable [IsManifold I ∞ M]

theorem four_eq (ht : t ∈ J.carrier) (hx : x ∈ χ.source) (hz : (t,χ x) ∈ W) (a b c d : ℝ × X) :
    Chart.curvatureValue g (t,χ x) (frame χ (t,x) a) (frame χ (t,x) b) (frame χ (t,x) c)
      (frame χ (t,x) d) = D.four (t,x) a b c d := by
  rw [e.curvature ⟨⟨ht,mem_univ _⟩,hz⟩]
  exact D.four_frame (p := (t,x)) e.atlas ht hx (isOpen_univ (X := ℝ)) a b c d

end Extends

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The curvature depends on the germ of the metric. -/
theorem curvatureValue_congr {G G' : E → Form E} {y : E} (he : G =ᶠ[𝓝 y] G') (a b c d : E) :
    Chart.curvatureValue G y a b c d = Chart.curvatureValue G' y a b c d := by
  have hc : Chart.christoffel G =ᶠ[𝓝 y] Chart.christoffel G' := by
    filter_upwards [eventually_eventually_nhds.mpr he] with w hw
    change G =ᶠ[𝓝 w] G' at hw
    rw [Chart.christoffel,Chart.christoffel,hw.eq_of_nhds,hw.fderiv_eq]
  rw [Chart.curvatureValue,Chart.curvatureValue,Chart.curvatureOp,Chart.curvatureOp,
    hc.eq_of_nhds,hc.fderiv_eq,he.eq_of_nhds]

end

/-- The Gauss equation of a block at a point of its domain. -/
theorem block_gauss (B : NormalFoliation.Block W n h g) (hz : z ∈ W) (u v y w : X) :
    Chart.curvatureValue (slice h z.1) z.2 u v y w =
      Chart.curvatureValue g z (space u) (space v) (space y) (space w) -
        k n g z u y * k n g z v w + k n g z u w * k n g z v y := by
  have h₁ := (B.hypersurface z.1).gauss (x := z.2) hz u v y w
  have h₂ : spaceL X z.2 + (z.1,0) = z := by
    simp [space]
  have h₃ : Chart.curvatureValue (B.hypersurface z.1).g ((B.hypersurface z.1).L z.2)
      ((B.hypersurface z.1).L u) ((B.hypersurface z.1).L v) ((B.hypersurface z.1).L y)
      ((B.hypersurface z.1).L w) =
        Chart.curvatureValue g z (space u) (space v) (space y) (space w) := by
    change Chart.curvatureValue (fun q => g (q + (z.1,0))) (spaceL X z.2) (space u) (space v)
      (space y) (space w) = _
    rw [Chart.curvatureValue,Chart.curvatureOp_translate,h₂]
    rfl
  rw [h₃,B.hypersurface_b hz] at h₁
  change _ = Chart.curvatureValue (slice h z.1) z.2 u v y w - -1 * _ at h₁
  linarith only [h₁]

variable [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
private theorem frame_space (hχ : χ ∈ maximalAtlas I ∞ M) (hx : x ∈ χ.source) (t : ℝ) (u : X) :
    space (differential hχ hx u) = frame χ (t,x) (0,u) :=
  (frame_apply (p := (t,x)) hχ hx (0,u)).symm

/-- The uncontracted Gauss equation on a leaf. The slots are ordered as `g(R(u,v)w,y)`. -/
theorem gauss (ht : t ∈ J.carrier) (x : M) (u v y w : X) :
    (D.riemannian t ht).toSmoothMetric.four x u v y w =
      D.four (t,x) (0,u) (0,v) (0,y) (0,w) - D.k (t,x) u y * D.k (t,x) v w +
        D.k (t,x) u w * D.k (t,x) v y := by
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) x
  have hx := mem_chart_source X x
  obtain ⟨W,n,h,g,hz,e⟩ := extension_at (D := D) ht hχ hx
  have r := e.represents ht hx hz
  have hs (a b : X) := r.second_apply a b
  rw [(D.riemannian t ht).toSmoothMetric.four_inChart hχ hx u v y w,
    ← curvatureValue_congr r.metric,block_gauss e.block hz,frame_space hχ hx t u,
    frame_space hχ hx t v,frame_space hχ hx t y,frame_space hχ hx t w,e.four_eq ht hx hz]
  exact congrArg₂ (· + ·) (congrArg₂ (· - ·) rfl (congrArg₂ (· * ·) (hs u y) (hs v w)))
    (congrArg₂ (· * ·) (hs u w) (hs v y))

/-- The electric part of the curvature of a slab. -/
theorem electric_eq (e : Extends D χ W n h g) (ht : t ∈ J.carrier) (hx : x ∈ χ.source)
    (hz : (t,χ x) ∈ W) (u v : X) :
    NormalFoliation.electric n g (t,χ x) (differential e.atlas hx u) (differential e.atlas hx v) =
      D.four (t,x) (D.T (t,x)) (0,u) (D.T (t,x)) (0,v) := by
  have hT : NormalFoliation.normal n (t,χ x) = frame χ (t,x) (D.T (t,x)) := by
    rw [Optical.AngularGeometry.PositivePhase.frame_T e.atlas hx,NormalFoliation.normal,TIn,
      e.lapse ⟨⟨ht,mem_univ _⟩,hz⟩,time,Prod.smul_mk,smul_zero,smul_eq_mul,mul_one]
    rfl
  rw [NormalFoliation.electric_apply,hT,frame_space e.atlas hx t u,frame_space e.atlas hx t v,
    e.four_eq ht hx hz]

/-- The contracted Gauss equation on a leaf of a maximal vacuum slab. -/
theorem ricci_leaf (hv : D.Vacuum) (hm : D.Maximal) (ht : t ∈ J.carrier) (x : M) (u v : X)
    {b : Basis (Fin 3) ℝ (TangentSpace I x)}
    (hb : Observer.OrthoFrame (D.h t x).toBilinForm b) :
    (D.riemannian t ht).toSmoothMetric.ricciValue x u v =
      D.four (t,x) (D.T (t,x)) (0,u) (D.T (t,x)) (0,v) +
        ∑ i, D.k (t,x) u (b i) * D.k (t,x) v (b i) := by
  have hχ := chart_mem_maximalAtlas («I» := I) (n := ∞) x
  have hx := mem_chart_source X x
  obtain ⟨W,n,h,g,hz,e⟩ := extension_at (D := D) ht hχ hx
  have r := e.represents ht hx hz
  have hz' : (t,chartAt X x x) ∈ side J.carrier X ∩ W := ⟨⟨ht,mem_univ _⟩,hz⟩
  have h₁ := e.block.contracted_gauss hz (differential hχ hx u) (differential hχ hx v)
  rw [e.ricci_on hv hz',e.mean_zero hm hz',zero_mul,electric_eq e ht hx hz] at h₁
  let c := b.map (differential hχ hx).toLinearEquiv
  have hc : Observer.OrthoFrame (h (t,chartAt X x x)).toBilinForm c := r.frame hb
  have hs (w : X) (i : Fin 3) :
      k n g (t,chartAt X x x) (differential hχ hx w) (c i) = D.k (t,x) w (b i) := r.second_apply w (b i)
  have h₂ : square h (k n g) (t,chartAt X x x) (differential hχ hx u) (differential hχ hx v) =
      ∑ i, D.k (t,x) u (b i) * D.k (t,x) v (b i) := by
    rw [NormalFoliation.square_apply,← c.sum_repr (shape h (k n g) (t,chartAt X x x)
      (differential hχ hx v)),map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,smul_eq_mul,← hc.coord,ContinuousLinearMap.toBilinForm_apply,
      e.block.shape_lower hz,hs,hs,mul_comm]
  have h₃ := (Hypersurface.traces_inChart (D.riemannian t ht).toSmoothMetric hχ hx).1 u v
  rw [← ricci_congr r.metric] at h₃
  rw [h₂] at h₁
  rw [h₃]
  have h₄ : (0 : Form (ℝ × X)) (space (differential hχ hx u)) (space (differential hχ hx v)) = 0 := rfl
  linarith only [h₁,h₄]

end Curvature.ReferenceLapse.NormalEquation
