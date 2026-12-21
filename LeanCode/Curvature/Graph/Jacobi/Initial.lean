import Curvature.Graph.Jacobi.Basic
import Curvature.Graph.WeakCoordinates.Basic
import Curvature.Hypersurface.Frames
import Curvature.Harmonic.ChartBounds.Coordinates

/-!
# The lapse, mean and curvature square on the initial slice

For `st:graph-a:jacobi` take the mean evolution equation of the
actual product collar. The spatial derivatives of the initial lapse
vanish because the entire initial value is one.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace Module
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
open scoped Curvature.NormalFoliation
noncomputable section

namespace Curvature.Graph.Jacobi

open Sobolev (axis)
open NormalFoliation (time space k sliceGamma)
open RicciCoordinates (Mat)
local notation "b₀" => Initial.basis
local notation "S" => 𝓘(ℝ,X)
local notation "A₄" => 𝓘(ℝ,Param)


open WaveAtlas (Collar CollarParameters)
open NormalFoliation (box box_target box_atlas)
variable {c : CollarParameters} {D : MaximalData} (C : Collar c D)
    {χ : OpenPartialHomeomorph D.M X} (hχ : χ ∈ maximalAtlas S ∞ D.M)
    {O : Set Einstein.X} {V : Set Param} {G : MetricField} {Z : WaveMap} {x : X}

local notation "F₀" => Atlas.coefficients (box c.origin χ) C.d.metric
local notation "N₀" => C.d.lapseIn χ
local notation "h₀" => C.d.spatialIn χ
local notation "W₀" => Set.prod (c.interval : Set ℝ) χ.target


theorem initial_forms (y : D.M) :
    C.d.H (c.origin,y) = 0 ∧ C.d.kSquared (c.origin,y) = Initial.normSq D.metric D.k y := by
  letI := tangent_finite S y
  obtain ⟨e,he⟩ := D.metric.exists_ortho y
  have hh : Observer.OrthoFrame (inducedField S A₄ (fun p : D.M => (c.origin,p))
      C.d.metric y).toBilinForm e := by
    rw [C.d.leaf_metric]
    exact C.initial_metric.symm ▸ he
  have hm : (C.d.embedded c.origin).form = D.k :=
    (C.d.second_eq c.origin).symm.trans C.initial_second
  have hi : Initial.inverseGram D.metric e = 1 := by
    have hu : (Matrix.of fun i j => D.metric.flat y (e i) (e j)) = 1 := by
      ext i j
      rw [Matrix.of_apply,Matrix.one_apply]
      exact he i j
    rw [Initial.inverseGram,hu,inv_one]
  rw [NormalFoliation.Data.H,NormalFoliation.Data.kSquared,
    (C.d.embedded c.origin).mean_eq_sum e hh,(C.d.embedded c.origin).normSq_eq_sum e hh,hm]
  constructor
  · have hu := D.maximal y
    rw [Initial.trace_components D.metric D.k e,hi] at hu
    simpa [Matrix.one_apply] using hu
  · rw [Initial.normSq_components D.metric D.k e,hi]
    simp [Matrix.one_apply,sq]

theorem lapse_constant (χ : OpenPartialHomeomorph D.M X) :
    NormalFoliation.slice (C.d.lapseIn χ) 0 = fun _ => 1 :=
  funext fun _ => C.initial_lapse _

include hχ

theorem initial_lapse_space (hx : x ∈ χ.target) (u : X) :
    fderiv ℝ N₀ (0,x) (space u) = 0 := by
  have h := (C.d.block c.origin hχ).dn (z := (0,x)) ⟨c.origin.property,hx⟩
  have he := NormalFoliation.slice_derivative h
  change fderiv ℝ (NormalFoliation.slice N₀ 0) x = _ at he
  rw [lapse_constant C,fderiv_const_apply] at he
  exact (DFunLike.congr_fun he u).symm

theorem initial_mean (hx : x ∈ χ.target) :
    NormalFoliation.mean h₀ (k N₀ F₀) (0,x) = 0 := by
  obtain ⟨y,hy,rfl⟩ := χ.surjOn hx
  exact (C.d.H_inChart c.origin hχ c.origin hy).symm.trans (initial_forms C y).1

theorem initial_height (hx : x ∈ χ.target) :
    fderiv ℝ (NormalFoliation.mean h₀ (k N₀ F₀)) (0,x) (time X) =
      Initial.normSq D.metric D.k (χ.symm x) := by
  obtain ⟨y,hy,rfl⟩ := χ.surjOn hx
  have hn : (0,χ y) ∈ (box c.origin χ).target := by
    rw [box_target]
    exact ⟨c.origin.property,χ.map_source hy⟩
  have he := C.d.mean_evolution hχ c.origin hy
  have hd := (C.d.H_coords c.origin hχ).eventuallyEq_of_mem
    ((box c.origin χ).open_target.mem_nhds hn)
  have hl : Chart.scalarLaplace (Atlas.coefficients χ (C.d.h c.origin))
      (NormalFoliation.slice N₀ c.origin) (χ y) = 0 := by
    have hs : NormalFoliation.slice N₀ c.origin = fun _ => 1 := lapse_constant C χ
    simp [hs,Chart.scalarLaplace,Chart.metricTrace,Chart.scalarHessian,Chart.oneFormD]
  have hi : C.d.lapseValue (c.origin,y) = 1 := C.initial_lapse _
  rw [hl,hi,(initial_forms C y).2,SmoothMetric.ricciValue,C.vacuum] at he
  rw [χ.left_inv hy,← hd.fderiv_eq]
  simpa only [neg_zero,zero_add,one_mul,zero_apply,add_zero] using! he

theorem spatial_coefficients (hx : x ∈ χ.target) (p : Slope) (Q : Hess) :
    spatialTerm h₀ (0,x) p Q = ∑ i, ∑ j,
      (Harmonic.metricMatrix χ D.g x)⁻¹ i j * (Q (axis i) (axis j) -
       ∑ l, RicciCoordinates.Γ (Harmonic.metricMatrix χ D.g) l i j x * p (axis l)) := by
  have hh : NormalFoliation.slice h₀ 0 = Atlas.coefficients χ D.g := by
    funext y
    change Atlas.coefficients χ (C.d.h 0) y = _
    rw [C.initial_metric]
  have h₁ : h₀ (0,x) = Atlas.coefficients χ D.g x := congrFun hh x
  rw [spatialTerm,h₁,Harmonic.gram_metricMatrix]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
  have hΓ : sliceGamma h₀ (0,x) = Chart.christoffel (Atlas.coefficients χ D.g) x :=
    congrArg (fun w => Chart.christoffel w x) hh
  rw [hΓ,Graph.applied_sum p]
  simp only [RicciCoordinates.Γ_chart (Harmonic.metricMatrix_two D.metric hχ)
    (Harmonic.smooth_metricMatrix D.metric hχ) hx,Harmonic.field_metricMatrix,smul_eq_mul]
  rfl

end Curvature.Graph.Jacobi
