import Curvature.Restart.GraphProduct.Metric
import Curvature.Harmonic.SmallCarrier.Model

/-!
# Full graph fibres of the product clock

In `st:fd205-2:graph-product`, pull the label atlas onto the
entire fibre inside the open image. The time tangent component
vanishes exactly on the differential image of that fibre.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Real Curvature.NormalFoliation
noncomputable section

namespace Curvature.Restart
open Harmonic (X)
open NormalFoliation (Data)
open Graph
open Graph.Clock (speed slope graphMap Ordered Spacelike spatialGradient)
local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,ℝ × X)
local notation "R" => 𝓘(ℝ,ℝ)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    {J I : Opens ℝ}

namespace GraphProduct

variable {g₀ : BilinearField S Y} {d : Data (E := X) I Y} {f : J × Y → I}
    {a C l U : ℝ} (h : GraphProduct g₀ d f a C l U)

def level (h : GraphProduct g₀ d f a C l U) (s : J) : Set (I × Y) :=
  {p ∈ range (graphMap f) | h.ordered.theta p = s.val}

theorem level_eq (s : J) :
    h.level s = range (fun y => (f (s,y),y)) := by
  ext p
  constructor
  · rintro ⟨⟨⟨r,y⟩,rfl⟩,he⟩
    rw [h.ordered.theta_apply] at he
    have hh : r = s := Subtype.ext he
    subst r
    exact ⟨y,rfl⟩
  · rintro ⟨y,rfl⟩
    exact ⟨⟨(s,y),rfl⟩,h.ordered.theta_apply (s,y)⟩

def labels (h : GraphProduct g₀ d f a C l U) (s : J) : h.level s ≃ₜ Y where
  toFun p := p.val.2
  invFun y := ⟨(f (s,y),y),⟨(s,y),rfl⟩,h.ordered.theta_apply (s,y)⟩
  left_inv p := by
    obtain ⟨y,hy⟩ := (h.level_eq s).le p.property
    apply Subtype.ext
    dsimp only
    rw [← hy]
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := (h.slice_smooth s).continuous.subtype_mk _

@[implicit_reducible] def charts (h : GraphProduct g₀ d f a C l U) (s : J) :
    ChartedSpace X (h.level s) := Harmonic.SmallCarrier.inducedCharts (h.labels s)

theorem level_manifold (s : J) : letI := h.charts s
    IsManifold S ∞ (h.level s) := Harmonic.SmallCarrier.inducedManifold (h.labels s)

def identify (h : GraphProduct g₀ d f a C l U) (s : J) : letI := h.charts s
    Diffeomorph S S Y (h.level s) ∞ :=
  letI := h.charts s
  (Harmonic.SmallCarrier.inducedDiffeomorph (h.labels s)).symm

theorem identify_apply (s : J) (y : Y) : (h.identify s y).val = (f (s,y),y) := rfl

theorem inverse_level (s : J) (y : Y) :
    h.ordered.diffeo.symm (h.ordered.into (s,y)) = (s,y) :=
  h.ordered.diffeo.symm_apply_apply _

theorem level_derivative (s : J) (y : Y) (v : TangentSpace S y) :
    mfderiv S A (fun x => h.ordered.diffeo.symm (h.ordered.into (s,x))) y v = (0,v) := by
  have he : (fun x => h.ordered.diffeo.symm (h.ordered.into (s,x))) =
      (fun x => (s,x)) := funext (h.inverse_level s)
  change (mfderiv S A (fun x => h.ordered.diffeo.symm (h.ordered.into (s,x))) y v : ℝ × X) = _
  rw [he]
  exact NormalFoliation.leaf_deriv s y v

theorem level_image (s : J) (y : Y) :
    LinearMap.range (mfderiv S A (fun x => (f (s,x),x)) y).toLinearMap =
      LinearMap.ker (mvfderiv A h.ordered.theta (graphMap f (s,y))).toLinearMap := by
  ext v
  change (∃ w, mfderiv S A (fun x => (f (s,x),x)) y w = v) ↔
    mvfderiv A h.ordered.theta (graphMap f (s,y)) v = 0
  have he (w : TangentSpace S y) : mfderiv S A (fun x => (f (s,x),x)) y w =
      mfderiv A A (graphMap f) (s,y) (0,w) := by
    have hh := mfderiv_comp_apply y (h.ordered.graph_smooth.mdifferentiable (by simp) (s,y))
      ((NormalFoliation.leaf_smooth (E := X) s).mdifferentiable (by simp) y) w
    rw [NormalFoliation.leaf_deriv] at hh
    exact hh
  constructor
  · rintro ⟨w,rfl⟩
    rw [he,h.ordered.theta_derivative]
  · obtain ⟨u,rfl⟩ := (h.ordered.bijective_derivative (s,y)).2 v
    rw [h.ordered.theta_derivative]
    intro hu
    exact ⟨(u : ℝ × X).2,(he _).trans (congrArg _ (Prod.ext hu.symm rfl))⟩

end GraphProduct
end Curvature.Restart
