import Curvature.Restart.GraphSlab.Open

/-!
# Transport on the open graph product

For the common development in `st:a15-common:development`,
use the full-rank graph differential to transfer vacuum on an
open extension of both time faces. The spatial pullback has the
same induced form as the corresponding graph in the collar.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace Module
open scoped ENNReal ContDiff Topology Manifold Real Curvature.NormalFoliation
noncomputable section

namespace Curvature.Restart.GraphSlab
open Harmonic (X)
open Graph.Clock (graphMap)
open NormalFoliation (Data)
open Temporal (Leaf inclusion FlatChart)
local notation "S" => 𝓘(ℝ,X)
local notation "A" => 𝓘(ℝ,ℝ × X)
local notation "R" => 𝓘(ℝ,ℝ)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    [IsManifold S ∞ Y] [ConnectedSpace Y] [T2Space Y] [SecondCountableTopology Y]
    {J I : Opens ℝ}
variable {g₀ : BilinearField S Y} {d : Data (E := X) I Y} {f : J × Y → I}
    {a C l U : ℝ} (h : GraphProduct g₀ d f a C l U)

include h

theorem vacuum : (lorentzian h).toSmoothMetric.Vacuum := by
  intro q
  ext v
  rw [(lorentzian h).toSmoothMetric.ricciJet_map d.smooth
    (h.ordered.graph_smooth.mdifferentiable (by simp))
    (chartExtensions_of_smooth h.ordered.graph_smooth) rfl (fun _ _ _ => rfl),h.vacuum]
  rfl

theorem leaf_pullback (s : domain h) :
    letI := charts h
    inducedField S S (identify h s)
      (inducedField S A (inclusion (domain h) clock s) (metric d f)) =
      GraphProduct.γ d f (time h s) := by
  letI := charts h
  letI := leafManifold h
  let j := inclusion (domain h) (clock (J := J) (Y := Y)) s
  let e := identify h s
  funext y
  have hi := (inclusion_smooth h s).mdifferentiable (by simp) (e y)
  have he' := e.contMDiff.mdifferentiable (by simp) y
  have hg := h.ordered.graph_smooth.mdifferentiable (by simp) (j (e y))
  have hd (v : TangentSpace S y) :
      mfderiv S A (fun x => (f (time h s,x),x)) y v =
        mfderiv A A (graphMap f) (j (e y)) (mfderiv S A j (e y) (mfderiv S S e y v)) :=
    (mfderiv_comp_apply (f := j ∘ e) y hg (hi.comp y he') v).trans
      (congrArg (mfderiv A A (graphMap f) (j (e y))) (mfderiv_comp_apply y hi he' v))
  ext u v
  rw [GraphProduct.γ,inducedField_apply,inducedField_apply,inducedField_apply,hd,hd]
  rfl

end Curvature.Restart.GraphSlab
