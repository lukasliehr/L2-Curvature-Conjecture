import Curvature.Restart.GraphSlab.Open.Basic

/-!
# The clock gradient under the product diffeomorphism

In `st:fd205-2:cauchy`, the ambient metric and the graph clock
are pulled back together. The full graph differential carries
the clock gradient and hence the future normal to the originals.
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

theorem invertible (q : J × Y) : (mfderiv A A (graphMap f) q).IsInvertible := by
  letI := tangent_finite A q
  letI : T2Space (TangentSpace A q) := inferInstanceAs (T2Space (ℝ × X))
  letI : T2Space (TangentSpace A (graphMap f q)) := inferInstanceAs (T2Space (ℝ × X))
  exact ⟨(LinearEquiv.ofBijective (mfderiv A A (graphMap f) q).toLinearMap
    (h.ordered.bijective_derivative q)).toContinuousLinearEquiv,rfl⟩

theorem lorentzian : IsLorentzian A (metric d f) := by
  refine ⟨smooth_inducedField d.smooth (h.ordered.graph_smooth.mdifferentiable (by simp))
    (chartExtensions_of_smooth h.ordered.graph_smooth) ?_,by simp [finrank_prod],fun q => ?_⟩
  · intro q v w he
    apply (invertible h q).injective
    apply d.smooth.nondegenerate
    apply ContinuousLinearMap.ext
    intro z
    obtain ⟨u,rfl⟩ := (invertible h q).surjective z
    exact DFunLike.congr_fun he u
  · obtain ⟨L,hL⟩ := invertible h q
    obtain ⟨b,hb⟩ := d.lorentzian.frame (graphMap f q)
    refine ⟨b.map L.symm.toLinearEquiv,fun i j => ?_⟩
    rw [ContinuousLinearMap.toBilinForm_apply,metric,inducedField_apply,← hL,
      Basis.map_apply,Basis.map_apply]
    change d.metric (graphMap f q) (L (L.symm (b i))) (L (L.symm (b j))) = _
    rw [L.apply_symm_apply,L.apply_symm_apply]
    exact hb i j

theorem gradient_map (q : J × Y) :
    mfderiv A A (graphMap f) q (gradient A (metric d f) clock q) =
      gradient A d.metric h.ordered.theta (graphMap f q) := by
  apply d.smooth.nondegenerate
  apply ContinuousLinearMap.ext
  intro z
  obtain ⟨u,rfl⟩ := h.ordered.bijective_derivative q |>.2 z
  rw [d.smooth.gradient_pairing,h.ordered.theta_derivative]
  change metric d f q (gradient A (metric d f) clock q) u = _
  rw [(lorentzian h).toSmoothMetric.gradient_pairing]
  exact Coarea.ZeroShift.clock_deriv q u

theorem clock_square (q : J × Y) :
    clockSquare A (metric d f) clock q =
      clockSquare A d.metric h.ordered.theta (graphMap f q) := by
  rw [clockSquare,clockSquare]
  change d.metric (graphMap f q) (mfderiv A A (graphMap f) q _)
    (mfderiv A A (graphMap f) q _) = _
  rw [gradient_map h]

theorem timelike (q : J × Y) : clockSquare A (metric d f) clock q < 0 :=
  (clock_square h q).trans_lt (h.temporal q)

theorem lapse_eq (q : J × Y) :
    lapse A (metric d f) clock q = lapse A d.metric h.ordered.theta (graphMap f q) := by
  rw [lapse,lapse,clock_square h]

theorem normal_map (q : J × Y) :
    mfderiv A A (graphMap f) q (normal A (metric d f) clock q) =
      normal A d.metric h.ordered.theta (graphMap f q) := by
  rw [normal,normal,map_smul,gradient_map h,lapse_eq h]

end Curvature.Restart.GraphSlab
