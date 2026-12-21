import Curvature.Bel.Boundary.Basic

/-!
# Continuity of transverse chart weights up to the boundary

In `st:bel:boundary` the transverse field only needs continuity.
The tangent columns are differentiated within the actual parameter
domain, so the argument includes the edge of a boundary chart.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Bel.Boundary.Surface

open BoundaryAlgebra
open Sobolev (axis)

local notation "S" => 𝓘(ℝ,E)
variable {F H K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {j : M → N} {g : BilinearField J N}
    [FiniteDimensional ℝ F] [IsManifold J 1 N] {W V : Along J j}
    (h : Surface I J g j W) (C : MetricCoordinates I M)

private def patch (J : ModelWithCorners ℝ F K) (j : M → N)
    (C : MetricCoordinates I M) (a : N) : Set E :=
  C.source ∩ (j ∘ C.toFun) ⁻¹' (extChartAt J a).source

include h

private theorem patch_nhds {x : E} {a : N} (hx : x ∈ patch J j C a) :
    patch J j C a ∈ 𝓝[C.source] x :=
  inter_mem self_mem_nhdsWithin
    ((h.smooth.continuous.comp_continuousOn C.parametrization.continuousOn x hx.1).preimage_mem_nhdsWithin
      ((isOpen_extChartAt_source a).mem_nhds hx.2))

private theorem column_continuous (a : N) (i : Spatial) :
    ContinuousOn (fun x => chartD J a (j (C.toFun x)) (columns J j C x i)) (patch J j C a) := by
  let U := patch J j C a
  let f := (extChartAt J a) ∘ j ∘ C.toFun
  have hd : UniqueDiffOn ℝ U := fun x hx =>
    (C.source_unique x hx.1).inter' (by
      exact mem_of_superset (h.patch_nhds C hx) inter_subset_right)
  have hc : ContMDiffOn S J 1 (j ∘ C.toFun) C.source :=
    (h.smooth.of_le (by simp)).comp_contMDiffOn C.parametrization
  have hf : ContDiffOn ℝ 1 f U := contMDiffOn_iff_contDiffOn.mp
    (contMDiffOn_extChartAt.comp (hc.mono inter_subset_left) (fun _ hx =>
      (extChartAt_source (I := J) a).le hx.2))
  refine ((hf.continuousOn_fderivWithin hd le_rfl).clm_apply
    (continuousOn_const (c := axis i))).congr ?_
  intro x hx
  have hi := h.smooth.mdifferentiable (by simp) (C.toFun x)
  have hv := (C.parametrization.mdifferentiableOn one_ne_zero x hx.1).hasMFDerivWithinAt
  have ha : MDifferentiableAt J 𝓘(ℝ,F) (extChartAt J a) (j (C.toFun x)) :=
    mdifferentiableAt_extChartAt ((extChartAt_source (I := J) a).le hx.2)
  have H := ha.hasMFDerivAt.comp_hasMFDerivWithinAt x
    (hi.hasMFDerivAt.comp_hasMFDerivWithinAt x hv)
  have H' : HasFDerivWithinAt f
      ((chartD J a (j (C.toFun x))).comp (column J j C x) : E →L[ℝ] F) C.source x :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp H
  exact DFunLike.congr_fun ((H'.mono inter_subset_left).fderivWithin (hd x hx)).symm (axis i)

private theorem row_continuous (hv : ContinuousAlong J j V) (a : N) (i : Slot) :
    ContinuousOn (fun x => chartD J a (j (C.toFun x))
      (Fin.cons (α := fun _ => TangentSpace J (j (C.toFun x))) (V (C.toFun x))
        (columns J j C x) i)) (patch J j C a) := by
  cases i using Fin.cases with
  | zero =>
    exact (hv a).comp (C.parametrization.continuousOn.mono inter_subset_left)
      (fun _ hx => hx.2)
  | succ i =>
    simp only [Fin.cons_succ]
    exact h.column_continuous C a i

theorem density_continuous (hv : ContinuousAlong J j V) :
    ContinuousOn (h.density C V) C.source := by
  intro x hx
  let a := j (C.toFun x)
  let U := patch J j C a
  have hx' : x ∈ U := ⟨hx,mem_extChartAt_source _⟩
  have hc : ContinuousOn (h.density C V) U := by
    apply continuousOn_iff_continuous_restrict.mpr
    apply Continuous.sqrt
    apply Continuous.abs
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i k
    let A (y : U) : Slot → TangentSpace J (j (C.toFun y.val)) :=
      Fin.cons (V (C.toFun y.val)) (columns J j C y.val)
    have hj : Continuous (fun y : U => j (C.toFun y.val)) :=
      ((h.smooth.continuous.comp_continuousOn C.parametrization.continuousOn).mono
        (show U ⊆ C.source from inter_subset_left)).restrict
    exact BorelNorm.continuous_pair h.lorentz.toSmoothMetric hj a
      (fun y => y.property.2) (fun y => A y i) (fun y => A y k)
      (h.row_continuous C hv a i).restrict (h.row_continuous C hv a k).restrict
  exact (hc x hx').mono_of_mem_nhdsWithin (h.patch_nhds C hx')

end Curvature.Bel.Boundary.Surface
