import Curvature.Connection.Setting.Operators
import Curvature.ScalarRegion.Energy.Current

/-!
# Scalar Hessians from local smooth representatives

For `st:fm195-2:strip-energy`, no smoothness of the scalar is needed
outside a relative neighbourhood of the cut and past graph. At a face
both derivatives in the Hessian are full ambient derivatives.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Registration.Family.Energy
open Connection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {f : M → ℝ} {Y : ∀ q : M, TangentSpace I q}
    {p : M} {u : E → ℝ} {U : Set E}

theorem differentiable (h : ScalarRepresentative I f p p u U) :
    MDifferentiableAt I 𝓘(ℝ,ℝ) f p := by
  have hd := ((h.smooth.contDiffAt (h.isOpen.mem_nhds h.mem)).differentiableAt
    (by simp)).mdifferentiableAt
  have hc : MDifferentiableAt I 𝓘(ℝ,E) (extChartAt I p) p :=
    mdifferentiableAt_extChartAt (mem_chart_source H p)
  apply (hd.comp p hc).congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := I) p,
    (continuousAt_extChartAt (I := I) p).preimage_mem_nhds (h.isOpen.mem_nhds h.mem)]
    with y hy hD using (h.agrees _ hy hD).symm

variable [FiniteDimensional ℝ E]

theorem directional_derivative (hg : SmoothMetric I g)
    (hf : ScalarRepresentative I f p p u U) (hY : SmoothField I Y) :
    MDifferentiableAt I 𝓘(ℝ,ℝ) (D I Y f) p ∧
    ∀ v, hessian hg f p v (Y p) =
      mvfderiv I (D I Y f) p v - mvfderiv I f p (hg.vectorDerivative Y p v) := by
  obtain ⟨_,A⟩ := hg.representative_spec p
  let X := Curvature.gradient I g f
  have B := Coarea.gradient_representative hg A hf
  obtain ⟨_,_,C⟩ := hY p p A.source
  have R := ScalarRepresentative.pair A B C
  have he : D I Y f = fun q => g q (X q) (Y q) :=
    funext fun q => (hg.gradient_pairing f q (Y q)).symm
  rw [he]
  refine ⟨differentiable R,fun v => ?_⟩
  have hx := (B.smooth.contDiffAt (B.isOpen.mem_nhds B.mem)).differentiableAt (by simp)
  have hy := (C.smooth.contDiffAt (C.isOpen.mem_nhds C.mem)).differentiableAt (by simp)
  have h : mvfderiv I (fun q => g q (X q) (Y q)) p v =
      g p (hg.vectorDerivative X p v) (Y p) + g p (X p) (hg.vectorDerivative Y p v) := by
    unfold X
    rw [R.deriv A.source R.mem,ContinuousLinearMap.comp_apply,
      A.metric.vector_compatible A.mem _ hx hy,← A.eval A.source A.mem,
      ← A.eval A.source A.mem (Curvature.gradient I g f p),
      SmoothMetric.vectorDerivative,SmoothMetric.vectorDerivative,
      B.vectorDerivativeInChart_apply A.source,C.vectorDerivativeInChart_apply A.source,
      (chartD_invertible I A.source).self_apply_inverse,
      (chartD_invertible I A.source).self_apply_inverse,B.eval A.source B.mem,C.eval A.source C.mem]
  rw [h,show g p (X p) (hg.vectorDerivative Y p v) =
    mvfderiv I f p (hg.vectorDerivative Y p v) from hg.gradient_pairing _ _ _,add_sub_cancel_right]
  rfl

end Curvature.Registration.Family.Energy
