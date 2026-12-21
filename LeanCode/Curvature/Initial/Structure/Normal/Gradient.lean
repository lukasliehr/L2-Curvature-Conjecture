import Curvature.Initial.LocalLevels
import Curvature.Geometry.ConnectionCoordinates
import Curvature.Tensor.Derivative

/-!
# Symmetric derivative of the level gradient

For `st:initial-angular:structure` (a), identify the derivative of
the gradient with the scalar Hessian. Constant fields in one chart
allow us to evaluate the field identities at arbitrary vectors.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M}

local notation "I" => 𝓘(ℝ,V)

theorem prescribed (p : M) (v : TangentSpace I p) :
    ∃ X : TangentField V M, SmoothOn X (chartAt V p).source ∧ X p = v := by
  have hc := chart_mem_maximalAtlas («I» := I) (n := ∞) p
  let L := Atlas.differential hc (mem_chart_source V p)
  refine ⟨Atlas.constantField (chartAt V p) (L v),Atlas.constantField_smooth hc _,?_⟩
  exact (show (mfderiv I I (chartAt V p) p).IsInvertible from ⟨L, rfl⟩).inverse_apply_self v

theorem hessian_pair {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U)
    (hp : p ∈ U) (v w : TangentSpace I p) :
    Tensor.scalarEquiv _ (Tensor.insert 0 w (Tensor.insert 0 v
      (Tensor.hessian (finBasis ℝ V) D.metric.toSmoothMetric f p))) =
        g p (D.metric.vectorDerivative (gradient I g f) p v) w := by
  obtain ⟨X,_,rfl⟩ := prescribed p v
  obtain ⟨Y,hY,rfl⟩ := prescribed p w
  have ho := D.open_set.inter (chartAt V p).open_source
  have hm : p ∈ U ∩ (chartAt V p).source := ⟨hp,mem_chart_source V p⟩
  have hv := (Optical.smooth_gradient D.metric.toSmoothMetric D.open_set hf).contMDiffAt
    (D.open_set.mem_nhds hp)
  have hw := hY.contMDiffAt ((chartAt V p).open_source.mem_nhds hm.2)
  have H := D.metric.toSmoothMetric.cov_compatible X (hv.mdifferentiableAt (by simp))
    (hw.mdifferentiableAt (by simp))
  have he : (fun q => g q (gradient I g f q) (Y q)) = act Y f :=
    funext fun _ => D.metric.gradient_pairing f _ _
  rw [he,D.metric.gradient_pairing] at H
  rw [Tensor.hessian_apply _ _ ho hm (hf.mono inter_subset_left) X (hY.mono inter_subset_right),
    H]
  exact add_sub_cancel_right _ _

theorem gradient_derivative_symm (hp : p ∈ U) (v w : TangentSpace I p) :
    g p (D.metric.vectorDerivative (gradient I g u) p v) w =
      g p (D.metric.vectorDerivative (gradient I g u) p w) v := by
  obtain ⟨X,hX,rfl⟩ := prescribed p v
  obtain ⟨Y,hY,rfl⟩ := prescribed p w
  have ho := D.open_set.inter (chartAt V p).open_source
  have hm : p ∈ U ∩ (chartAt V p).source := ⟨hp,mem_chart_source V p⟩
  rw [← D.hessian_pair D.smooth hp,← D.hessian_pair D.smooth hp,
    Tensor.hessian_symm _ _ ho hm (D.smooth.mono inter_subset_left)
      (hX.mono inter_subset_right) (hY.mono inter_subset_right)]

end Curvature.Initial.LocalLevels.Data
