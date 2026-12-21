import Curvature.Initial.Structure.Hessian.Evaluation
import Curvature.Initial.Structure.Normal

/-!
# Scalar Hessians in the two normal slots

For Lemma 49.9(b) (`st:initial-angular:structure`), symmetry puts
the differentiated normal in the last slot. Its derivative is the
shape operator on tangent vectors and the acceleration on N.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology Real
noncomputable section

namespace Curvature.Initial.LocalLevels.Data

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
    {g : BilinearField 𝓘(ℝ,V) M} {U : Set M} {u : M → ℝ} (D : Data g U u)
    {p : M} {f : M → ℝ}

local notation "I" => 𝓘(ℝ,V)
local notation "J" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

theorem hessian_last_normal (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U)
    (hp : p ∈ U) (v : TangentSpace I p) :
    Tensor.evaluate Fin.elim0 ![v,normal g u p] (D.hessian f p) =
      mvfderiv I (normalAction g u f) p v -
        mvfderiv I f p (D.metric.vectorDerivative (normal g u) p v) := by
  letI := tangent_finite I p
  obtain ⟨X,_,rfl⟩ := prescribed p v
  rw [evaluate_two,hessian,
    Tensor.hessian_apply _ _ D.open_set hp hf X D.smooth_normal]
  rfl

theorem hessian_mixed (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U)
    (hp : p ∈ U) {v : TangentSpace I p} (hv : mvfderiv I u p v = 0) :
    Tensor.evaluate Fin.elim0 ![normal g u p,v] (D.hessian f p) =
      mvfderiv I (normalAction g u f) p v - D.theta p v (dP g u f p) := by
  rw [D.hessian_symmetric hf hp,D.hessian_last_normal hf hp,
    D.derivative_normal_tangent hp hv,← D.shape_lower,
    D.metric.symm p (D.shape p v) (dP g u f p),D.dP_pair hp,D.proj_of_tangent (D.shape_tangent hp v)]

theorem hessian_normal (hf : ContMDiffOn I 𝓘(ℝ,ℝ) ∞ f U) (hp : p ∈ U) :
    Tensor.evaluate Fin.elim0 ![normal g u p,normal g u p] (D.hessian f p) =
      normalAction g u (normalAction g u f) p +
        (lapse g u p)⁻¹ * g p (dP g u (lapse g u) p) (dP g u f p) := by
  rw [D.hessian_last_normal hf hp]
  change normalAction g u (normalAction g u f) p - mvfderiv I f p (D.alpha p) = _
  rw [D.alpha_eq hp,map_smul,smul_eq_mul,neg_mul,sub_neg_eq_add,
    D.metric.symm p (dP g u (lapse g u) p) (dP g u f p),D.dP_pair hp,dP,D.proj_idem hp]

end Curvature.Initial.LocalLevels.Data
