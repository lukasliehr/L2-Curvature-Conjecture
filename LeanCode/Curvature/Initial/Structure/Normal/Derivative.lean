import Curvature.Initial.Structure.Normal.Gradient

/-!
# Differentiating the level normal

For `st:initial-angular:structure` (a), apply the product rule to
the lapse times the gradient. The antisymmetric part only sees
the two scalar differentials. Projections kill both normal slots
and the antisymmetric part of the second form.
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

theorem normal_product (hp : p ∈ U) (v : TangentSpace I p) :
    D.metric.vectorDerivative (normal g u) p v =
      mvfderiv I (lapse g u) p v • gradient I g u p +
        lapse g u p • D.metric.vectorDerivative (gradient I g u) p v := by
  classical
  let X : TangentField V M := Function.update (fun _ => 0) p v
  have hx : X p = v := Function.update_self _ _ _
  rw [← hx]
  exact D.metric.toSmoothMetric.cov_leibniz X
    ((D.smooth_gradient.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp))
    ((D.smooth_lapse.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp))

theorem normal_pair (hp : p ∈ U) (v w : TangentSpace I p) :
    g p (D.metric.vectorDerivative (normal g u) p v) w =
      mvfderiv I (lapse g u) p v * mvfderiv I u p w +
        lapse g u p * g p (D.metric.vectorDerivative (gradient I g u) p v) w := by
  rw [D.normal_product hp,map_add,map_smul,map_smul,add_apply,smul_apply,smul_apply,
    smul_eq_mul,smul_eq_mul,D.metric.gradient_pairing]

theorem normal_skew (hp : p ∈ U) (v w : TangentSpace I p) :
    g p (D.metric.vectorDerivative (normal g u) p v) w -
      g p (D.metric.vectorDerivative (normal g u) p w) v =
    mvfderiv I (lapse g u) p v * mvfderiv I u p w -
      mvfderiv I (lapse g u) p w * mvfderiv I u p v := by
  rw [D.normal_pair hp,D.normal_pair hp,D.gradient_derivative_symm hp v w]
  ring

theorem theta_symm (hp : p ∈ U) (v w : TangentSpace I p) :
    D.theta p v w = D.theta p w v := by
  apply sub_eq_zero.mp
  rw [D.theta_apply,D.theta_apply,D.normal_skew hp,D.proj_tangent hp,D.proj_tangent hp,
    mul_zero,mul_zero,sub_zero]

theorem theta_normal_right (hp : p ∈ U) (v : TangentSpace I p) :
    D.theta p v (normal g u p) = 0 := by
  rw [D.theta_apply,D.proj_normal hp,map_zero]

theorem theta_normal_left (hp : p ∈ U) (v : TangentSpace I p) :
    D.theta p (normal g u p) v = 0 := by
  rw [D.theta_symm hp,D.theta_normal_right hp]

theorem normal_orthogonal (hp : p ∈ U) (v : TangentSpace I p) :
    g p (D.metric.vectorDerivative (normal g u) p v) (normal g u p) = 0 := by
  classical
  let X : TangentField V M := Function.update (fun _ => 0) p v
  have hx : X p = v := Function.update_self _ _ _
  have hn := (D.smooth_normal.contMDiffAt (D.open_set.mem_nhds hp)).mdifferentiableAt (by simp)
  have he : (fun q => g q (normal g u q) (normal g u q)) =ᶠ[𝓝 p] fun _ => (1:ℝ) :=
    (D.open_set.eventually_mem hp).mono fun _ hq => D.unit hq
  have hz : act X (fun q => g q (normal g u q) (normal g u q)) p = 0 := by
    unfold act mvfderiv
    rw [he.mfderiv_eq,mfderiv_const]
    rfl
  rw [D.metric.toSmoothMetric.cov_compatible X hn hn,
    D.metric.symm p (normal g u p)] at hz
  unfold SmoothMetric.cov at hz
  rw [hx] at hz
  linarith

end Curvature.Initial.LocalLevels.Data
