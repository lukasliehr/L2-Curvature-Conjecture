import Curvature.Initial.Structure.Normal.Derivative
import Curvature.Initial.LevelData.Operators

/-!
# Shape operator and acceleration of a regular level foliation

Lemma `st:initial-angular:structure`, part (a). The normal derivative
is tangential by differentiation of the unit length identity. On
tangent directions it is the raised second form. Its component in
the normal direction follows from the skew part of the paired
derivative and the lapse normalization of the gradient.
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

theorem shape_eq (hp : p ∈ U) (v : TangentSpace I p) :
    D.shape p v = D.metric.vectorDerivative (normal g u) p (proj g u p v) := by
  apply D.metric.nondegenerate p
  ext w
  rw [D.shape_lower,D.theta_apply,proj_apply g u p w,map_sub,map_smul,
    D.normal_orthogonal hp,smul_zero,sub_zero]

theorem derivative_normal_tangent (hp : p ∈ U) {v : TangentSpace I p}
    (hv : mvfderiv I u p v = 0) :
    D.metric.vectorDerivative (normal g u) p v = D.shape p v := by
  rw [D.shape_eq hp,D.proj_of_tangent hv]

theorem derivative_normal (hp : p ∈ U) (v : TangentSpace I p) :
    D.metric.vectorDerivative (normal g u) p v =
      D.shape p v + g p v (normal g u p) • D.alpha p := by
  rw [D.shape_eq hp,proj_apply,map_sub,map_smul,D.metric.symm p v]
  exact (sub_add_cancel _ _).symm

theorem alpha_orthogonal (hp : p ∈ U) : g p (D.alpha p) (normal g u p) = 0 :=
  D.normal_orthogonal hp _

theorem alpha_pair (hp : p ∈ U) (v : TangentSpace I p) :
    g p (D.alpha p) v = -(lapse g u p)⁻¹ * mvfderiv I (lapse g u) p (proj g u p v) := by
  have he := D.normal_skew hp (normal g u p) (proj g u p v)
  rw [D.normal_orthogonal hp,D.proj_tangent hp,D.differential hp (normal g u p),
    D.unit hp,mul_one,mul_zero,sub_zero,zero_sub] at he
  change g p (D.alpha p) (proj g u p v) = _ at he
  rw [proj_apply,map_sub,map_smul,D.alpha_orthogonal hp,smul_zero,sub_zero] at he
  rw [he,neg_mul,mul_comm,proj_apply]

include D in
theorem dP_pair (_hp : p ∈ U) (f : M → ℝ) (v : TangentSpace I p) :
    g p (dP g u f p) v = mvfderiv I f p (proj g u p v) := by
  rw [dP,proj_apply,map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul,
    D.metric.symm p (normal g u p) (gradient I g f p),D.metric.gradient_pairing,
    D.metric.gradient_pairing,proj_apply,map_sub,map_smul,smul_eq_mul,mul_comm]

theorem alpha_eq (hp : p ∈ U) :
    D.alpha p = -(lapse g u p)⁻¹ • dP g u (lapse g u) p := by
  apply D.metric.nondegenerate p
  ext v
  rw [D.alpha_pair hp,map_smul,smul_apply,smul_eq_mul,D.dP_pair hp]

end Curvature.Initial.LocalLevels.Data
