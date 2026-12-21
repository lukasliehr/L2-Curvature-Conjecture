import Curvature.Initial.Structure.Hessian
import Curvature.Initial.Structure.Acceleration
import Curvature.Initial.Structure.Motion

/-!
# Lapse differential and its normal derivative

Lemma 53.16 (`st:x3-067:normal-derivatives`). The one-form is
represented by its metric dual, the projected lapse gradient.
Tangential covectors act on arbitrary vectors by first projecting.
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
local notation "J" => 𝓘(ℝ,Plane)
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

local notation "N" => normal g u
local notation "a" => lapse g u
local notation "Vₐ" => dP g u (lapse g u)

def vForm (p : M) := g p (Vₐ p)

def covV (p : M) (X Y : TangentSpace I p) :=
  g p (D.metric.vectorDerivative Vₐ p X) Y

def lapseHessian (p : M) (X Y : TangentSpace I p) :=
  Tensor.evaluate Fin.elim0 ![X,Y] (D.hessian a p)

def normalFlat (p : M) := g p (N p)

include D in
theorem vForm_apply (p : M) (X : TangentSpace I p) :
    vForm (g := g) (u := u) p X = mvfderiv I a p X - q g u p * normalFlat (g := g) (u := u) p X := by
  rw [vForm,dP,proj_apply,map_sub,sub_apply,map_smul,smul_apply,smul_eq_mul,
    D.metric.symm p (N p) (gradient I g a p),D.metric.gradient_pairing,D.metric.gradient_pairing]
  rfl

include D in
theorem vForm_normal (hp : p ∈ U) : vForm (g := g) (u := u) p (N p) = 0 := by
  rw [vForm,D.dP_pair hp,D.proj_normal hp,map_zero]

theorem d_q (hp : p ∈ U) (X : TangentSpace I p) :
    mvfderiv I (q g u) p (proj g u p X) =
      D.lapseHessian p (proj g u p X) (N p) + D.theta p (Vₐ p) (proj g u p X) := by
  have hh := D.hessian_mixed D.smooth_lapse hp (D.proj_tangent hp X)
  rw [D.hessian_symmetric D.smooth_lapse hp,D.theta_symm hp] at hh
  exact (sub_eq_iff_eq_add.mp hh.symm)

theorem covV_apply (hp : p ∈ U) (X Y : TangentSpace I p) :
    D.covV p X Y = D.lapseHessian p X Y -
      (mvfderiv I (q g u) p X * g p (N p) Y +
        q g u p * g p (D.metric.vectorDerivative N p X) Y) := by
  rw [covV,D.dP_derivative D.smooth_lapse hp,map_sub,map_add,map_smul,map_smul,
    sub_apply,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul,
    lapseHessian,D.hessian_value D.smooth_lapse hp]
  rfl

theorem covV_projected (hp : p ∈ U) (X Y : TangentSpace I p) :
    D.covV p (proj g u p X) Y =
      D.lapseHessian p (proj g u p X) (proj g u p Y) -
        q g u p * D.theta p X Y -
        D.theta p (Vₐ p) X * g p (N p) Y := by
  have he : D.theta p (Vₐ p) (proj g u p X) = D.theta p (Vₐ p) X := by
    rw [proj_apply,map_sub,map_smul,D.theta_normal_right hp,smul_zero,sub_zero]
  have hh : D.theta p (proj g u p X) Y = D.theta p X Y := by
    rw [D.theta_apply,D.theta_apply,D.proj_idem hp]
  rw [D.covV_apply hp,D.d_q hp,he,D.derivative_normal_tangent hp (D.proj_tangent hp X),
    D.shape_lower,hh]
  simp only [lapseHessian,D.hessian_value D.smooth_lapse hp]
  rw [proj_apply g u p Y,map_sub,map_smul,smul_eq_mul]
  ring

theorem covV_normal (hp : p ∈ U) (Y : TangentSpace I p) :
    D.covV p (N p) Y =
      D.lapseHessian p (proj g u p Y) (N p) +
        (a p)⁻¹ * q g u p * g p (Vₐ p) Y +
        (a p)⁻¹ * g p (Vₐ p) (Vₐ p) * g p (N p) Y := by
  have hv : D.metric.vectorDerivative N p (N p) = D.alpha p := rfl
  rw [D.covV_apply hp,hv,D.alpha_eq hp,map_smul,smul_apply,smul_eq_mul]
  have hh := D.hessian_normal D.smooth_lapse hp
  rw [← show q g u = normalAction g u a from rfl] at hh
  change D.lapseHessian p (N p) (N p) = mvfderiv I (q g u) p (N p) +
    (a p)⁻¹ * g p (Vₐ p) (Vₐ p) at hh
  have he : D.lapseHessian p (proj g u p Y) (N p) =
      D.lapseHessian p (N p) Y - g p (N p) Y * D.lapseHessian p (N p) (N p) := by
    unfold lapseHessian
    rw [D.hessian_symmetric D.smooth_lapse hp]
    simp only [D.hessian_value D.smooth_lapse hp]
    rw [proj_apply,map_sub,map_smul,smul_eq_mul]
  rw [he,hh]
  ring

end Curvature.Initial.LocalLevels.Data
