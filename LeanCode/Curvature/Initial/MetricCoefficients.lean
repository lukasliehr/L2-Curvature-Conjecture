import Curvature.Initial.MetricCoefficients.Norms
import Curvature.Initial.MetricCoefficients.Connection

/-!
# Metric density, covariant norms and connection

Lemma `st:fm091-1:metric-coefficients`. The two lower slots of the
connection are ordered as in the weak Hessian. The additional
contraction estimate below is used on both arbitrary covectors and
gradients of the position on the energy space.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real InnerProductSpace ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.MetricCoefficients
open Parabolic.Graph (Field)
open Inversion (X G η n₁)
open RicciCoordinates (Mat form)
open Sobolev (classicalGradient Gradient)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {g : Field} (hg : Inversion.Metric g) (hη : η g ≤ 1/2)

def action (A : Symbols) (Z : One) : Two :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => ∑ k, (A i j k:ℂ) * Z k

def Gamma_mul (g : Field) (x : X) (Z : One) := action (Gamma g x) Z

theorem Gamma_mul_apply (g : Field) (x : X) (Z : One) (i j : Fin 3) :
    Gamma_mul g x Z i j = ∑ k, (RicciCoordinates.Γ g k i j x:ℂ) * Z k := rfl

theorem action_continuous : Continuous (Function.uncurry action) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_))
  change Continuous (fun z : Symbols × One => ∑ k, (z.1 i j k:ℂ) * z.2 k)
  fun_prop

theorem action_bound (A : Symbols) (Z : One) : ‖action A Z‖ ≤ ‖A‖ * ‖Z‖ := by
  have he (v : X) : ‖∑ k, (v k:ℂ) * Z k‖ ≤ ‖v‖ * ‖Z‖ := by
    refine (norm_sum_le ..).trans ?_
    simp only [norm_mul,Complex.norm_real]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,PiLp.norm_sq_eq_of_L2,Sobolev.gradient_norm_sq]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [Sobolev.gradient_norm_sq,mul_pow,Sobolev.gradient_norm_sq,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Sobolev.gradient_norm_sq,Sobolev.gradient_norm_sq,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (he (A i j)) 2

theorem Gamma_mul_bound (g : Field) (x : X) (Z : One) :
    ‖Gamma_mul g x Z‖ ≤ ‖Gamma g x‖ * ‖Z‖ :=
  action_bound _ _

theorem Gamma_mul_ae (hg : Inversion.Metric g) {F : X → One}
    (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable (fun x => Gamma_mul g x (F x)) volume :=
  action_continuous.comp_aestronglyMeasurable₂
    (Gamma_continuous hg).aestronglyMeasurable hF

include hg hη in
theorem Gamma_mem (hd : n₁ (G g) < ⊤) : MemLp (Gamma g) 3 volume :=
  ⟨(Gamma_continuous hg).aestronglyMeasurable,
    (Gamma_bound hg hη).trans_lt (ENNReal.mul_lt_top (by norm_num) hd)⟩

end Curvature.Initial.MetricCoefficients
