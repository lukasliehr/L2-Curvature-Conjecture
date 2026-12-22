import Curvature.Initial.MetricCoefficients.Basic

/-!
# Christoffel symbols in ordered Cartesian slots

For `st:fm091-1:metric-coefficients`, permutations preserve the
square sum. Raising the last index costs the operator norm of the
inverse matrix on that index alone.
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

abbrev Symbols := Gradient 3 (Gradient 3 X)

private def pack (A : Fin 3 → Fin 3 → Fin 3 → ℝ) : Symbols :=
  WithLp.toLp 2 fun i => WithLp.toLp 2 fun j => WithLp.toLp 2 (A i j)

def Gamma (g : Field) (x : X) : Symbols :=
  pack fun i j k => RicciCoordinates.Γ g k i j x

theorem Gamma_entry (g : Field) (x : X) (i j k : Fin 3) :
    Gamma g x i j k = (1/2:ℝ) * ∑ l, G g x k l * (RicciCoordinates.grad g x i j l +
      RicciCoordinates.grad g x j i l - RicciCoordinates.grad g x l i j) := rfl

theorem packed_norm (A : Symbols) :
    ‖A‖^2 = ∑ i, ∑ j, ∑ k, (A i j k)^2 := by
  simp only [Sobolev.gradient_norm_sq,EuclideanSpace.real_norm_sq_eq]

theorem metric_two (hg : Inversion.Metric g) : RicciCoordinates.Metric₂ g univ :=
  ⟨isOpen_univ,(hg.smooth.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffOn,
    fun x _ => Matrix.isHermitian_iff_isSymm.mp (hg.positive x).isHermitian,
    fun x _ => (hg.positive x).det_pos.ne'⟩

theorem Gamma_chart (hg : Inversion.Metric g) (x : X) (i j k : Fin 3) :
    Gamma g x i j k = Chart.christoffel (RicciCoordinates.field g) x
      (Sobolev.axis i) (Sobolev.axis j) k :=
  RicciCoordinates.Γ_chart (metric_two hg) hg.smooth.contDiffOn (mem_univ x) k i j

theorem Gamma_continuous (hg : Inversion.Metric g) : Continuous (Gamma g) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)))
  exact continuousOn_univ.mp ((metric_two hg).Γ_regular k i j).continuousOn

private def lowerSymbols (g : Field) (x : X) :=
  pack fun i j k => RicciCoordinates.L (RicciCoordinates.grad g x) i j k

private theorem lower_length (g : Field) (x : X) :
    ‖lowerSymbols g x‖ ≤ 3 * ‖classicalGradient g x‖ := by
  let A := RicciCoordinates.grad g x
  let u := pack fun i j k => A i j k
  let v := pack fun i j k => A j i k
  let z := pack fun i j k => A k i j
  have he : lowerSymbols g x = u + v - z := rfl
  have hn : ‖u‖ = ‖classicalGradient g x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [packed_norm,Sobolev.gradient_norm_sq]
    exact Finset.sum_congr rfl fun _ _ => (frobenius_norm_sq _).symm
  have hv : ‖v‖ = ‖u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [packed_norm,packed_norm,Finset.sum_comm]
    rfl
  have hz : ‖z‖ = ‖u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [packed_norm,packed_norm]
    conv_rhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [he]
  linarith only [norm_sub_le (u+v) z,norm_add_le u v,hn,hv,hz]

private theorem raise_last (g : Field) (x : X) (i j : Fin 3) :
    Gamma g x i j = (1/2:ℝ) • euclideanOperator (G g x) (lowerSymbols g x i j) := by
  apply PiLp.ext
  intro k
  rw [Gamma_entry,PiLp.smul_apply,smul_eq_mul,euclideanOperator_apply]
  rfl

include hg hη

theorem Gamma_partial (x : X) : ‖Gamma g x‖ ≤ 9 * ‖classicalGradient (G g) x‖ := by
  have hh : ‖Gamma g x‖ ≤ (1/2 * (3/2:ℝ)) * ‖lowerSymbols g x‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Sobolev.gradient_norm_sq,mul_pow,Sobolev.gradient_norm_sq,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Sobolev.gradient_norm_sq,Sobolev.gradient_norm_sq,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [raise_last,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),← mul_pow,
      mul_assoc]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      ((euclideanOperator _).le_of_opNorm_le (op_inverse hg hη x) _) (by norm_num)) _
  linarith only [hh,lower_length g x,inverse_gradient hg hη x]

theorem Gamma_pointwise (x : X) :
    ‖Gamma g x‖ ≤ 9 * ∑ i, ∑ j, ‖classicalGradient (fun y => G g y i j) x‖ :=
  (Gamma_partial hg hη x).trans
    (mul_le_mul_of_nonneg_left (PhysicalVelocity.gradient_bound hg.inverse.smooth x) (by norm_num))

theorem Gamma_bound : eLpNorm (Gamma g) 3 volume ≤ 9 * n₁ (G g) := by
  refine le_trans ?_ (mul_le_mul_right (PhysicalVelocity.gradient_lp hg.inverse.smooth) 9)
  rw [show (9:ℝ≥0∞) = ENNReal.ofReal 9 by norm_num]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall (Gamma_partial hg hη)) _

end Curvature.Initial.MetricCoefficients
