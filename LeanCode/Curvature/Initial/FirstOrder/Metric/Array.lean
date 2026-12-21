import Curvature.Initial.NormalizedPrefix.Orders
import Curvature.Sobolev.ThreeSmooth

/-!
# The metric gradient as a Euclidean array

For `st:fd067-1:graph-first-order`, all three Cartesian indices
contribute to the Hilbert length. A further derivative introduces
one more ordered slot.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.FirstOrder.Metric
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (grad hess Jet)
open SpatialBounds (partialLength)
open NormalizedPrefix (secondPartialLength grad_smooth)
open Sobolev (classicalGradient axis)

abbrev Array := EuclideanSpace ℝ (Fin 3 × Fin 3 × Fin 3)

def pack : Jet 3 →L[ℝ] Array :=
  LinearMap.toContinuousLinearMap {
    toFun A := WithLp.toLp 2 fun i => A i.1 i.2.1 i.2.2
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }

theorem pack_sq (A : Jet 3) : ‖pack A‖^2 = ∑ i, ‖A i‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type,frobenius_norm_sq,Real.norm_eq_abs,sq_abs]
  rfl

def G (g : Field) := pack ∘ grad g

theorem G_entry (g : Field) (x : Ambient) (i j k : Fin 3) :
    G g x (i,j,k) = grad g x i j k := rfl

theorem G_norm (g : Field) (x : Ambient) : ‖G g x‖ = partialLength g x := by
  rw [partialLength,← pack_sq,Real.sqrt_sq (norm_nonneg _)]
  rfl

theorem G_norms (g : Field) (p : ℝ≥0∞) :
    eLpNorm (G g) p volume = eLpNorm (partialLength g) p volume := by
  rw [← eLpNorm_norm]
  exact congrArg (fun u : Ambient → ℝ => eLpNorm u p volume) (funext (G_norm g))

variable {g : Field}

theorem G_compact (hk : HasCompactSupport (grad g)) : HasCompactSupport (G g) :=
  hk.comp_left (map_zero pack)

theorem G_smooth (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (G g) :=
  pack.contDiff.comp (grad_smooth hg)

theorem derivative (hg : ContDiff ℝ ∞ g) (x : Ambient) (i : Fin 3) :
    fderiv ℝ (G g) x (axis i) = pack (hess g x i) := by
  have hd := (grad_smooth hg).differentiable (by simp) x
  refine (DFunLike.congr_fun (pack.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
    (axis i)).trans ?_
  apply congrArg pack
  funext j
  exact (DFunLike.congr_fun (fderiv_apply hd j) (axis i)).symm

theorem gradient_norm (hg : ContDiff ℝ ∞ g) (x : Ambient) :
    ‖classicalGradient (G g) x‖ = secondPartialLength g x := by
  rw [← Real.sqrt_sq (norm_nonneg _),Sobolev.gradient_norm_sq,secondPartialLength]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => ?_)
  change ‖fderiv ℝ (G g) x (axis i)‖^2 = _
  rw [derivative hg,pack_sq]

theorem gradient_norms (hg : ContDiff ℝ ∞ g) (p : ℝ≥0∞) :
    eLpNorm (classicalGradient (G g)) p volume = eLpNorm (secondPartialLength g) p volume := by
  rw [← eLpNorm_norm]
  exact congrArg (fun u : Ambient → ℝ => eLpNorm u p volume) (funext (gradient_norm hg))

theorem op_le_gradient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Ambient → E) (x : Ambient) :
    ‖fderiv ℝ u x‖ ≤ ‖classicalGradient u x‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  have he : fderiv ℝ u x v = ∑ i, v i • classicalGradient u x i := by
    conv_lhs => rw [← Sobolev.sum_coord_axis v]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Sobolev.gradient_norm_sq,PiLp.norm_sq_eq_of_L2,mul_comm]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem op_bound (hg : ContDiff ℝ ∞ g) (x : Ambient) :
    ‖fderiv ℝ (G g) x‖ ≤ secondPartialLength g x :=
  (op_le_gradient _ x).trans_eq (gradient_norm hg x)

end Curvature.Initial.FirstOrder.Metric
