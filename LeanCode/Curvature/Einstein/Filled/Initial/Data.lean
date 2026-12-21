import Curvature.Einstein.Filled.Initial.Control
import Curvature.Harmonic.InteriorHessian.Matrix

/-!
# The four initial norms and the zeroth metric row

Lemma 27.54. The matrix norm is Frobenius on the spatial arrays and
the equivalent full entry representation on the canonical metric.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Einstein.Filled

open Sobolev (axis S₃ classicalGradient)
open Weighted (MemWeighted MemSobolev weightedNorm unweightedNorm weight degree vol)
open Iteration (Domain size)
open CanonicalSlab (initial initialMetric inputSize)
open Extension.Ball.Density (D₁)
open EndWaves.Transfer (Bound)

def deviation (h : ConstraintFields.Field) := h - fun _ => 1

def base (h : ConstraintFields.Field) := initialMetric h - fun _ => entryEquiv 4 eta

def weightedSize (h k : ConstraintFields.Field) :=
  (weightedNorm ⊤ 2 (-1/2) (deviation h)).toReal + (weightedNorm ⊤ 1 (-3/2) k).toReal

def N (h k : ConstraintFields.Field) := weightedSize h k + inputSize 2 h k

structure Datum (Λ : ℝ) (h k : ConstraintFields.Field) : Prop where
  patch : ConstraintFields.Patch univ h k
  bounds : ∀ x, Weighted.TensorChange.Comparable (h x) Λ⁻¹ Λ
  weighted : MemWeighted ⊤ 2 (-1/2) (deviation h)
  second : MemWeighted ⊤ 1 (-3/2) k
  gradient : MemSobolev ⊤ 2 (D₁ h)
  velocity : MemSobolev ⊤ 2 k

variable {Λ : ℝ} {h k : ConstraintFields.Field}

theorem weightedSize_nonneg (h k : ConstraintFields.Field) : 0 ≤ weightedSize h k :=
  add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem N_nonneg (h k : ConstraintFields.Field) : 0 ≤ N h k :=
  add_nonneg (weightedSize_nonneg _ _) (CanonicalSlab.inputSize_nonneg _ _ _)

theorem weighted_le (h k : ConstraintFields.Field) : weightedSize h k ≤ N h k :=
  le_add_of_nonneg_right (CanonicalSlab.inputSize_nonneg _ _ _)

theorem input_le (h k : ConstraintFields.Field) : inputSize 2 h k ≤ N h k :=
  le_add_of_nonneg_left (weightedSize_nonneg _ _)

theorem metric_le (h k : ConstraintFields.Field) :
    (weightedNorm ⊤ 2 (-1/2) (deviation h)).toReal ≤ N h k :=
  (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (weighted_le h k)

theorem second_le (h k : ConstraintFields.Field) :
    (weightedNorm ⊤ 1 (-3/2) k).toReal ≤ N h k :=
  (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans (weighted_le h k)

namespace Datum
variable (d : Datum Λ h k)
include d

theorem smooth_deviation : ContDiff ℝ ∞ (deviation h) :=
  (contDiffOn_univ.mp d.patch.smooth_metric).sub contDiff_const

omit d in
theorem first_deviation (h : ConstraintFields.Field) : classicalGradient (deviation h) = D₁ h := by
  funext x
  apply PiLp.ext
  intro i
  change fderiv ℝ (fun y => h y - 1) x (axis i) = fderiv ℝ h x (axis i)
  exact DFunLike.congr_fun (fderiv_sub_const (𝕜 := ℝ) (x := x) (f := h) 1) (axis i)

theorem weighted_deviation : Bound 2 (weight⁻¹ • deviation h) (N h k) :=
  (Bound.initial_value d.smooth_deviation d.weighted).mono (metric_le _ _)

theorem decay : Bound 6 (deviation h) (S₃ * N h k) := by
  letI : InnerProductSpace ℝ (Mat 3) := Harmonic.InteriorHessian.frobeniusInner 3
  have hb : Bound 2 (classicalGradient (deviation h)) (N h k) := by
    rw [first_deviation]
    exact (Bound.unweighted d.gradient).mono
      ((le_add_of_nonneg_right (Iteration.size_nonneg 2 k)).trans (input_le _ _))
  obtain ⟨hm,he⟩ := EndWaves.Transfer.weighted_value (E := Mat 3) (f := deviation h) (d.smooth_deviation.of_le (by simp))
    d.weighted_deviation.mem hb.mem
  rw [← toReal_eLpNorm hm.1,← toReal_eLpNorm hb.mem.1] at he
  exact ⟨hm,he.trans (mul_le_mul_of_nonneg_left hb.le Sobolev.S₃_pos.le)⟩

theorem base_six : Bound 6 (base h) (S₃ * N h k) :=
  d.decay.dominate ((CanonicalSlab.data_continuous d.patch).sub
    continuous_const).aestronglyMeasurable (fun x => (CanonicalSlab.entry_norm d.patch x).le)

theorem base_two : Bound 2 (weight⁻¹ • base h) (N h k) := by
  have hc : Continuous (base h) :=
    (CanonicalSlab.data_continuous d.patch).sub continuous_const
  refine d.weighted_deviation.dominate (((Weighted.weight_smooth.continuous.inv₀
    (fun x => (Weighted.weight_pos x).ne')).smul hc).aestronglyMeasurable) fun x => ?_
  rw [Pi.smul_apply',Pi.smul_apply',norm_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (CanonicalSlab.entry_norm d.patch x).le (norm_nonneg _)

end Datum
end Curvature.Einstein.Filled
