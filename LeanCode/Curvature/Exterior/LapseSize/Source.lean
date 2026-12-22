import Curvature.Exterior.LapseEquation.Leaf
import Curvature.Green.LogLapse.Energy.Integral
import Curvature.Initial.NormalLapseEstimate.Ambient

/-!
# The lapse source on a normal slice

For `st:fd094-1:lapse-size`, the mass uses only the undifferentiated
part of the given H¹ bound. Both norms use the physical slice measure.
The lapse defect and the lapse have identical differential lengths.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Exterior

open Harmonic (X)
open Initial.Continuity (tensorLength)
open Parabolic.Graph (gradientLength metricGradient)
open Green.LogLapse (IntegralBound)
open Sobolev (classicalGradient)

def Fields.lapseSource (f : Fields) (t : ℝ) (x : X) :=
  f.lapse t x * tensorLength (f.spatial t) (f.k t) x ^ 2

namespace Input

variable {p : Parameters} {η t : ℝ} {f : Fields} (d : Input p η f)
include d

theorem tensorLength_continuous (ht : t ∈ Icc 0 f.S) :
    Continuous (tensorLength (f.spatial t) (f.k t)) :=
  Initial.NormalLapseEstimate.tensor_continuous
    ⟨(d.leaf_metric ht).smooth,contDiffOn_univ.mp (d.patch ht).smooth_second,
      (d.leaf_metric ht).positive,fun x => (d.patch ht).symmetric _ (mem_univ x)⟩

theorem lapseSource_continuous (ht : t ∈ Icc 0 f.S) : Continuous (f.lapseSource t) :=
  (d.leaf_lapse ht).continuous.mul ((d.tensorLength_continuous ht).pow 2)

theorem lapseSource_nonneg (ht : t ∈ Icc 0 f.S) (x : X) : 0 ≤ f.lapseSource t x :=
  mul_nonneg (d.geometry.positive _ (point_mem (f := f) ht x)).le (sq_nonneg _)

theorem lapseSource_le (ht : t ∈ Icc 0 f.S) (x : X) :
    f.lapseSource t x ≤ tensorLength (f.spatial t) (f.k t) x ^ 2 :=
  mul_le_of_le_one_left (sq_nonneg _) (d.lapse _ (point_mem (f := f) ht x)).2

theorem tensorLength_two (ht : t ∈ Icc 0 f.S) :
    eLpNorm (tensorLength (f.spatial t) (f.k t)) 2 (f.μ t) ≤ ENNReal.ofReal (p.K * η) := by
  refine le_trans ?_ (d.energy t ht)
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2 : ℕ) ≠ 0)).mp
  rw [Fields.energy,← ENNReal.rpow_mul_natCast]
  norm_num

theorem second_square (ht : t ∈ Icc 0 f.S) :
    IntegralBound (f.μ t) (fun x => tensorLength (f.spatial t) (f.k t) x ^ 2) ((p.K * η)^2) :=
  IntegralBound.square (d.tensorLength_continuous ht).aestronglyMeasurable
    (mul_nonneg (zero_le_one.trans p.size) d.small.1) (d.tensorLength_two ht)

theorem lapseSource_integrable (ht : t ∈ Icc 0 f.S) : Integrable (f.lapseSource t) (f.μ t) := by
  refine (d.second_square ht).integrable.mono'
    (d.lapseSource_continuous ht).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (d.lapseSource_nonneg ht x)]
  exact d.lapseSource_le ht x

theorem lapseSource_integral_le (ht : t ∈ Icc 0 f.S) :
    (∫ x, f.lapseSource t x ∂f.μ t) ≤ (p.K * η)^2 :=
  (integral_mono (d.lapseSource_integrable ht) (d.second_square ht).integrable
    (d.lapseSource_le ht)).trans (d.second_square ht).bound

theorem lapseDefect_grad (ht : t ∈ Icc 0 f.S) :
    MemLp (gradientLength (f.spatial t) (fun x => 1 - f.lapse t x)) 2 (f.μ t) := by
  have he (x : X) : classicalGradient (fun y => 1 - f.lapse t y) x =
      -classicalGradient (f.lapse t) x := by
    unfold classicalGradient
    rw [fderiv_const_sub]
    rfl
  have hh : gradientLength (f.spatial t) (fun x => 1 - f.lapse t x) =
      gradientLength (f.spatial t) (f.lapse t) := by
    funext x
    simp only [gradientLength,metricGradient,he,map_neg,neg_apply,neg_neg]
  rw [hh]
  exact d.grad t ht

end Input
end Curvature.Exterior
