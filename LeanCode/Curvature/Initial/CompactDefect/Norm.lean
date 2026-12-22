import Curvature.Initial.CompactDefect.Kernel
import Curvature.FIO.Cubes.Support

/-!
# The spatial norm of the compact error
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real InnerProductSpace
noncomputable section

namespace Curvature.Initial.CompactDefect.Data
open Angular (Sphere Space)
open ScalarAssembly (BallSupport inverse inverse_spec extended extended_eq)
open Bounds (D)
open Differentiate (normalization)

variable (d : Data) {R : ℝ} {f : D}

def cost (R : ℝ) :=
  normalization * √(4*π * volume.real K) *
    (R^(3/2:ℝ) * d.remainderNorm / √3 + R^(5/2:ℝ) * d.backgroundNorm * d.Q / √5)

theorem cost_eq (hR : 0 < R) : d.cost R = √(volume.real K) * d.size R := by
  have he (j : ℕ) : √(R^j) = R^((j:ℝ)/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_natCast_mul hR.le,mul_one_div]
  unfold cost size
  simp only [Real.sqrt_mul (by positivity : 0 ≤ 4*π),Real.sqrt_div (by positivity : 0 ≤ R^3),
    Real.sqrt_div (by positivity : 0 ≤ R^5),he,Nat.cast_ofNat]
  ring

theorem cost_nonneg (hR : 0 < R) : 0 ≤ d.cost R := by
  rw [d.cost_eq hR]
  exact mul_nonneg (Real.sqrt_nonneg _) (d.size_nonneg R)

theorem difference_mem (hR : 0 < R) (hf : BallSupport f R) :
    MemLp (d.T f - inverse (d.mul f)) 2 volume := by
  have hk : IsCompact K := isCompact_closedBall _ _
  have hm : Measurable (d.T f) := Bounds.borel d.phase d.bounded
    (Lp.stronglyMeasurable f.val).measurable
  have hv := memLp_indicator_const (μ := volume) 2 hk.measurableSet
    (d.size R * ‖f.val‖) (.inr hk.measure_lt_top.ne)
  refine hv.mono ((hm.sub (inverse_spec _).1.measurable).aestronglyMeasurable) ?_
  filter_upwards [d.pointwise hR hf] with x hx
  rw [Pi.sub_apply]
  by_cases hh : x ∈ K
  · rw [indicator_of_mem hh,Real.norm_of_nonneg (mul_nonneg (d.size_nonneg _) (norm_nonneg _))]
    exact hx
  rw [d.exterior f hh,norm_zero]
  exact norm_nonneg _

theorem difference_bound (hR : 0 < R) (hf : BallSupport f R) :
    ‖(d.difference_mem hR hf).toLp _‖ ≤ d.cost R * ‖f.val‖ := by
  rw [d.cost_eq hR,mul_assoc]
  refine FIO.Cubes.compact_L2 (isCompact_closedBall (0:Space) (3/2)) _
    (mul_nonneg (d.size_nonneg _) (norm_nonneg _)) ?_
  filter_upwards [(d.difference_mem hR hf).coeFn_toLp,d.pointwise hR hf] with x he hx
  rw [he,Pi.sub_apply]
  exact ⟨d.exterior f,hx⟩

theorem flat_mem (f : D) : MemLp (inverse (d.mul f)) 2 volume :=
  (Lp.memLp _).ae_eq (inverse_spec _).2

theorem flat_class (f : D) :
    (d.flat_mem f).toLp _ = FIO.frequency.symm (d.angular f.val) :=
  Lp.ext ((d.flat_mem f).coeFn_toLp.trans (inverse_spec (d.mul f)).2.symm)

theorem output_mem (hR : 0 < R) (hf : BallSupport f R) : MemLp (d.T f) 2 volume := by
  simpa only [sub_add_cancel] using (d.difference_mem hR hf).add (d.flat_mem f)

theorem output_sub (hR : 0 < R) (hf : BallSupport f R) :
    (d.output_mem hR hf).toLp _ - FIO.frequency.symm (d.angular f.val) =
      (d.difference_mem hR hf).toLp _ := by
  rw [← d.flat_class]
  rfl

theorem output_bound (hR : 0 < R) (hf : BallSupport f R) :
    ‖(d.output_mem hR hf).toLp _‖ ≤ (d.cost R + d.backgroundNorm) * ‖f.val‖ := by
  have he := d.output_sub hR hf
  rw [sub_eq_iff_eq_add.mp he,add_mul]
  exact (norm_add_le ..).trans (add_le_add (d.difference_bound hR hf)
    ((FIO.frequency.symm.norm_map _).trans_le (d.angular_bound _)))

theorem bound (hR : 0 < R) (hf : BallSupport f R) :
    MemLp (d.T f) 2 volume ∧
    extended (d.T f - inverse (d.mul f)) ≤ ENNReal.ofReal (d.cost R) * ‖f.val‖ₑ ∧
    extended (d.T f) ≤ ENNReal.ofReal (d.cost R + d.backgroundNorm) * ‖f.val‖ₑ := by
  refine ⟨d.output_mem hR hf,?_,?_⟩
  · rw [extended_eq (d.difference_mem hR hf),← ofReal_norm,← ofReal_norm,
      ← ENNReal.ofReal_mul (d.cost_nonneg hR)]
    exact ENNReal.ofReal_le_ofReal (d.difference_bound hR hf)
  rw [extended_eq (d.output_mem hR hf),← ofReal_norm,← ofReal_norm,
    ← ENNReal.ofReal_mul (add_nonneg (d.cost_nonneg hR) d.background_nonneg)]
  exact ENNReal.ofReal_le_ofReal (d.output_bound hR hf)

end Curvature.Initial.CompactDefect.Data
