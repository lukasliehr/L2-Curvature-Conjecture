import Curvature.Parabolic.EnergySpace.Basic

/-!
# Norms of the primitive and its restrictions

In `sc:parabolic:heat-inverse`, the prefix length may vanish. At the left endpoint the Bochner
integral and the norm over the empty interval are both zero.
There is no upper bound on the time interval in this calculation.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real
noncomputable section

namespace Curvature.Parabolic.HeatInverse
open Energy (μ Times Square primitive)

variable {T : ℝ} {X : Type*} [NormedAddCommGroup X]

def prefixNorm (u : Square T X) (t : Times T) :=
  (eLpNorm (u : ℝ → X) 2 (μ t.val)).toReal

theorem prefix_mem (u : Square T X) (t : Times T) :
    MemLp (u : ℝ → X) 2 (μ t.val) := (Lp.memLp u).mono_measure (Energy.measure_le t)

theorem prefix_nonneg (u : Square T X) (t : Times T) : 0 ≤ prefixNorm u t := ENNReal.toReal_nonneg

theorem prefix_le (u : Square T X) (t : Times T) : prefixNorm u t ≤ ‖u‖ :=
  (ENNReal.toReal_mono (Lp.memLp u).2.ne (eLpNorm_mono_measure u (Energy.measure_le t))).trans_eq
    (Lp.norm_def u).symm

theorem prefix_start (u : Square T X) (hT : 0 < T) :
    prefixNorm u (Energy.start hT) = 0 := by
  simp [prefixNorm,Energy.start,μ]

theorem prefix_end (u : Square T X) (hT : 0 < T) :
    prefixNorm u ⟨T,right_mem_Icc.mpr hT.le⟩ = ‖u‖ :=
  (Lp.norm_def u).symm

theorem prefix_sq (u : Square T X) (t : Times T) :
    prefixNorm u t ^ 2 = ∫ s, ‖u s‖ ^ 2 ∂μ t.val := by
  rw [prefixNorm,(prefix_mem u t).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat]
  simp_rw [Real.rpow_two]
  rw [ENNReal.toReal_ofReal (by positivity)]
  simpa only [Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
    (x := ∫ s, ‖u s‖ ^ 2 ∂μ t.val) (n := 2) (by positivity) (by decide)

theorem mass (T : ℝ) : μ T univ = ENNReal.ofReal T := by
  rw [μ,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero]

variable [NormedSpace ℝ X]

theorem primitive_norm (u : Square T X) (t : Times T) :
    ‖primitive u t‖ ≤ √t.val * prefixNorm u t := by
  have hh := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2)
    (prefix_mem u t).1
  rw [mass,ENNReal.toReal_one,ENNReal.toReal_ofNat,show (1/1-1/2:ℝ) = 1/2 by norm_num,
    ENNReal.ofReal_rpow_of_nonneg t.property.1 (by norm_num),← Real.sqrt_eq_rpow,mul_comm,
    eLpNorm_one_eq_lintegral_enorm] at hh
  have he : ‖primitive u t‖ₑ ≤ ENNReal.ofReal √t.val * eLpNorm (u : ℝ → X) 2 (μ t.val) :=
    (enorm_integral_le_lintegral_enorm _).trans hh
  have h := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (prefix_mem u t).2).ne he
  rw [toReal_enorm,ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at h
  exact h

theorem primitive_uniform (u : Square T X) (t : Times T) :
    ‖primitive u t‖ ≤ √T * ‖u‖ :=
  (primitive_norm u t).trans (mul_le_mul (Real.sqrt_le_sqrt t.property.2)
    (prefix_le u t) (prefix_nonneg _ _) (Real.sqrt_nonneg _))

variable {𝕜 Y Z : Type*} [RCLike 𝕜] [NormedSpace 𝕜 X] [IsScalarTower ℝ 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]
    {i : Y →L[𝕜] X} {j : Z →L[𝕜] Y} {hT : 0 < T}

theorem zero_value (u : Energy.zero hT i j) (t : Times T) :
    i (Energy.path u.val t) = primitive (Energy.velocity u.val) t := by
  rw [Energy.identity,show Energy.initial u.val = 0 from u.property,map_zero,zero_add,
    Energy.primitive_eq]

theorem zero_trace (u : Energy.zero hT i j) :
    (∀ t : Times T, ‖i (Energy.path u.val t)‖ ≤ √t.val * prefixNorm (Energy.velocity u.val) t) ∧
    ∀ t : Times T, ‖i (Energy.path u.val t)‖ ≤ √T * ‖Energy.velocity u.val‖ := by
  constructor <;> intro t <;> rw [zero_value]
  · exact primitive_norm ..
  · exact primitive_uniform ..

theorem zero_trace_sup (u : Energy.zero hT i j) :
    ‖(⟨fun t => i (Energy.path u.val t),i.continuous.comp (Energy.path u.val).continuous⟩ :
      C(Times T,X))‖ ≤ √T * ‖Energy.velocity u.val‖ :=
  (ContinuousMap.norm_le _ (by positivity)).mpr (zero_trace u).2

end Curvature.Parabolic.HeatInverse
