import Curvature.Registration.Prefix.Physical

/-!
# Returning an entire physical prefix to its original scale

Lemma 130.18 (`st:fd195-2:induction`). All terms in the ambient
sum have the same slots as in the original metric. Using the smallest
weight for those terms and the largest one for the initial sum leaves
exactly the power r⁻ʲ. The initial size may vanish.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Registration.PhysicalPrefix

variable {K v₀ T₀ η r : ℝ} {m : ℕ} (X : PhysicalPrefix K v₀ T₀ η r m)

theorem jet_lower (j : ℕ) (s : X.W.J) :
    ENNReal.ofReal (r ^ ((j:ℝ)+1/2)) * X.W.dev.H s j ≤ X.hₑ j s := by
  rw [X.hₑ_eq,Development.H,Temporal.Space.H,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  have he : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  exact Real.rpow_le_rpow_of_exponent_ge X.scale_pos X.scale_le
    (add_le_add_left (Nat.cast_le.mpr he) _)

theorem data_upper (j : ℕ) :
    X.Qₑ j ≤ ENNReal.ofReal (√r) * X.W.D.P j := by
  rw [X.Qₑ_eq,MaximalData.P,IsRiemannian.intrinsicSize,Finset.mul_sum,Real.sqrt_eq_rpow]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
  exact Real.rpow_le_rpow_of_exponent_ge X.scale_pos X.scale_le
    (le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem unscale {j : ℕ} {C : ℝ} (hc : 0 ≤ C)
    (hu : X.sup j ≤ ENNReal.ofReal C * X.Qₑ j) :
    (⨆ s : X.W.J, X.W.dev.H s j) ≤ ENNReal.ofReal ((r^j)⁻¹ * C) * X.W.D.P j := by
  have hr := X.scale_pos
  refine iSup_le fun s => ?_
  apply (ENNReal.mul_le_mul_iff_right
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr ((j:ℝ)+1/2))).ne'
    ENNReal.ofReal_ne_top).mp
  have hb : X.hₑ j s ≤ ENNReal.ofReal C * X.Qₑ j :=
    (le_iSup (X.hₑ j) s).trans hu
  refine (X.jet_lower j s).trans ((hb.trans (mul_le_mul_right (X.data_upper j) _)).trans_eq ?_)
  rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul hc,
    ← ENNReal.ofReal_mul (by positivity),Real.rpow_add hr,Real.rpow_natCast,
    ← Real.sqrt_eq_rpow]
  have he : C * √r = r^j * √r * ((r^j)⁻¹ * C) := by
    field_simp
  rw [he]

end Curvature.Registration.PhysicalPrefix
