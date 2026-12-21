import Curvature.Initial.SpatialBounds.Fields

/-!
# Ordered derivatives in the normalized graph chart

Definition `st:fm067-1:graph-prefix`. The two top orders are
orthogonal summands of the ordered Cartesian norm. Cauchy–Schwarz
converts this into a sum of the two L² norms, with factor √2.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius Topology
noncomputable section

namespace Curvature.Initial.NormalizedPrefix
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (grad hess)
open SpatialBounds (partialLength)
open Continuity (orderedLength orderedNorm orderedLength_sq)

def secondPartialLength (g : Field) (x : Ambient) : ℝ :=
  √(∑ i, ∑ j, ‖hess g x i j‖^2)

theorem grad_smooth {g : Field} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (grad g) :=
  contDiff_pi.mpr fun i => (hg.fderiv_right (by simp : (∞:ℕ∞ω)+1 ≤ (∞:ℕ∞ω))).clm_apply
    (contDiff_const (c := RicciCoordinates.axis i))

theorem grad_compact {g : Field} (hg : ∀ x, 1 < ‖x‖ → g x = 1) :
    HasCompactSupport (grad g) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : Ambient) 1) fun x hx => ?_
  have hi := lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hx)
  have he : g =ᶠ[𝓝 x] fun _ => 1 :=
    (continuousAt_id.norm.eventually (lt_mem_nhds hi)).mono fun y hy => hg y hy
  funext i
  change fderiv ℝ g x (RicciCoordinates.axis i) = 0
  rw [he.fderiv_eq,fderiv_fun_const]
  rfl

private theorem norm_sq (F : Ambient → ℝ) :
    eLpNorm F 2 volume ^ 2 = ∫⁻ x, ‖F x‖ₑ ^ 2 := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := F) (μ := volume) (p := 2) two_ne_zero

private theorem pair (g : Field) (x : Ambient) :
    ‖partialLength g x‖ₑ^2 + ‖secondPartialLength g x‖ₑ^2 ≤ ‖orderedLength g x‖ₑ^2 := by
  have he (z : ℝ) : ‖z‖ₑ^2 = ENNReal.ofReal (z^2) := by
    rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),Real.norm_eq_abs,sq_abs]
  rw [he,he,he,← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),orderedLength_sq,
    partialLength,secondPartialLength,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  exact ENNReal.ofReal_le_ofReal (add_le_add (le_add_of_nonneg_left (sq_nonneg _)) le_rfl)

theorem sum_squares {g : Field} (hg : ContDiff ℝ ∞ g) :
    eLpNorm (partialLength g) 2 volume ^ 2 + eLpNorm (secondPartialLength g) 2 volume ^ 2 ≤
      orderedNorm g ^ 2 := by
  have hc : Continuous (partialLength g) :=
    (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (grad_smooth hg).continuous).norm.pow 2).sqrt
  rw [orderedNorm,norm_sq,norm_sq,norm_sq,← lintegral_add_left (hc.measurable.enorm.pow_const 2)]
  exact lintegral_mono (pair g)

private theorem cauchy {x y : ℝ≥0∞} {B : ℝ} (hB : 0 ≤ B)
    (h : x^2 + y^2 ≤ ENNReal.ofReal B ^ 2) : x+y ≤ ENNReal.ofReal (√2 * B) := by
  have hx : x ≠ ⊤ := ((ENNReal.pow_le_pow_left_iff (by decide : 2 ≠ (0:ℕ))).mp
    (le_self_add.trans h)).trans_lt ENNReal.ofReal_lt_top |>.ne
  have hy : y ≠ ⊤ := ((ENNReal.pow_le_pow_left_iff (by decide : 2 ≠ (0:ℕ))).mp
    (le_add_self.trans h)).trans_lt ENNReal.ofReal_lt_top |>.ne
  have hh := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_pow,
    ENNReal.toReal_pow,ENNReal.toReal_pow,ENNReal.toReal_ofReal hB] at hh
  apply (ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_add hx hy,ENNReal.toReal_ofReal (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith [sq_nonneg (x.toReal-y.toReal)]

theorem ordered_bound {g : Field} {C ε : ℝ} (hg : ContDiff ℝ ∞ g)
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (ho : orderedNorm g ≤ ENNReal.ofReal (C * ε)) :
    eLpNorm (partialLength g) 2 volume + eLpNorm (secondPartialLength g) 2 volume ≤
      ENNReal.ofReal (√2 * C * ε) := by
  rw [mul_assoc]
  exact cauchy (mul_nonneg hC hε) ((sum_squares hg).trans (ENNReal.pow_le_pow_left ho))

end Curvature.Initial.NormalizedPrefix
