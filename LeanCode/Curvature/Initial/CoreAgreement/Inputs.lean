import Curvature.Initial.CoreAgreement.Assemble

/-!
# Core bounds for the undifferentiated and covariant fields

Use the first angular theorem and its trace estimate for the fourth
norm of the projected shape variation. For the normal part of the
lapse gradient, compare the horizontal half derivative to order zero
before converting area and volume.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.CoreAgreement
open Parabolic.Graph (Field Ambient Label Plane)
open Angular (Sphere planeAt)
open Annulus (Parameters CutoffInput)
open StripSelection (Frame phase)
open CutoffData (U)
open Extension.Classical (Setup Matrix3)
open Sobolev (axis classicalGradient)
open RicciCoordinates (form field)
open Inversion (Seed)
open ForcedStrip (Phase Datum Direction Types AmbientTensor)
open SelectedCartesian (core core_open)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}
    {τ : Types} {CL ε : ℝ} {w : Sphere} {x : Ambient} {g h k : Field} {u : Seed}
    {F : Phase} {r : Bounds.Regular h u}
open scoped ENNReal
open ForcedStrip
open ForcedStrip.Norms (stripLp stripSup magnitude leafLp mixedH leafH)
open SelectedCartesian (inner FirstBounds)
open Continuity (dV length)

variable {C B K : ℝ} {q : ℝ≥0∞}


variable (H : Datum τ CL ε g k F) (hs : ε ≤ First.threshold CL)
    (hi : core ⊆ F.S w) (d : Direction w)
local notation "V" => F.v w g d
local notation "W'" => F.W w g d
local notation "T" => F.T₁ w g d
local notation "A₁" => First.constant CL

include H hs

theorem scalar_two {φ : Ambient → ℝ} (hφ : Regular (F.S w) φ) :
    stripLp F g w 2 φ ≤ 4 * mixedH F w 2 (1/2) φ := by
  have hc := First.small H.ambient.constant hs
  have hh : Norms.factor CL ε ≤ 2 := by
    have hg := LapseMultipliers.vector_cost H hc
    have he : Norms.cost 1 0 = 6 := by
      norm_num [Norms.cost,Norms.count,Fintype.card_congr LapseMultipliers.vectorIndex]
    rw [Norms.upperCost,he,ENNReal.ofReal_ofNat] at hg
    exact (ENNReal.mul_le_mul_iff_right (by norm_num : (6:ℝ≥0∞) ≠ 0) (by norm_num)).mp
      (hg.trans_eq (by norm_num))
  refine (VectorTrace.Bulk.strip_of_leaf H hc hφ.smooth.continuousOn
    (by norm_num : (2:ℝ≥0∞) < ⊤) (v := fun s => leafH F w s (1/2) φ) ?_).trans_eq ?_
  · filter_upwards [show ∀ᵐ s ∂Norms.timeMeasure, s ∈ Continuity.times 2 from
      ae_restrict_mem measurableSet_Icc] with s hst
    exact (Norms.scalar H.ambient hst (H.low.slope_bound w s hst)
      ((Leaf.smooth_of_regular hφ s).pull_continuous hst)).2.trans
      (mul_le_mul' hh (FirstNormal.slice_mono _ _ _ _ (by norm_num)))
  · rw [show (2:ℝ≥0∞)*2 = 4 by norm_num]
    rfl

theorem v_point (hx : x ∈ F.S w) : |V x| ≤ A₁*ε := by
  have he : ‖V x‖ₑ ≤ _ := (le_iSup₂_of_le x hx le_rfl).trans (First.estimate H hs d).v_sup
  rw [← ofReal_norm,Real.norm_eq_abs,← ENNReal.ofReal_mul
    (First.constant_pos H.ambient.constant).le] at he
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (First.constant_pos H.ambient.constant).le H.ambient.positive.le)).mp he

theorem W_point (hx : x ∈ F.S w) : ‖W' x - d.e‖ ≤ A₁*ε := by
  have he : ‖‖W' x - d.e‖‖ₑ ≤ _ := (le_iSup₂_of_le x hx le_rfl).trans
    (First.estimate H hs d).remainder_sup
  rw [← ofReal_norm,norm_norm,← ENNReal.ofReal_mul (First.constant_pos H.ambient.constant).le] at he
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (First.constant_pos H.ambient.constant).le H.ambient.positive.le)).mp he

theorem W_size (hx : x ∈ F.S w) : ‖W' x‖ ≤ A₁ + 1 := by
  have he := (W_point H hs d hx).trans
    (mul_le_of_le_one_right (First.constant_pos H.ambient.constant).le H.ambient.unit)
  exact (norm_le_norm_sub_add (W' x) d.e).trans (add_le_add he d.unit.le)

include hi

theorem dPv_bound :
    Bound 2 (Low.vectorSize g (F.dP g w V))
      (densityCost 2 * (FirstNormal.gradientCost CL * A₁)) ε := by
  have hc := (First.constant_pos H.ambient.constant).le
  have hg := zero_le_one.trans (FirstNormal.gradientCost_one H.ambient.constant)
  refine Bound.strip H hi (mul_nonneg hg hc) (FirstNormal.gradient_continuous H
    (H.inverse.regular_v H.ambient d)) ?_
  rw [mul_assoc,ENNReal.ofReal_mul hg,ENNReal.ofReal_mul hc]
  exact (FirstNormal.gradient_two H (First.small H.ambient.constant hs) d).trans
    (mul_le_mul_right (First.estimate H hs d).lapse _)

theorem Nv_bound :
    Bound 2 (F.r w g d) (densityCost 2 * (4 * A₁)) ε := by
  have hc := (First.constant_pos H.ambient.constant).le
  have hr := H.inverse.regular_r H.ambient d
  refine Bound.strip H hi (by positivity) hr.smooth.continuousOn ?_
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
    ENNReal.ofReal_ofNat,ENNReal.ofReal_mul hc]
  exact (scalar_two H hs hr).trans (mul_le_mul_right (First.estimate H hs d).r_half _)

theorem dW_bound :
    Bound 2 (F.vectorDLength g w W') (densityCost 2 * A₁) ε := by
  have hc := (First.constant_pos H.ambient.constant).le
  refine Bound.strip H hi hc (LapseMultipliers.full_continuous H
    (H.inverse.regular_W H.ambient d)) ?_
  rw [ENNReal.ofReal_mul hc]
  exact (First.estimate H hs d).derivative_two

theorem T_bound : Bound 2 (magnitude g T) (densityCost 2 * A₁) ε := by
  have hc := (First.constant_pos H.ambient.constant).le
  refine Bound.strip H hi hc (VectorTrace.magnitude_continuous H
    (H.inverse.regular_T₁ H.ambient d)) ?_
  rw [ENNReal.ofReal_mul hc]
  exact le_self_add.trans (First.estimate H hs d).theta

theorem dT_bound : Bound 2 (F.tensorDLength g w T) (densityCost 2 * A₁) ε := by
  have hc := (First.constant_pos H.ambient.constant).le
  refine Bound.strip H hi hc (FirstNormal.Bulk.full_tensor H
    (H.inverse.regular_T₁ H.ambient d)) ?_
  rw [ENNReal.ofReal_mul hc]
  exact le_add_self.trans (First.estimate H hs d).theta

theorem T_four :
    Bound 4 (magnitude g T) (densityCost 4 * (8 * (CL^2 * A₁))) ε := by
  have hc := (First.constant_pos H.ambient.constant).le
  have hl := zero_le_one.trans H.ambient.constant
  refine Bound.strip H hi (by positivity) (VectorTrace.magnitude_continuous H
    (H.inverse.regular_T₁ H.ambient d)) ?_
  rw [mul_assoc,mul_assoc (CL^2),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),
    ENNReal.ofReal_ofNat,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow hl,
    ENNReal.ofReal_mul hc]
  exact (FirstNormal.firstTheta_strip_four H (First.small H.ambient.constant hs) d).trans
    (mul_le_mul_right (mul_le_mul_right (First.estimate H hs d).theta _) _)

omit hs in
theorem symbol_bound (hq : q = 2 ∨ q = 4) :
    Bound q (Low.symbolLength g) (densityCost q * (8*CL)) ε := by
  have hc := zero_le_one.trans H.ambient.constant
  refine Bound.strip H hi (by positivity) (VectorTrace.Bulk.symbols_continuous H).continuousOn ?_
  rw [mul_assoc,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 8),ENNReal.ofReal_ofNat]
  rcases hq with rfl|rfl
  · exact (VectorTrace.Time.symbol_bounds H w).1
  · exact (VectorTrace.Time.symbol_bounds H w).2.1

end Curvature.Initial.CoreAgreement
