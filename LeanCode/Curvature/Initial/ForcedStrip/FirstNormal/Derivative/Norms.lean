import Curvature.Initial.ForcedStrip.FirstNormal.Derivative.Estimate

/-!
# All-time second norm and the two strip norms

Lemma 49.22 (`st:initial-angular:W-bounds`). Both the leaf measure
and the volume restriction are supported on the closed strip. The
normal and tangential derivative sizes are separately bounded by
the full derivative size.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.FirstNormal.Derivative
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Continuity (times dV)
open Norms (timeSup leafLp stripLp magnitude)
open Low (vectorSize)

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    (H : Datum τ CL ε g k F) (hsmall : CL*ε ≤ 1/2) (d : Direction w) {s : ℝ}

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false

local notation "W" => F.W w g d
local notation "Y" => F.vectorDLength g w W
local notation "A" => F.A₁ w g d
local notation "T" => F.firstThetaSize w g d
local notation "M" => F.M₁ w g d
local notation "K" => ENNReal.ofReal (factor CL)
local notation "D" => ENNReal.ofReal (singleCost CL) * (T + A + ENNReal.ofReal ε*M)

private theorem area_eq (F : Phase) (g : Field) (w : Sphere) (hs : s ∈ times 2)
    (u : Ambient → ℝ) :
    eLpNorm u 2 (F.area g w s) = leafLp F g w s 2 u :=
  (Volume.chart_embedding w F hs).eLpNorm_map_measure

include H hsmall

theorem leaf_two (hs : s ∈ times 2) : leafLp F g w s 2 Y ≤ D := by
  have hm : ∀ᵐ x ∂F.area g w s, x ∈ F.S w :=
    ((Volume.chart_embedding w F hs).ae_map_iff (p := fun x => x ∈ F.S w)).mpr
      (.of_forall fun _ => F.mem w ⟨hs,trivial⟩)
  obtain ⟨ht,_,hg,_,hl⟩ := factor_bounds H.ambient.constant
  have le : ENNReal.ofReal (CL*ε) ≤ K * ENNReal.ofReal ε := by
    rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant)]
    exact mul_le_mul_left hl _
  rw [← area_eq F g w hs]
  refine estimate H hsmall d (by norm_num) hm ?_ ?_ ?_ ?_ ?_
  · rw [area_eq F g w hs]
    exact (firstTheta_leaf_two H hsmall d hs).trans (mul_le_mul_left ht _)
  · rw [area_eq F g w hs]
    exact ((le_iSup₂_of_le s hs le_rfl).trans (gradient_sup H hsmall d)).trans
      (mul_le_mul_left hg _)
  · rw [area_eq F g w hs]
    exact (p_leaf_two H w hs).trans le
  · rw [area_eq F g w hs]
    exact ((le_iSup₂_of_le s hs le_rfl).trans (theta_sup H w)).trans
      (mul_le_mul_left hl _)
  · rw [area_eq F g w hs]
    exact (q_leaf_two H w hs).trans le

theorem strip_four : stripLp F g w 4 Y ≤ D := by
  obtain ⟨_,ht,hg,hl,_⟩ := factor_bounds H.ambient.constant
  have le : 8 * ENNReal.ofReal (CL*ε) ≤ K * ENNReal.ofReal ε := by
    rw [ENNReal.ofReal_mul (zero_le_one.trans H.ambient.constant),← mul_assoc]
    exact mul_le_mul_left hl _
  refine estimate H hsmall d (by norm_num)
    (ae_restrict_mem (Volume.closed w F).measurableSet) ?_ ?_
    ((p_strip_four H hsmall w).trans le) ((theta_strip_four H hsmall w).trans le)
    ((q_strip_four H hsmall w).trans le)
  · refine (firstTheta_strip_four H hsmall d).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_left ht _
  · exact (gradient_four H hsmall d).trans (mul_le_mul_left hg _)

theorem strip_two : stripLp F g w 2 Y ≤ 8 * D := by
  simpa using bulk_of_uniform H hsmall (by decide : 0 < (2:ℕ))
    (LapseMultipliers.full_continuous H (H.inverse.regular_W H.ambient d))
    («A» := D) (fun _ hs => by simpa using leaf_two H hsmall d hs)

theorem normal_two : stripLp F g w 2 (vectorSize g (F.vectorN g w W)) ≤ 8 * D := by
  refine le_trans (eLpNorm_mono_ae ?_) (strip_two H hsmall d)
  filter_upwards [ae_restrict_mem (μ := dV g) (Volume.closed w F).measurableSet] with x hx
  rw [vectorSize,Real.norm_of_nonneg (show 0 ≤ Continuity.length _ _ from Real.sqrt_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ Y x from Real.sqrt_nonneg _)]
  apply le_of_sq_le_sq _ (show 0 ≤ Y x from Real.sqrt_nonneg _)
  rw [LapseMultipliers.derivative_sq H hx]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem tangent_leaf_two (hs : s ∈ times 2) :
    leafLp F g w s 2 (F.vectorPLength g w W) ≤ D := by
  refine le_trans (eLpNorm_mono ?_) (leaf_two H hsmall d hs)
  intro y
  have hx : F.X w (s,y) ∈ F.S w := F.mem w ⟨hs,trivial⟩
  rw [Phase.pullScalar,Phase.pullScalar,
    Real.norm_of_nonneg (show 0 ≤ F.vectorPLength g w W _ from Real.sqrt_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ Y _ from Real.sqrt_nonneg _)]
  apply le_of_sq_le_sq _ (show 0 ≤ Y (F.X w (s,y)) from Real.sqrt_nonneg _)
  rw [LapseMultipliers.derivative_sq H hx]
  exact le_add_of_nonneg_right (sq_nonneg _)

end Curvature.Initial.ForcedStrip.FirstNormal.Derivative
