import Curvature.Initial.HorizontalCalculus.Chart
import Curvature.Heat.Holder

/-!
# Scalar planar bounds for leaf embeddings

For (P3)(i) in `st:fd062-2:products`, the fourth-power estimate
uses the homogeneous half-order embedding. The negative estimates
use compact tests and the bilinear distribution norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Distributions SchwartzMap InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalCalculus
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open RicciCoordinates (form Mat)
open Sobolev (Hs axis classicalGradient)
open Sobolev.VectorDistribution (complexInjection complexInjection_apply schwartz)
open ForcedStrip (Phase Types Slot)
open ForcedStrip.Norms (Horizontal Represents size)
open ForcedStrip.Leaf (Row rowSize Charts Acts CompactTest)
open ForcedStrip.Measurable (testMap dense)
open PlanarMultipliers (Action)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Sharp.PlaneSobolev (C four four_sq half_range)
open PlanarMultipliers (physical four_pos fourth core_rep)

def C₄ := max 1 (C (1/2)^4)

theorem C₄_one : 1 ≤ C₄ := le_max_left ..

variable {f : Plane → ℂ}

theorem fourth_interp (_hm : AEStronglyMeasurable f volume) (hh : size 1 f < ⊤) :
    eLpNorm f 4 volume ^ 4 ≤ ENNReal.ofReal C₄ * eLpNorm f 2 volume ^ 2 * size 1 f ^ 2 := by
  obtain ⟨u,hu⟩ := ForcedStrip.Norms.finite_iff.mp hh.ne
  obtain ⟨g,hg⟩ := Hs.exists_gradient u
  have he : ‖g‖ₑ ≤ ‖u‖ₑ := by
    apply enorm_le_iff_norm_le.mpr
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [Hs.norm_one_sq hg]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have ht := four_sq u g hg
  rw [eLpNorm_congr_ae (physical zero_le_one hu),Lp.enorm_def,
    eLpNorm_congr_ae (physical zero_le_one hu)] at ht
  rw [hu.size_eq,show (4:ℕ) = 2*2 by norm_num,pow_mul]
  refine (pow_le_pow_left₀ zero_le ht 2).trans ?_
  rw [mul_pow,mul_pow,← pow_mul,← mul_assoc,← ENNReal.ofReal_pow PlanarMultipliers.four_pos.le]
  exact mul_le_mul' (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_right ..)) _)
    (pow_le_pow_left₀ zero_le he _)

theorem fourth_bound (hf : size (1/2) f < ⊤) :
    eLpNorm f 4 volume ≤ ENNReal.ofReal (C (1/2)) * size (1/2) f := by
  obtain ⟨u,hu⟩ := ForcedStrip.Norms.finite_iff.mp hf.ne
  rw [hu.size_eq,← eLpNorm_congr_ae (physical half_range.1.le hu)]
  exact four u

theorem sup_bound (hf : size (3/2) f < ⊤) :
    eLpNorm f ⊤ volume ≤ ENNReal.ofReal PlanarMultipliers.embed * size (3/2) f := by
  obtain ⟨u,hu⟩ := ForcedStrip.Norms.finite_iff.mp hf.ne
  have hs : ((2:ℕ):ℝ)/2 < 3/2 := by norm_num
  have he := (Hs.representative_ae hs u (by norm_num)).trans (physical (by norm_num) hu)
  rw [hu.size_eq,← eLpNorm_congr_ae he,← (Hs.representative_sup hs u).1]
  refine iSup_le fun y => ?_
  rw [← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (show 0 ≤ PlanarMultipliers.embed from ENNReal.toReal_nonneg)]
  exact ENNReal.ofReal_le_ofReal (Hs.representative_bound hs u y)

theorem negative_half (hf : MemLp f (4/3) volume) :
    size (-1/2) f ≤ ENNReal.ofReal (C (1/2)) * eLpNorm f (4/3) volume := by
  letI : ENNReal.HolderTriple 4 (4/3) 1 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  have hp : (1:ℝ≥0∞) ≤ 4/3 := by
    rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num),one_mul]
    norm_num
  have he := ENNReal.HolderTriple.inv_add_inv_eq_inv 4 (4/3) 1
  rw [inv_one] at he
  rw [← ofReal_lpNorm hf,← ENNReal.ofReal_mul PlanarMultipliers.four_pos.le,
    ForcedStrip.Measurable.sublevel (hf.locallyIntegrable hp)
      (mul_nonneg PlanarMultipliers.four_pos.le lpNorm_nonneg)]
  intro φ
  rw [show -(-1/2:ℝ) = 1/2 by ring]
  have hφ := fourth le_rfl (core_rep (1/2) φ)
  obtain ⟨hi,hb⟩ := Heat.holder he hφ.1 hf
  refine (norm_integral_le_of_norm_le hi (.of_forall fun _ => (norm_mul ..).le)).trans ?_
  exact (hb.trans (mul_le_mul_of_nonneg_right hφ.2 lpNorm_nonneg)).trans_eq (mul_right_comm ..)

theorem negative_three_halves (hf : MemLp f 1 volume) :
    size (-3/2) f ≤ ENNReal.ofReal PlanarMultipliers.embed * eLpNorm f 1 volume := by
  have hp : 0 ≤ PlanarMultipliers.embed := ENNReal.toReal_nonneg
  rw [← ofReal_lpNorm hf,← ENNReal.ofReal_mul hp,
    ForcedStrip.Measurable.sublevel (hf.locallyIntegrable le_rfl) (mul_nonneg hp lpNorm_nonneg)]
  intro φ
  rw [show -(-3/2:ℝ) = 3/2 by ring]
  obtain ⟨hi,hb⟩ := Heat.holder (by simp : (⊤:ℝ≥0∞)⁻¹ + 1⁻¹ = 1)
    (PlanarMultipliers.test_second φ).bounded hf
  refine (norm_integral_le_of_norm_le hi (.of_forall fun _ => (norm_mul ..).le)).trans ?_
  exact (hb.trans (mul_le_mul_of_nonneg_right (PlanarMultipliers.test_sup φ) lpNorm_nonneg)).trans_eq
    (mul_right_comm ..)

end Curvature.Initial.HorizontalCalculus
