import Curvature.Initial.PhysicalVelocity.Sections
import Curvature.Initial.PhysicalVelocity.First

/-!
# Scalar velocity bounds for fixed multiplier constants

For `st:physical-metric:word-transfer:estimate`, the main derivative
uses the input λf. The other derivative uses the weighted kernel,
which includes the common size factor in its L³ cost.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.PhysicalVelocity
open Angular (Space)
open Parabolic.Graph (Field)
open Inversion (Seed Sign Dstar p)
open Differentiate (T leading partialX)
open FIO.Coercivity (AnnularBound)
open Sobolev (S₃ S₃_pos)

def cost (A C : ℝ) := diskCost * C * A
def partCost (A C : ℝ) := cost A C * (1 + 8 * S₃)
def constant (A C : ℝ) := 1 + cost A C + 3 * partCost A C

variable {g h : Field} {u : Seed} {σ : Sign} {A C : ℝ} (D : Input g h u)
    (H : Multipliers g h u σ C) (hM : AnnularBound (p u σ) one A) (ha : 0 ≤ A) (hc : 0 ≤ C)

include ha hc

theorem cost_nonneg : 0 ≤ cost A C := by
  have := diskCost_pos
  unfold cost
  positivity

theorem partCost_nonneg : 0 ≤ partCost A C :=
  mul_nonneg (cost_nonneg ha hc) (by have := S₃_pos; positivity)

theorem one_le : 1 ≤ constant A C := by
  unfold constant
  linarith [cost_nonneg ha hc,partCost_nonneg ha hc]

include D H hM

theorem value_estimate (f : Dstar) :
    eLpNorm (T (p u σ) (correction g h u σ) f.val) 2 volume ≤
      ENNReal.ofReal (cost A C * d g h * ‖f.val‖) := by
  have hv := (Inversion.p_smooth D.data σ).continuous.measurable
  have hh := disk_estimate (scalar_bound hM ha hv f)
    (mul_nonneg ha (norm_nonneg _)) (mul_nonneg hc (d_nonneg _ _))
    (D.correction_smooth σ).continuous.measurable H.value
  rw [output_eq] at hh
  exact hh.trans_eq (congrArg ENNReal.ofReal (by unfold cost; ring))

theorem main_estimate (f : Dstar) (i : I) :
    eLpNorm (T (p u σ) (leading (p u σ) (correction g h u σ) i)
      (Inversion.radius f).val) 2 volume ≤
      ENNReal.ofReal (cost A C * d g h * ‖(Inversion.radius f).val‖) := by
  have hp := Inversion.p_smooth D.data σ
  have hb := Differentiate.leading_smooth hp (D.correction_smooth σ) i
  have hh := disk_estimate (scalar_bound hM ha hp.continuous.measurable (Inversion.radius f))
    (mul_nonneg ha (norm_nonneg _)) (mul_nonneg hc (d_nonneg _ _)) hb.continuous.measurable (H.main i)
  rw [output_eq] at hh
  exact hh.trans_eq (congrArg ENNReal.ofReal (by unfold cost; ring))

theorem lower_estimate (f : Dstar) (i : I) :
    eLpNorm (T (p u σ) (partialX i (correction g h u σ)) f.val) 2 volume ≤
      ENNReal.ofReal (cost A C * (8*S₃) * d g h * ‖(Inversion.radius f).val‖) := by
  have hs := S₃_pos
  have hd := d_nonneg g h
  have hh := disk_estimate (weighted_bound (D := D) (hM := hM) (ha := ha) f)
    (by positivity) hc (D.divided_measurable σ i) (H.lower i)
  rw [D.output_partial] at hh
  exact hh.trans_eq (congrArg ENNReal.ofReal (by unfold cost; ring))

theorem partial_estimate (f : Dstar) (i : I) :
    eLpNorm (spatialPartial (T (p u σ) (correction g h u σ) f.val) i) 2 volume ≤
      ENNReal.ofReal (partCost A C * d g h * ‖(Inversion.radius f).val‖) := by
  let L := leading (p u σ) (correction g h u σ) i
  let U := T (p u σ) L (Inversion.radius f).val
  let V := T (p u σ) (partialX i (correction g h u σ)) f.val
  have hp := Inversion.p_smooth D.data σ
  have hb := D.correction_smooth σ
  have hu : Continuous U := (Inversion.integral_smooth hp
    (Differentiate.leading_smooth hp hb i) (Inversion.radius f)).continuous
  have hv : Continuous V :=
    (Inversion.integral_smooth hp (Differentiate.partial_smooth hb i) f).continuous
  have he : spatialPartial (T (p u σ) (correction g h u σ) f.val) i =
      (fun x => Complex.I * U x) + V := by
    have hr : Differentiate.radial f.val =ᵐ[volume] (Inversion.radius f).val := by
      filter_upwards [Inversion.radius_ae f] with ξ hξ
      rw [Differentiate.radial,hξ,Complex.real_smul]
    funext x
    rw [spatialPartial,Differentiate.derivative hp hb (Lp.memLp f.val) (Inversion.bounded f),
      Differentiate.congr _ _ hr]
    rfl
  have hU : eLpNorm (fun x => Complex.I * U x) 2 volume = eLpNorm U 2 volume :=
    eLpNorm_congr_norm_ae (.of_forall fun x => by rw [norm_mul,Complex.norm_I,one_mul])
  rw [he]
  refine (eLpNorm_add_le (continuous_const.mul hu).aestronglyMeasurable
    hv.aestronglyMeasurable (by norm_num)).trans ?_
  change eLpNorm (fun x => Complex.I * U x) 2 volume + eLpNorm V 2 volume ≤ _
  rw [hU]
  refine (add_le_add (main_estimate D H hM ha hc f i)
    (lower_estimate D H hM ha hc f i)).trans_eq ?_
  have hs := S₃_pos
  have hd := d_nonneg g h
  have ht := cost_nonneg ha hc
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact congrArg ENNReal.ofReal (by unfold partCost; ring)

end Curvature.Initial.PhysicalVelocity
