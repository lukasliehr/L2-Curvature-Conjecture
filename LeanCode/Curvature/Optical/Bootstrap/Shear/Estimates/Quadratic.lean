import Curvature.Optical.Bootstrap.Shear.Estimates.Trace
import Curvature.Optical.Bootstrap.Resolvent.Optical.Fields
import Curvature.Optical.Bootstrap.Resolvent.Products

/-!
# Quadratic terms in weighted Codazzi

In `st:fd112-2:shear`, bound the three products before adding the
trace-gradient datum. Only the known error in the full tensor
gradient uses the metric insertion on the lapse derivative term.
-/

open Filter MeasureTheory
open scoped ENNReal ContDiff Topology InnerProductSpace Real
noncomputable section

namespace Curvature.Optical.Bootstrap.Shear

open Sharp (Cutoff slab)
open Sharp.Frame (ListSpace)
open Heat (Profiles)
open Resolvent (mixed mixed_mem mixed_add mixed_smul mixed_dn mixed_lapse_product
  lapseCost lapseCost_nonneg productCost productCost_nonneg dnCost dnCost_nonneg
  tau_energy chi_energy zeta_energy kappaBar_energy)

variable {C : Cutoff} {p : Profiles} {K₀ h η s : ℝ} (A : SmallFace C p K₀ h η s)

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 450000

def sourceCost (K₀ : ℝ) :=
  let B := Resolvent.fieldCost K₀
  1/2 * dnCost K₀ scale B + lapseCost K₀ * productCost Defect.contract B B +
    lapseCost K₀ * productCost scale B B

def traceCost (K₀ : ℝ) := ‖insertTrace‖ * dnCost K₀ scale (Resolvent.fieldCost K₀)

theorem sourceCost_nonneg (K₀ : ℝ) : 0 ≤ sourceCost K₀ :=
  add_nonneg (add_nonneg (mul_nonneg (by norm_num) (dnCost_nonneg _ _ _))
    (mul_nonneg (lapseCost_nonneg _) (productCost_nonneg _ _ _)))
    (mul_nonneg (lapseCost_nonneg _) (productCost_nonneg _ _ _))

theorem traceCost_nonneg (K₀ : ℝ) : 0 ≤ traceCost K₀ :=
  mul_nonneg (norm_nonneg _) (dnCost_nonneg _ _ _)

theorem tauDn_bound :
    mixed C s (tauDn A) ≤ ENNReal.ofReal (dnCost K₀ scale (Resolvent.fieldCost K₀) * η^2) :=
  mixed_dn A scale (tau_energy A)

theorem traceError_bound : mixed C s (traceError A) ≤ ENNReal.ofReal (traceCost K₀ * η^2) := by
  rw [traceCost,mul_assoc,ENNReal.ofReal_mul (norm_nonneg _)]
  exact (traceError_mixed A).trans (mul_le_mul_right (tauDn_bound A) _)

theorem traceError_mem : MemLp (traceError A) 2 (slab s) :=
  mixed_mem ((traceError_bound A).trans_lt ENNReal.ofReal_lt_top)

theorem source_bound : mixed C s (source A) ≤ ENNReal.ofReal (sourceCost K₀ * η^2) := by
  let f := fun z => Defect.contract (A.setting.list A.setting.χ z) (A.setting.list A.setting.zeta z)
  let g := fun z => scale (A.setting.list A.setting.kappaBar z) (A.setting.list (scalarField A.tau) z)
  have he : source A = (1/2 : ℝ) • tauDn A + A.setting.n • f + A.setting.n • g := rfl
  have hd := (mixed_smul C s (1/2) (tauDn A)).trans (mul_le_mul_right (tauDn_bound A) _)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2),← ENNReal.ofReal_mul (by norm_num),
    ← mul_assoc] at hd
  have hf := mixed_lapse_product A Defect.contract (chi_energy A) (zeta_energy A)
  have hg := mixed_lapse_product A scale (kappaBar_energy A) (tau_energy A)
  rw [he]
  refine (mixed_add C s _ _).trans ((add_le_add
    ((mixed_add C s _ _).trans (add_le_add hd hf)) hg).trans_eq ?_)
  have h₀ := dnCost_nonneg K₀ scale (Resolvent.fieldCost K₀)
  have h₁ := lapseCost_nonneg K₀
  have h₂ := productCost_nonneg Defect.contract (Resolvent.fieldCost K₀) (Resolvent.fieldCost K₀)
  have h₃ := productCost_nonneg scale (Resolvent.fieldCost K₀) (Resolvent.fieldCost K₀)
  dsimp only [sourceCost]
  rw [add_mul,add_mul,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]

end Curvature.Optical.Bootstrap.Shear
