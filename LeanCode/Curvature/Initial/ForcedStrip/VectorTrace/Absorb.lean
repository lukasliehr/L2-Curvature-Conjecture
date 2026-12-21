import Curvature.Initial.ForcedStrip.VectorTrace.Majorant

/-!
# Absorption on the graph

Proposition 49.20 (`st:initial-angular:vector-trace-prop`).
Use the same threshold for all directions and all the fields.
The quantity D has already been proved finite. The calculation
allows K to vanish.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Initial.ForcedStrip.VectorTrace
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)
open Norms (stripLp horizontal)
open Phase (coordinate)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

def threshold (CL : ℝ) :=
  min (2 * CL)⁻¹ (2 * totalCost CL (majorantCost CL))⁻¹

def estimateCost (CL : ℝ) :=
  2 * recoveryCost CL (majorantCost CL) +
    (1 + 3 * cost CL) * totalCost CL (majorantCost CL)

def constant (CL : ℝ) := 1 + 2 * estimateCost CL

theorem costs {CL : ℝ} (hc : 1 ≤ CL) :
    0 < totalCost CL (majorantCost CL) ∧
    0 < recoveryCost CL (majorantCost CL) ∧ 0 < cost CL := by
  have hl := zero_lt_one.trans_le hc
  have ht := zero_lt_one.trans_le (timeCost_one hc)
  have hj := majorantCost_pos hc
  unfold totalCost recoveryCost highCost planarCost cost
  exact ⟨by positivity,by positivity,by positivity⟩

theorem estimateCost_pos {CL : ℝ} (hc : 1 ≤ CL) : 0 < estimateCost CL := by
  obtain ⟨ht,hr,hc'⟩ := costs hc
  unfold estimateCost
  positivity

theorem constants {CL : ℝ} (hc : 1 ≤ CL) :
    threshold CL ∈ Ioc (0:ℝ) (2*CL)⁻¹ ∧ 1 ≤ constant CL := by
  have hl := zero_lt_one.trans_le hc
  have ht := (costs hc).1
  have he := estimateCost_pos hc
  exact ⟨⟨by unfold threshold; positivity,min_le_left ..⟩,le_add_of_nonneg_right (by positivity)⟩

private theorem absorb {k m d : ℝ≥0∞} {ε C : ℝ}
    (hd : d < ⊤) (hk : k < ⊤) (hc : 0 < C) (hε : 0 ≤ ε)
    (hs : ε ≤ (2 * C)⁻¹) (he : d = k + ENNReal.ofReal ε * m)
    (hm : m ≤ ENNReal.ofReal C * d) : d ≤ 2 * k := by
  have hh : d ≤ k + ENNReal.ofReal (1/2) * d := by
    conv_lhs => rw [he]
    refine add_le_add le_rfl ((mul_le_mul_right hm _).trans ?_)
    rw [← mul_assoc,← ENNReal.ofReal_mul hε]
    rw [← one_div,le_div_iff₀ (by positivity)] at hs
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (by linarith)) _
  have hx : k + ENNReal.ofReal (1/2) * d ≠ ⊤ := by finiteness
  have ht := ENNReal.toReal_mono hx hh
  rw [ENNReal.toReal_add hk.ne (by finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num)] at ht
  rw [← ENNReal.toReal_le_toReal hd.ne (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_ofNat]
  linarith

variable {τ : Types} {CL ε : ℝ} {F : Phase} {g k : Field} {w : Sphere}
    {V : Ambient → Ambient} {T : Ambient → AmbientTensor 0 2}
    {B : Ambient → AmbientTensor 1 1} {c : Ambient}

namespace Fields

variable (h : Fields F g w V T B c ε) (H : Datum τ CL ε g k F)
include h H

theorem controls (hsmall : CL*ε ≤ 1/2) :
    M F w V c ≤ ENNReal.ofReal (totalCost CL (majorantCost CL)) * D F g w V T B c ε :=
  h.total_bound H hsmall (majorantCost_pos H.ambient.constant).le
    (h.majorant_continuous H) (h.majorant_estimate H hsmall)

theorem before_absorption (hsmall : CL*ε ≤ 1/2) :
    resultSize F g w V T c ≤ ENNReal.ofReal (estimateCost CL) * D F g w V T B c ε := by
  obtain ⟨ht,hr,hc⟩ := costs H.ambient.constant
  have hm := h.controls H hsmall
  have hh : horizontal F w 2 2 (coordinate (V - fun _ => c)) +
      horizontal F w ⊤ (5/4) (coordinate (V - fun _ => c)) ≤
      ENNReal.ofReal (totalCost CL (majorantCost CL)) * D F g w V T B c ε :=
    (add_le_add le_rfl h.horizontal_top).trans hm
  obtain ⟨h₁,h₂⟩ := h.second_bounds H hsmall
  rw [resultSize,add_assoc _ (horizontal ..) (horizontal ..)]
  refine (add_le_add (add_le_add (add_le_add h₁ h₂) hh)
    ((h.strip_value H).trans (mul_le_mul_right (mul_le_mul_right hm _) _))).trans_eq ?_
  rw [estimateCost,ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + 3 * cost CL),
    ENNReal.ofReal_add zero_le_one (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
  norm_num
  ring

theorem estimate (hs : ε ≤ threshold CL) :
    resultSize F g w V T c ≤ ENNReal.ofReal (constant CL) * K F g w V T B c ε := by
  have hl := zero_lt_one.trans_le H.ambient.constant
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hs
  have hsmall : CL*ε ≤ 1/2 := by
    rw [← one_div,le_div_iff₀ (by positivity)] at h₁
    linarith
  have hd := absorb h.finite_D h.finite (costs H.ambient.constant).1 H.ambient.positive.le
    h₂ rfl (h.controls H hsmall)
  refine (h.before_absorption H hsmall).trans ((mul_le_mul_right hd _).trans ?_)
  rw [← mul_assoc,mul_comm (ENNReal.ofReal _),show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)) _

end Fields
end Curvature.Initial.ForcedStrip.VectorTrace
