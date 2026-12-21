import Curvature.Initial.ForcedStrip.Trace.Time
import Curvature.Initial.ForcedStrip.Norms.Fourier

/-!
# Splitting the Fourier trace pairing

In `st:fe062-2:graph-trace`, orders two and one half add
to twice five quarters. Compute the pairing on the same
frequency representatives, then use the real differential of
the squared Hilbert norm along the path.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology Real ContDiff
noncomputable section

namespace Curvature.Initial.ForcedStrip.Trace

open Parabolic
open Sobolev (Hs weight weight_pos)
open PlanarHeat (I measure l2 mem)
open Norms (Horizontal)
attribute [local instance 50] InnerProductSpace.complexToReal
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 420000

abbrev Strong := Horizontal 3

def includeOrder {s : ℝ} (hs : s ≤ 3) : Strong →L[ℝ] Horizontal s :=
  (Hs.lower hs).restrictScalars ℝ

def middle := includeOrder (by norm_num : (5:ℝ)/4 ≤ 3)
def high := includeOrder (by norm_num : (2:ℝ) ≤ 3)
def low := includeOrder (by norm_num : (1:ℝ)/2 ≤ 3)
def base := includeOrder (by norm_num : (0:ℝ) ≤ 3)

theorem split (x y : Strong) :
    ⟪middle x,middle y⟫_ℝ ≤ ‖high x‖ * ‖low y‖ := by
  have he : ⟪middle x,middle y⟫_ℂ = ⟪(high x).stored,(low y).stored⟫_ℂ := by
    change ⟪(middle x).stored,(middle y).stored⟫_ℂ = _
    rw [L2.inner_def,L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Hs.lower_stored (by norm_num : (5:ℝ)/4 ≤ 3) x,
      Hs.lower_stored (by norm_num : (5:ℝ)/4 ≤ 3) y,
      Hs.lower_stored (by norm_num : (2:ℝ) ≤ 3) x,
      Hs.lower_stored (by norm_num : (1:ℝ)/2 ≤ 3) y] with ξ h₁ h₂ h₃ h₄
    change ⟪(Hs.lower (by norm_num : (5:ℝ)/4 ≤ 3) x).stored ξ,
      (Hs.lower (by norm_num : (5:ℝ)/4 ≤ 3) y).stored ξ⟫_ℂ =
      ⟪(Hs.lower (by norm_num : (2:ℝ) ≤ 3) x).stored ξ,
      (Hs.lower (by norm_num : (1:ℝ)/2 ≤ 3) y).stored ξ⟫_ℂ
    rw [h₁,h₂,h₃,h₄]
    simp only [← Complex.coe_smul,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,← Real.rpow_add (weight_pos ξ)]
    norm_num
  rw [real_inner_eq_re_inner ℂ,he]
  exact re_inner_le_norm _ _

theorem base_le (x : Strong) : ‖base x‖ ≤ ‖low x‖ := by
  have h := Hs.norm_lower_le (by norm_num : (0:ℝ) ≤ 1/2)
    (Hs.lower (by norm_num : (1:ℝ)/2 ≤ 3) x)
  rw [Hs.lower_trans] at h
  exact h

variable {p v : ℝ → Strong}
    (hp : ContinuousOn p (I 2)) (hv : ContinuousOn v (I 2))
    (hd : ∀ s ∈ I 2, HasDerivWithinAt p (v s) (I 2) s) (hz : p (-2) = 0)
include hp hv hd hz

theorem at_time {s : ℝ} (hs : s ∈ I 2) :
    ‖middle (p s)‖^2 ≤ 2 * l2 2 (high ∘ p) * l2 2 (low ∘ v) := by
  have hc := middle.continuous.comp_continuousOn hp
  have he := middle.continuous.comp_continuousOn hv
  refine increment (u := fun t => ‖middle (p t)‖^2)
    (d := fun t => 2 * ⟪middle (p t),middle (v t)⟫_ℝ)
    hs (hc.norm.pow 2) (continuousOn_const.mul (hc.inner he)) ?_ ?_
    (high.continuous.comp_continuousOn hp) (low.continuous.comp_continuousOn hv) ?_
  · exact fun t ht => (middle.hasFDerivAt.comp_hasDerivWithinAt t (hd t ht)).norm_sq
  · simp [hz]
  · exact fun _ _ => mul_le_mul_of_nonneg_left (split _ _) (by norm_num)

theorem trace_bound :
    (⨆ s : I 2, ‖middle (p s)‖^2) ≤ 2 * l2 2 (high ∘ p) * l2 2 (low ∘ v) := by
  haveI : Nonempty (I 2) := ⟨⟨0,by norm_num [I]⟩⟩
  exact ciSup_le fun s => at_time hp hv hd hz s.property

theorem second_bound :
    l2 2 (base ∘ p) ≤ 2 * √2 * l2 2 (low ∘ v) := by
  have h := primitive (base.continuous.comp_continuousOn hp)
    (base.continuous.comp_continuousOn hv)
    (fun s hs => base.hasFDerivAt.comp_hasDerivWithinAt s (hd s hs))
    (by simp [hz])
  exact h.trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (mem (low.continuous.comp_continuousOn hv)).2.ne
      (eLpNorm_mono fun s => base_le (v s))) (by positivity))

end Curvature.Initial.ForcedStrip.Trace
