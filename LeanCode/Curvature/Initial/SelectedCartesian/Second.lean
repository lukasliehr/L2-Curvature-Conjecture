import Curvature.Initial.SelectedCartesian.First
import Curvature.Initial.CubeVolume
import Curvature.WaveAtlas.Spatial

/-!
# Ordered second partials and the full Cartesian H² norm

The integer norm counts mixed partials once. The classical second
gradient contains every needed direction with the ordered slots.
Only the field value uses the support in the ball of radius 3/2.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedCartesian
open Annulus (CutoffInput Parameters)
open Extension.Classical (Choices Setup)
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Γ grad form field)
open Sobolev (classicalGradient Gradient axis)
open PacketInput (H2real)
open DiagonalCaps (H1real)
open ForcedStrip (Low)
open Continuity (frame length dV)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open Weighted (unweightedNorm)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : Ambient → E} {a b d : ℝ≥0∞}

omit [FiniteDimensional ℝ E] in
theorem order_zero (f : Ambient → E) :
    unweightedNorm ⊤ 0 f ≤ eLpNorm f 2 volume := by
  apply Weighted.le_of_sq_eNorm
  rw [Weighted.unweightedNorm_sq,Weighted.unweightedSq,Weighted.vol_top,
    Finset.sum_eq_single (Weighted.zeroIndex 0)]
  · rw [Weighted.zeroIndex_val,Weighted.derivative_zero]
  · exact fun i _ h => False.elim (h (Weighted.jetIndex_zero i))
  simp

theorem order_two (hf : ContDiff ℝ ∞ f) :
    unweightedNorm ⊤ 2 f ≤ eLpNorm f 2 volume + (eLpNorm (classicalGradient f) 2 volume +
      eLpNorm (classicalGradient (classicalGradient f)) 2 volume) := by
  have hh := WaveAtlas.Spatial.value (U := ⊤) hf.contDiffOn 1
  have he := WaveAtlas.Spatial.value (U := ⊤) (Cap.gradient_smooth hf).contDiffOn 0
  rw [Weighted.vol_top] at hh he
  exact hh.trans (add_le_add le_rfl (he.trans (add_le_add le_rfl (order_zero _))))

theorem h2 (hf : ContDiff ℝ ∞ f) (ha : eLpNorm f 2 volume ≤ a)
    (hb : eLpNorm (classicalGradient f) 2 volume ≤ b)
    (hd : eLpNorm (classicalGradient (classicalGradient f)) 2 volume ≤ d) :
    H2real f ≤ 4 * (a + (b + d)) := by
  have hu := (order_two hf).trans (add_le_add ha (add_le_add hb hd))
  rcases eq_or_ne (a + (b + d)) ⊤ with ht|ht
  · rw [ht,ENNReal.mul_top (by norm_num)]
    exact le_top
  exact (AuxiliaryMetric.fourier hf (hu.trans_lt (lt_top_iff_ne_top.mpr ht))).trans
    (mul_le_mul_right hu _)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem supported_bound {A : ℝ} (hb : ∀ x, ‖f x‖ ≤ A)
    (hs : ∀ x, 3/2 ≤ ‖x‖ → f x = 0) :
    eLpNorm f 2 volume ≤ 8 * ENNReal.ofReal A := by
  have he : f = (openCube 0 2).indicator f := by
    funext x
    by_cases hx : x ∈ openCube 0 2
    · exact (indicator_of_mem hx f).symm
    rw [indicator_of_notMem hx]
    apply hs
    by_contra! hi
    apply hx
    intro i
    have hh := (PiLp.norm_apply_le x i).trans hi.le
    rw [Real.norm_eq_abs,abs_le] at hh
    simp only [PiLp.zero_apply]
    constructor <;> linarith
  conv_lhs => rw [he,eLpNorm_indicator_eq_eLpNorm_restrict (openCube_open _ _).measurableSet]
  refine (eLpNorm_le_of_ae_bound (.of_forall hb)).trans_eq ?_
  rw [Measure.restrict_apply_univ,cube_volume _ (by norm_num),
    show ENNReal.ofReal ((2*2)^3) = (8:ℝ≥0∞)^2 by norm_num, ENNReal.toReal_ofNat,
    ← ENNReal.rpow_two,ENNReal.rpow_rpow_inv two_ne_zero]

end Curvature.Initial.SelectedCartesian
