import Curvature.Initial.Annulus.Auxiliary.Scale
import Curvature.Measure.Mollifier.Weak

/-!
# Cartesian derivative bounds across the transition shell

For Lemma 46.3(4) (`st:initial-defects:aux`), a single term is
bounded by twice the weighted physical term plus a constant
times the indicator of the fixed unit ball.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Annulus.Auxiliary.Cartesian

open Parabolic.Graph (Field Ambient)
open Parabolic.Graph.Coefficient (directional_smooth directional_post)
open Sobolev (directional coordinateDirections)
open Weighted (JetIndex degree)
open Extension.Classical (Sym Matrix3 classicalPartial)
open Extension.Classical.Interior.Holder (asMatrix)

def gate : Ambient → ℝ := (closedBall (0:Ambient) 1).indicator (fun _ => 1)

theorem gate_mem : MemLp gate 2 volume :=
  memLp_indicator_const _ measurableSet_closedBall _ (.inr (measure_closedBall_lt_top).ne)

def volumeCost := (eLpNorm gate 2 volume).toReal

theorem volumeCost_pos : 0 ≤ volumeCost := ENNReal.toReal_nonneg

theorem gate_nonneg (x : Ambient) : 0 ≤ gate x :=
  indicator_nonneg (fun _ _ => zero_le_one) _

variable {a t : ℝ} {u : Field} {v : Ambient → Sym}

theorem weight_lower (ht : -1 ≤ t) {x : Ambient} (hx : ‖x‖ < 3/4) :
    1 ≤ 2 * (1 + ‖x‖)^t := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (norm_nonneg _)) ht)
      (by norm_num : (0:ℝ) ≤ 2))
  rw [Real.rpow_neg_one,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  linarith

theorem majorant (hv : Continuous v) (ha : 0 ≤ a)
    (hb : ∀ x, ‖u x‖ ≤ 2 * ‖v x‖ + a * gate x) :
    eLpNorm u 2 volume ≤ ENNReal.ofReal 2 * eLpNorm v 2 volume + ENNReal.ofReal (a * volumeCost) := by
  let f := fun x => ‖v x‖
  have hf : Continuous f := hv.norm
  have hm := (hf.const_smul (2:ℝ)).aestronglyMeasurable (μ := volume)
  have hn := gate_mem.1.const_smul a
  refine (eLpNorm_mono (g := (2:ℝ) • f + a • gate) (fun x => ?_)).trans
    ((eLpNorm_add_le hm hn (by norm_num)).trans_eq ?_)
  · change ‖u x‖ ≤ ‖2 * ‖v x‖ + a * gate x‖
    exact (hb x).trans (Real.le_norm_self _)
  · rw [eLpNorm_const_smul,eLpNorm_const_smul,eLpNorm_norm,Real.enorm_of_nonneg ha,
      Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      ENNReal.ofReal_mul ha,volumeCost,ENNReal.ofReal_toReal gate_mem.2.ne]

private theorem vanish (l : List Ambient) : directional l (fun _ : Ambient => (0 : Matrix3)) = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    funext x
    rw [directional,ih]
    simp

theorem term (hv : ContDiff ℝ ∞ v) (ha : 0 ≤ a) (ht : -1 ≤ t)
    (hs : EqOn u (asMatrix ∘ v) {x | ‖x‖ < 3/4})
    (ho : EqOn u (fun _ => 0) {x | 1 < ‖x‖})
    (hb : cNorm shell 3 u ≤ ENNReal.ofReal a) (α : JetIndex 3) :
    eLpNorm (classicalPartial α.val u) 2 volume ≤
      ENNReal.ofReal 2 * eLpNorm (fun x => (1 + ‖x‖)^t • classicalPartial α.val v x) 2 volume +
      ENNReal.ofReal (a * volumeCost) := by
  have hc : Continuous (fun x => (1 + ‖x‖)^t • classicalPartial α.val v x) :=
    (Extension.Classical.p_continuous.rpow_const (fun x => Or.inl (Extension.Classical.p_pos x).ne')).smul
      (directional_smooth hv _).continuous
  refine majorant hc ha fun x => ?_
  have hnn := mul_nonneg ha (gate_nonneg x)
  rcases lt_or_ge ‖x‖ (3/4) with hx|hx
  · have he := hs.eventuallyEq_of_mem ((isOpen_lt continuous_norm continuous_const).mem_nhds hx)
    refine le_trans ?_ (le_add_of_nonneg_right hnn)
    have hh : ‖classicalPartial α.val u x‖ = ‖classicalPartial α.val v x‖ := by
      refine (congrArg norm (Sobolev.directional_congr he
        (coordinateDirections α.val)).eq_of_nhds).trans ?_
      exact (congrArg (fun z : Matrix3 => ‖z‖) (congrFun
        (directional_post asMatrix hv (coordinateDirections α.val)) x)).trans (matrix_norm _)
    rw [hh,norm_smul,Real.norm_of_nonneg (by positivity),← mul_assoc]
    exact le_mul_of_one_le_left (norm_nonneg _) (weight_lower ht hx)
  rcases le_or_gt ‖x‖ 1 with hy|hy
  · rw [gate,indicator_of_mem (mem_closedBall_zero_iff.mpr hy),mul_one]
    exact (partial_le hb ha α (show x ∈ shell from ⟨hx,hy⟩)).trans
      (le_add_of_nonneg_left (by positivity))
  · have he := ho.eventuallyEq_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hy)
    rw [classicalPartial,(Sobolev.directional_congr he _).eq_of_nhds,vanish,Pi.zero_apply,norm_zero]
    exact add_nonneg (by positivity) hnn

end Curvature.Initial.Annulus.Auxiliary.Cartesian
