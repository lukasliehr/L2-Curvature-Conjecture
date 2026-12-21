import Curvature.Initial.FirstOrder.Line
import Curvature.Initial.FirstOrder.Pull

/-!
# Scalar control of ambient tensor lengths

For `st:fd067-1:graph-first-order`, differentiating the square
keeps the estimate valid at all zeros. The product derivative
costs four, so the scalar strip control is 8 times the intrinsic
covariant derivative length. The incoming estimate does not need
bulk integrability.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Initial.FirstOrder
open Parabolic.Graph (Field Plane Ambient Label Φ)
open Continuity (times box region dV area)
open Sharp.ScalarStrip (direction strip_six)

variable {ι : Type*} [Fintype ι] {b K : ℝ} {g : Field} {f dt : Label → ℝ}
    {T : ι → Ambient → ℝ} {u v : Ambient → ℝ}
    (h : GraphMeasures.Data b g f dt) (c : Components b g f T u v K)

private theorem unit (i : Fin 3) : ‖WithLp.toLp 2 (direction i)‖ = 1 := by
  fin_cases i <;> simp [direction,Sobolev.axis]

def control (v : Ambient → ℝ) (f : Label → ℝ) : Label → ℝ := (8:ℝ) • (v ∘ Φ f)

include h c

theorem scalar : Sharp.ScalarStrip.Data (box b) direction (u ∘ Φ f) (control v f) := by
  have hc := h.smooth_graph.continuousOn
  refine ⟨c.length.comp hc (maps b f),
    continuousOn_const.smul (c.derivative.comp hc (maps b f)),
    fun w hw => c.nonneg _ (maps b f hw),fun w hw => ?_,fun i => ?_⟩
  · exact mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (c.derivative_nonneg _ (maps b f hw))
  let U := fun x => u x ^ 2
  let W := U ∘ Φ f
  have hd := (pull_smooth h c.square).continuousOn_fderivWithin (Continuity.box_unique h.span)
    le_rfl
  refine ⟨fun w => fderivWithin ℝ W (box b) w (direction i),hd.clm_apply continuousOn_const,
    fun w hw => ?_⟩
  have hm := mem_interior_iff_mem_nhds.mp hw
  have hx := maps_interior h hw
  have hu : DifferentiableAt ℝ U (Φ f w) :=
    (c.square.contDiffAt (mem_interior_iff_mem_nhds.mp hx)).differentiableAt one_ne_zero
  have hf := (h.smooth_graph.contDiffAt hm).differentiableAt (by simp)
  simp only [fderivWithin_of_mem_nhds hm]
  refine ⟨⟨_,(hu.comp w hf).hasFDerivAt,rfl⟩,?_⟩
  have he : ‖fderiv ℝ (Φ f) w (direction i)‖ ≤ 4 := by
    rw [dy_eq hw]
    simpa only [unit,mul_one] using (GraphMeasures.DY b f w).le_of_opNorm_le
      (h.op_bound w (interior_subset hw)) (WithLp.toLp 2 (direction i))
  rw [show W = U ∘ Φ f from rfl, fderiv_comp w hu hf, ContinuousLinearMap.comp_apply,
    ← Real.norm_eq_abs]
  refine ((fderiv ℝ U _).le_opNorm _).trans ((mul_le_mul (c.compatibility _ hx) he
    (norm_nonneg _) ((norm_nonneg _).trans (c.compatibility _ hx))).trans_eq ?_)
  change 4 * u (Φ f w) * v (Φ f w) * 4 = 2 * u (Φ f w) * (8 * v (Φ f w))
  ring

omit c in
theorem control_bound {v : Ambient → ℝ} (hv : ContinuousOn v (region b f)) :
    eLpNorm (control v f) 2 (product b) ≤ 64 * eLpNorm v 2 (stripVolume b g f) := by
  rw [control,eLpNorm_const_smul,Real.enorm_of_nonneg (by norm_num : (0:ℝ) ≤ 8),
    ENNReal.ofReal_ofNat]
  exact (mul_le_mul_right (product_lower h hv (by norm_num : (1:ℝ≥0∞) ≤ 2)) 8).trans_eq
    (by rw [← mul_assoc]; norm_num)

theorem incoming :
    eLpNorm u 2 (stripVolume b g f) ≤
      3072 * (leaf g f u 2 (-2) + eLpNorm v 2 (stripVolume b g f)) := by
  have hl := bulk_line (scalar h c) h.span.le h.upper
  have hl' := leaf_lower h (left_mem_Icc.mpr h.span.le)
    (by norm_num : (1:ℝ≥0∞) ≤ 2) (fun y => u (Φ f (-2,y)))
  have he : eLpNorm (fun y => (u ∘ Φ f) (-2,y)) 2 volume ≤ 64 * leaf g f u 2 (-2) :=
    hl'.trans (mul_le_mul_left (by norm_num : (8:ℝ≥0∞) ≤ 64) _)
  refine (product_upper h c.length (by norm_num)).trans ((mul_le_mul_right
    (hl.trans (mul_le_mul_right (add_le_add he (control_bound h c.derivative)) 6)) 8).trans_eq ?_)
  rw [← mul_add,← mul_assoc,← mul_assoc]
  norm_num

theorem six :
    eLpNorm u 6 (stripVolume b g f) ≤ 2048 * energy b g f u v := by
  have hl := strip_six (by linarith [h.lower] : 1 ≤ b-(-2)) (scalar h c)
  have he : Sharp.ScalarStrip.measure (-2) b = product b := (product_eq b).symm
  rw [he] at hl
  have hh := (product_lower h c.length (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
    (mul_le_mul_left (by norm_num : (8:ℝ≥0∞) ≤ 256) _)
  refine (product_upper h c.length (by norm_num)).trans ((mul_le_mul_right
    (hl.trans (add_le_add hh (mul_le_mul_right (control_bound h c.derivative) 4))) 8).trans_eq ?_)
  unfold energy
  rw [mul_add,mul_add,← mul_assoc,← mul_assoc 4,← mul_assoc]
  norm_num

theorem four :
    eLpNorm u 4 (stripVolume b g f) ≤ 2048 * energy b g f u v :=
  four_of_two_six (c.length.aestronglyMeasurable h.closed_region.measurableSet)
    (le_self_add.trans (le_mul_of_one_le_left zero_le (by norm_num))) (six h c)

theorem zero_trace (hz : ∀ i y, T i (Φ f (-2,y)) = 0) :
    energy b g f u v ≤ 3073 * eLpNorm v 2 (stripVolume b g f) := by
  have he : (fun y => u (Φ f (-2,y))) = 0 := by
    funext y
    have hy := maps b f (show ((-2:ℝ),y) ∈ box b from ⟨left_mem_Icc.mpr h.span.le,trivial⟩)
    exact le_antisymm ((c.lower _ hy).trans (by simp [hz])) (c.nonneg _ hy)
  have hi := incoming h c
  rw [leaf,he,eLpNorm_zero,zero_add] at hi
  exact (add_le_add hi le_rfl).trans_eq (by ring)

end Curvature.Initial.FirstOrder
