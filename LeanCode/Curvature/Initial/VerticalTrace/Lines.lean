import Curvature.Initial.Bounds.Graphs
import Curvature.Initial.Continuity.Image
import Curvature.Initial.FirstOrder.Metric.Array
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral

/-!
# The product inequality on vertical lines

For `st:fd089-2:traces`, apply the two-sided line argument of the
graph trace theorem directly to the given compactly supported C¹
representative. Integrating both sides of the height avoids a loss
of two. The coordinates may reverse orientation.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.Bounds
open Angular (Sphere Space)
open Parabolic.Graph (Field Plane point pointMap)
open Sobolev (classicalGradient Gradient)
open Inversion (Seed)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false

variable {g : Field} {u : Seed} {w : Sphere}

namespace Coordinates
variable (c : Coordinates u w)

def fibre (y : Plane) (t : ℝ) := EntireGraph.base c.Q y + t • w.val

theorem vertical_eq (y : Plane) (t : ℝ) :
    c.fibre y t = euclideanOperator c.Q (point y t) := by
  change _ = EntireGraph.F c.Q (fun _ => t) y
  rw [EntireGraph.graph_eq,c.vertical]
  rfl

theorem vertical_chart (s : ℝ) (y : Plane) : c.fibre y (c.slice s y) = c.chart (s,y) := by
  rw [c.graph,EntireGraph.graph_eq,c.vertical]
  rfl

theorem vertical_volume :
    MeasurePreserving (Function.uncurry c.fibre) (volume.prod volume) volume := by
  have he : Function.uncurry c.fibre = (Local.iso c.orthogonal) ∘ pointMap :=
    funext fun _ => c.vertical_eq _ _
  rw [he]
  exact (Local.iso c.orthogonal).measurePreserving.comp Continuity.volume_point

theorem vertical_isometry (y : Plane) : Isometry (c.fibre y) := by
  apply Isometry.of_dist_eq
  intro t r
  rw [dist_eq_norm,fibre,fibre,add_sub_add_left_eq_sub,← sub_smul,
    norm_smul,norm_eq_of_mem_sphere,mul_one,dist_eq_norm]

end Coordinates

namespace VerticalTrace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Space → E}

def integrand (F : Space → E) (x : Space) := ‖F x‖ * ‖classicalGradient F x‖

theorem integrand_continuous (hf : ContDiff ℝ 1 F) : Continuous (integrand F) :=
  hf.continuous.norm.mul (Sobolev.classicalGradient_continuous hf).norm

theorem integrand_compact (hk : HasCompactSupport F) : HasCompactSupport (integrand F) :=
  hk.norm.mul_right

theorem line_derivative (c : Coordinates u w) (hf : ContDiff ℝ 1 F) (y : Plane) (t : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun z => ‖F (c.fibre y z)‖^2) d t ∧
      |d| ≤ 2 * integrand F (c.fibre y t) := by
  have h : HasDerivAt (c.fibre y) w.val t := by
    simpa only [one_smul] using!
      (((hasDerivAt_id' t).smul_const w.val).const_add (EntireGraph.base c.Q y))
  have hd := (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t h
  refine ⟨_,hd.norm_sq,?_⟩
  have hw : ‖fderiv ℝ F (c.fibre y t) w.val‖ ≤ ‖classicalGradient F (c.fibre y t)‖ :=
    ((fderiv ℝ F (c.fibre y t)).le_opNorm w.val).trans (by
      rw [norm_eq_of_mem_sphere,mul_one]
      exact FirstOrder.Metric.op_le_gradient F _)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left hw (norm_nonneg _))) (by norm_num)

theorem line (c : Coordinates u w) (hf : ContDiff ℝ 1 F) (hk : HasCompactSupport F)
    (y : Plane) (t : ℝ) :
    ‖F (c.fibre y t)‖^2 ≤ ∫ z, integrand F (c.fibre y z) := by
  let G := fun z => ‖F (c.fibre y z)‖ ^ 2
  let H := integrand F ∘ c.fibre y
  have hi := c.vertical_isometry y
  have hc : Continuous G := (hf.continuous.comp hi.continuous).norm.pow _
  have hs : HasCompactSupport G := (hk.comp_isClosedEmbedding hi.isClosedEmbedding).comp_left
    (g := fun z => ‖z‖^2) (by simp)
  have hh : Integrable H := ((integrand_continuous hf).comp hi.continuous).integrable_of_hasCompactSupport
    ((integrand_compact hk).comp_isClosedEmbedding hi.isClosedEmbedding)
  have hb {a b : ℝ} (hab : a ≤ b) : |G b - G a| ≤ ∫ z in a..b, 2 * H z := by
    rw [← Real.norm_eq_abs]
    refine norm_sub_le_integral_of_norm_deriv_le_of_le hab hc.continuousOn
      (fun x _ => (line_derivative c hf y x).choose_spec.1.differentiableAt.differentiableWithinAt)
      (.of_forall fun x _ => ?_) (hh.const_mul _).intervalIntegrable
    rw [show deriv G x = _ from (line_derivative c hf y x).choose_spec.1.deriv,Real.norm_eq_abs]
    exact (line_derivative c hf y x).choose_spec.2
  obtain ⟨l,hl⟩ := hs.bddBelow
  obtain ⟨r,hr⟩ := hs.bddAbove
  let a := min t l - 1
  let b := max t r + 1
  have ha : a ≤ t := by unfold a; linarith [min_le_left t l]
  have hb' : t ≤ b := by unfold b; linarith [le_max_left t r]
  have h₁ := hb ha
  have h₂ := hb hb'
  rw [image_eq_zero_of_notMem_tsupport (show a ∉ tsupport G from fun h =>
    (show a < l by unfold a; linarith [min_le_right t l]).not_ge (hl h))] at h₁
  rw [image_eq_zero_of_notMem_tsupport (show b ∉ tsupport G from fun h =>
    (show r < b by unfold b; linarith [le_max_right t r]).not_ge (hr h))] at h₂
  have h₃ : (∫ z in a..t, 2 * H z) + (∫ z in t..b, 2 * H z) ≤ 2 * ∫ z, H z := by

    rw [intervalIntegral.integral_add_adjacent_intervals (hh.const_mul 2).intervalIntegrable
      (hh.const_mul 2).intervalIntegrable,
      intervalIntegral.integral_of_le (ha.trans hb'),← integral_const_mul]
    exact setIntegral_le_integral (hh.const_mul 2)
      (.of_forall fun _ => by unfold H integrand; dsimp; positivity)
  change G t ≤ ∫ z, H z
  linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1,h₃]

end VerticalTrace
end Curvature.Initial.Bounds
