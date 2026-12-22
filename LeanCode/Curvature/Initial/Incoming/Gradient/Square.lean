import Curvature.Initial.Incoming.Vector
import Curvature.Initial.Planar.Fourth

/-!
# The derivative of the squared lapse gradient

Use metric compatibility before taking absolute values. The test
vectors are the two graph tangent directions, and have metric
length at most two under the slope and ellipticity assumptions.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Incoming
open Parabolic.Graph (Field Label Ambient Plane Φ)
open Continuity (times box region dV bulk leafSup gradLength thetaLength tangentLength
  tensorLength derivativeLength)
open SpatialBounds (vLength DqLength DvLength D2aLength thetaSize v)
open Local (rotate)
open RicciCoordinates (Mat grad field)
open Sobolev (axis)
open ForcedStrip.Norms (size)
set_option maxHeartbeats 500000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open GraphExtension (plus U)
open Parabolic.Graph (slope X)
open RicciCoordinates (form)
open Continuity (length frame derivative)
open Propagation (gradient gradientSize tangentSize project)
open FirstOrder.Tensor (test_sq form_sq)

theorem pairing_bound {G : Mat 3} (hG : G.PosDef) (L : Ambient →L[ℝ] Ambient)
    {Y : Ambient} (hY : form G Y Y ≤ 4) (W : Ambient) :
    |form G W (L Y)| ≤ length G W * (2 * √(∑ i, length G (L (frame G i)) ^ 2)) := by
  apply le_of_sq_le_sq _ (by unfold length; positivity)
  have he (v : Ambient) : length G v ^ 2 = form G v v := by
    rw [length,Real.sq_sqrt]
    by_cases hz : v = 0
    · simp [hz]
    exact (Parabolic.Graph.form_positive hG hz).le
  have hi (i : Fin 3) : form G W (L (frame G i)) ^ 2 ≤
      length G W ^ 2 * length G (L (frame G i)) ^ 2 := by
    have hh := test_sq hG (L (frame G i)) (form G W).toLinearMap
    rw [he,mul_comm]
    have hu : ∑ j, form G W (frame G j)^2 = form G W W := by
      refine Eq.trans ?_ (form_sq hG W)
      exact Finset.sum_congr rfl fun _ _ =>
        congrArg (· ^ 2) (RicciCoordinates.form_symm (Matrix.isHermitian_iff_isSymm.mp hG.isHermitian) ..)
    rw [he,← hu]
    exact hh
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  refine (test_sq hG Y ((form G W).comp L).toLinearMap).trans ?_
  refine (mul_le_mul hY (Finset.sum_le_sum fun i _ => hi i)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)).trans_eq ?_
  rw [← Finset.mul_sum]
  ring

variable {b c : ℝ} {g k : Field} {f dt : Label → ℝ}
    (m : GraphMeasures.Data b g f dt)
    (h : GraphExtension.Chart g k b c (plus f))

def squareGradient (c : ℝ) (g : Field) (F : Label → ℝ) (x : Ambient) :=
  field g x (Propagation.gradient c g F x) (Propagation.gradient c g F x)

include h

theorem squareGradient_smooth :
    ContDiffOn ℝ (∞:ℕ∞ω) (squareGradient c g (plus f)) (U c (plus f)) :=
  (h.smooth_form.clm_apply (Propagation.grad_smooth h)).clm_apply (Propagation.grad_smooth h)

theorem squareGradient_eq (x : Ambient) :
    gradientSize c g (plus f) x ^ 2 = squareGradient c g (plus f) x := by
  rw [gradientSize,length,Real.sq_sqrt]
  · rfl
  by_cases hz : Propagation.gradient c g (plus f) x = 0
  · simp [hz]
  exact (Parabolic.Graph.form_positive (h.prepared.positive _) hz).le

theorem squareGradient_derivative {x : Ambient} (hx : x ∈ U c (plus f)) (Y : Ambient) :
    fderiv ℝ (squareGradient c g (plus f)) x Y =
      2 * field g x (Propagation.gradient c g (plus f) x)
        (derivative g (Propagation.gradient c g (plus f)) x Y) := by
  let M : Double.Metric := ⟨univ,g,isOpen_univ,
    (h.prepared.metric.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffOn,
    fun x _ => h.prepared.positive x⟩
  let V := Propagation.gradient c g (plus f)
  have hd : DifferentiableAt ℝ V x :=
    ((Propagation.grad_smooth h).contDiffAt (h.open_U.mem_nhds hx)).differentiableAt (by simp)
  have he := M.vector_compatible (mem_univ x) hd hd Y
  rw [M.symmetric (mem_univ x) (M.nabla V x Y),← two_mul] at he
  exact he

include m

theorem squareGradient_bound {w : Label} (hw : w ∈ box b) (i : Fin 2) :
    |fderiv ℝ (squareGradient c g (plus f)) (Φ f w) (X (slope f w) i)| ≤
      2 * gradientSize c g (plus f) (Φ f w) * (2 * tangentSize c g (plus f) (Φ f w)) := by
  let x := Φ f w
  let Y := X (slope f w) i
  let V := Propagation.gradient c g (plus f)
  let L : Ambient →L[ℝ] Ambient :=
    (fderiv ℝ V x + (Chart.christoffel (field g) x).flip (V x)).comp (project c g (plus f) x)
  have hs : form (g x) Y Y ≤ 4 := by
    refine (m.bounds x _).2.trans ?_
    have ht : |slope f w i| ≤ 1 := (PiLp.norm_apply_le (slope f w) i).trans (m.tilt w hw)
    change 2 * ‖Parabolic.Graph.point (axis i) (slope f w i)‖^2 ≤ 4
    rw [Parabolic.Graph.point_norm_sq,Sobolev.norm_axis]
    nlinarith [sq_abs (slope f w i),abs_nonneg (slope f w i)]
  have he : project c g (plus f) x Y = Y :=
    (h.projection_at hw Y).trans (Continuity.projection_X g f h.prepared.positive w i)
  have hj : L Y = derivative g V x Y := by rw [show L Y = derivative g V x (project c g (plus f) x Y) from rfl,he]
  rw [squareGradient_derivative h (h.maps_original hw),abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    mul_assoc]
  have hi := pairing_bound (h.prepared.positive x) L hs (V x)
  rw [hj] at hi
  exact mul_le_mul_of_nonneg_left hi (by norm_num)

end Curvature.Initial.Incoming
