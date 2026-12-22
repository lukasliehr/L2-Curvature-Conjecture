import Curvature.Exterior.Comparison
import Curvature.Exterior.ModelData.Bounds
import Curvature.Exterior.Velocity.Observer

/-!
# Model metric and connection along a comparison chart

For `st:fd094-1:velocity` the summed norm gives a bound for each
coordinate partial on the target, including both time faces. The
closeness to the Minkowski metric controls the inverse needed for
the Christoffel formula.
-/

open Metric Set
open scoped ContDiff Matrix.Norms.L2Operator RealInnerProductSpace
noncomputable section

namespace Curvature.Exterior.Comparison

open Einstein (X SpatialVector Sym point spacePart metric eta jet entryNorm entryEquiv)
open Registration.SmallGraph (entryLength)
open Sobolev (axis)

variable {p : Parameters} {η τ M : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} (d : Comparison p η f j c τ M C) {z : X}

theorem metric_bound (hz : z ∈ target τ) :
    entryNorm (d.G z - eta) ≤ C 0 * f.amplitude j := by
  have hb := mul_nonneg (d.costs 0).le (d.input.amplitude_nonneg j)
  have h := model_partial_le hb (d.small 0) (α := 0) (by simp) (t := z 0) hz.1
    (x := spacePart z) hz.2
  simpa only [Sobolev.coordinateDirections_zero,Sobolev.directional,Einstein.point_spacePart,
    Einstein.norm_entryEquiv] using h

theorem jet_bound (hz : z ∈ target τ) (i : Fin 4) :
    entryNorm (jet d.G z i) ≤ C 1 * f.amplitude j := by
  have hb := mul_nonneg (d.costs 1).le (d.input.amplitude_nonneg j)
  have h := model_partial_le hb (d.small 1) (α := Pi.single i 1) (by simp) (t := z 0) hz.1
    (x := spacePart z) hz.2
  rw [List.perm_singleton.mp (Sobolev.single_coordinate_perm i).symm,Einstein.point_spacePart] at h
  change ‖entryEquiv 4 (fderiv ℝ (fun y => d.G y - eta) z (axis i))‖ ≤ _ at h
  rw [fderiv_sub_const] at h
  exact h

theorem derivative_bound (hz : z ∈ target τ) :
    entryLength (fderiv ℝ (metric d.G) z) ≤ 2 * C 1 * f.amplitude j := by
  rw [mul_assoc]
  exact ModelData.entryLength_bound d.opened d.smooth (d.contains hz)
    (mul_nonneg (d.costs 1).le (d.input.amplitude_nonneg j)) (d.jet_bound hz)

/-- Test against the time reflection of the vector. This gives
coercivity for the index-lowering map in the Euclidean norms. -/
theorem metric_lower {B : Sym 4} {b : ℝ} (hb : entryNorm (B - eta) ≤ b) (u : X) :
    (1-b) * ‖u‖ ≤ ‖RicciCoordinates.form B.val u‖ := by
  rcases (norm_nonneg u).eq_or_lt with h|h
  · rw [← h,mul_zero]
    exact norm_nonneg _
  let v := euclideanOperator eta.val u
  have hv : ‖v‖ = ‖u‖ := Velocity.flat_norm _
  have hf : RicciCoordinates.form eta.val u v = ‖u‖^2 := by
    rw [Parabolic.Graph.form_inner,show v = _ from rfl,← euclideanOperator_mul,
      Einstein.eta_mul_self,euclideanOperator_one,real_inner_self_eq_norm_sq]
  have hl := (abs_le.mp (Velocity.form_error hb u v)).1
  have hu := (le_abs_self _).trans ((RicciCoordinates.form B.val u).le_opNorm v)
  rw [hv,hf] at hl
  rw [hv] at hu
  apply le_of_mul_le_mul_right _ h
  linarith only [hl,hu]

theorem close_inverse {B : Sym 4} (hb : entryNorm (B - eta) ≤ 1/2) :
    (RicciCoordinates.form B.val).IsInvertible ∧ ‖(RicciCoordinates.form B.val).inverse‖ ≤ 2 := by
  have h (u : X) : ‖u‖ ≤ 2 * ‖RicciCoordinates.form B.val u‖ := by
    linarith only [metric_lower hb u]
  have hi : (RicciCoordinates.form B.val).IsInvertible := by
    apply Chart.Form.invertible_of_injective
    intro u v he
    have hc := h (u - v)
    rw [map_sub,he,sub_self,norm_zero,mul_zero] at hc
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hc)
  refine ⟨hi,ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun u => ?_)⟩
  simpa only [hi.self_apply_inverse] using h ((RicciCoordinates.form B.val).inverse u)

theorem inverse_bound (hz : z ∈ target τ) (hs : C 0 * f.amplitude j ≤ 1/400) :
    ‖(metric d.G z).inverse‖ ≤ 2 :=
  (close_inverse ((d.metric_bound hz).trans (hs.trans (by norm_num)))).2

private theorem koszul (D : X →L[ℝ] Chart.Form X) (u v : X) :
    ‖Chart.koszul D u v‖ ≤ 3/2 * ‖D‖ * ‖u‖ * ‖v‖ := by
  have he (r s w : X) : |D r s w| ≤ ‖D‖ * ‖r‖ * ‖s‖ * ‖w‖ :=
    ((D r s).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (((D r).le_opNorm _).trans (mul_le_mul_of_nonneg_right (D.le_opNorm _) (norm_nonneg _)))
      (norm_nonneg _))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [Chart.koszul_apply,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith only [abs_sub (D u v w + D v u w) (D w u v),abs_add_le (D u v w) (D v u w),
    he u v w,he v u w,he w u v]

theorem christoffel_bound (hz : z ∈ target τ) (hs : C 0 * f.amplitude j ≤ 1/400) (u v : X) :
    ‖Chart.christoffel (metric d.G) z u v‖ ≤ 6 * C 1 * f.amplitude j * ‖u‖ * ‖v‖ := by
  have hd := (Registration.SmallGraph.operator_le_entries _).trans (d.derivative_bound hz)
  rw [Chart.christoffel_apply]
  refine ((metric d.G z).inverse.le_of_opNorm_le (d.inverse_bound hz hs) _).trans ?_
  calc
    _ ≤ 2 * (3/2 * ‖fderiv ℝ (metric d.G) z‖ * ‖u‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (koszul _ _ _) (by norm_num)
    _ ≤ 2 * (3/2 * (2 * C 1 * f.amplitude j) * ‖u‖ * ‖v‖) := by gcongr
    _ = _ := by ring

end Curvature.Exterior.Comparison
