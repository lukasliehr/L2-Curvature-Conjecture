import Curvature.Exterior.GraphJets.Equation.Second

/-!
# Scalar elliptic equation of the buffered maximal graph

For `st:fd094-1:graph-jets`, the trace vanishes with the prescribed
sign of the second form. Divide by the strictly negative normal
pairing only after tracing. This yields exactly the operator of
the interior estimate with zero first-order coefficient.
-/

open Filter Metric Set
open scoped Matrix.Norms.Frobenius ContDiff Topology
noncomputable section

namespace Curvature.Exterior.GraphJets

open Einstein (X SpatialVector metric)
open Extension.Ball.Density (D₂)
open Interior (O J)
open Sobolev (axis)

variable {p : Parameters} {η τ M H t : ℝ} {f : Fields} {j : ℕ} {c z : SpatialVector}
    {C : ℕ → ℝ} {d : Comparison p η f j c τ M C} {Y : ℝ × SpatialVector → SpatialVector}
    (h : Buffered d H Y) (ht : t ∈ Icc 0 (width f j))

include h ht

theorem maximal_trace (hz : z ∈ O (3/8)) :
    (∑ i, ∑ k, A d Y t z i k * D₂ (u d Y t) z i k) = forcing d Y t z := by
  let α := metric d.G (d.graph Y t z) (d.graphNormal Y t z) (axis 0)
  have hn : α < 0 := h.future t ht z hz
  rw [forcing,← add_eq_zero_iff_eq_neg]
  refine (mul_eq_zero.mp (show α * _ = 0 from ?_)).resolve_left hn.ne
  rw [mul_add α,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Eq.trans ?_ (h.maximal t ht z hz)
  unfold Einstein.ConstraintFields.trace
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [second_form h ht hz]
  unfold α A
  ring

theorem equation (hz : z ∈ O (3/8)) : J (A d Y t) 0 (u d Y t) z = forcing d Y t z := by
  rw [J,Pi.zero_apply,inner_zero_left,add_zero]
  exact maximal_trace h ht hz

theorem forcing_smooth : ContDiffOn ℝ ∞ (forcing d Y t) (O (3/8)) := by
  have hh := ((u_smooth h ht).fderiv_of_isOpen isOpen_ball (m := ∞) (by simp)).fderiv_of_isOpen
    isOpen_ball (m := ∞) (by simp)
  have hc (i k : Fin 3) : ContDiffOn ℝ ∞ (fun w => A d Y t w i k) (O (3/8)) :=
    (RicciCoordinates.coord i k).contDiff.comp_contDiffOn (A_smooth h ht)
  have hd (i k : Fin 3) : ContDiffOn ℝ ∞ (fun w => D₂ (u d Y t) w i k) (O (3/8)) :=
    (hh.clm_apply (contDiffOn_const (c := axis i))).clm_apply (contDiffOn_const (c := axis k))
  exact (ContDiffOn.sum fun i _ => ContDiffOn.sum fun k _ =>
    (hc i k).mul (hd i k)).congr fun w hw => (maximal_trace h ht hw).symm

end Curvature.Exterior.GraphJets
