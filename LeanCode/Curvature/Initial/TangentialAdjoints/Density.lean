import Curvature.Initial.Double
import Curvature.Harmonic.Condition
import Curvature.Measure.Divergence.Weight

/-!
# Coordinate divergence for a C² metric

For `st:initial-dd:twice-lemma`, use the first-order determinant
formula on the given open set. The trace of the connection gives
the derivative of the positive volume density.
-/

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.Double.Metric
open Parabolic.Graph (Ambient)
open RicciCoordinates (axis densityTrace)

variable (M : Metric) {x : Ambient}

theorem metric₁ : RicciCoordinates.Metric₁ M.g M.Ω :=
  ⟨M.open_set,M.regular.of_le (by norm_num),M.positive⟩

theorem J_regular : ContDiffOn ℝ 2 M.J M.Ω := by
  have hd : ContDiffOn ℝ 2 (fun y => (M.g y).det) M.Ω := by
    simp only [Matrix.det_apply']
    exact ContDiffOn.sum fun _ _ => contDiffOn_const.mul
      (contDiffOn_prod fun i _ => RicciCoordinates.coord_regular M.regular _ _)
  exact hd.sqrt fun y hy => (M.positive y hy).det_pos.ne'

theorem connection_trace (hx : x ∈ M.Ω) (k : Fin 3) :
    Chart.traceL ((M.Γ x).flip (axis k)) =
      densityTrace (M.g x)⁻¹ (RicciCoordinates.grad M.g x) k := by
  let B := (M.g x)⁻¹
  let A := RicciCoordinates.grad M.g x
  have hB : B.IsSymm := (M.metric₂.symm _ hx).inv
  have he : (∑ j, ∑ m, B j m * A j k m) = ∑ j, ∑ m, B j m * A m j k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
    have hs : (A m).IsSymm :=
      RicciCoordinates.part_symm M.open_set (M.metric₂.diff hx) M.metric₂.symm hx m
    rw [hB.apply j m,hs.apply j k]
  rw [Chart.traceL_eq_sum _ (RicciCoordinates.basis 3)]
  simp only [RicciCoordinates.basis_repr,RicciCoordinates.basis_apply,ContinuousLinearMap.flip_apply,
    M.components hx,← Finset.mul_sum]
  change 1/2 * ∑ j, ∑ m, B j m * (A j k m + A k j m - A m j k) = densityTrace B A k
  simp only [densityTrace,mul_sub,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,he]
  ring

theorem J_derivative (hx : x ∈ M.Ω) (v : Ambient) :
    fderiv ℝ M.J x v = M.J x * Chart.traceL ((M.Γ x).flip v) := by
  have he (k : Fin 3) : fderiv ℝ M.J x (axis k) =
      M.J x * Chart.traceL ((M.Γ x).flip (axis k)) := by
    rw [M.connection_trace hx]
    exact M.metric₁.density_derivative hx k
  rw [← (RicciCoordinates.basis 3).sum_repr v]
  simp only [map_sum,map_smul,smul_eq_mul,RicciCoordinates.basis_apply,he,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem divergence_density (hx : x ∈ M.Ω) {V : Ambient → Ambient}
    (hv : DifferentiableAt ℝ V x) :
    M.J x * M.div V x = Chart.traceL (fderiv ℝ (fun y => M.J y • V y) x) := by
  have hd := (M.J_regular.contDiffAt (M.open_set.mem_nhds hx)).differentiableAt (by norm_num)
  rw [M.div_trace,nabla,map_add,Chart.trace_smul_deriv hd hv,M.J_derivative hx,mul_add]

/-- Recover C⁰ or C¹ regularity, using only two derivatives of the metric. -/
theorem div_regular {U : Set Ambient} {n : ℕ∞ω} (ho : IsOpen U) (hs : U ⊆ M.Ω)
    (hn : n + 1 ≤ 2) {V : Ambient → Ambient} (hv : ContDiffOn ℝ (n + 1) V U) :
    ContDiffOn ℝ n (M.div V) U := by
  have hj := (M.J_regular.mono hs).of_le hn
  have h := Chart.traceL.contDiff.comp_contDiffOn
    ((hj.smul hv).fderiv_of_isOpen ho (le_refl (n+1)))
  refine (h.div (hj.of_le le_self_add)
    (fun x hx => (M.J_pos (hs hx)).ne')).congr fun x hx => ?_
  have hd := (hv.contDiffAt (ho.mem_nhds hx)).differentiableAt
    (by exact ne_of_gt (lt_of_lt_of_le zero_lt_one le_add_self))
  change M.div V x = Chart.traceL (fderiv ℝ (fun y => M.J y • V y) x) / M.J x
  rw [← M.divergence_density (hs hx) hd,
    mul_div_cancel_left₀ _ (M.J_pos (hs hx)).ne']

end Curvature.Initial.Double.Metric
