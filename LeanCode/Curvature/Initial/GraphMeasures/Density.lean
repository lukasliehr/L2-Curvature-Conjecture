import Curvature.Initial.GraphMeasures.Basic
import Curvature.Initial.EntireGraph.Metric

/-!
# Lapse and area density

In `st:fd067-1:graph-measures`, the adjugate formula evaluates
the cofactor in the conormal direction. It includes both mixed
terms and gives the exact density at either cap as well.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius Real
noncomputable section

namespace Curvature.Initial.GraphMeasures
open Parabolic.Graph
open Continuity (times box region a rho dV)
open RicciCoordinates (Mat form coord field form_apply)
open Sobolev (axis)

private theorem det_adjugate (G : Mat 3) (p : Plane) :
    (gamma G p).det = form G.adjugate (q p) (q p) := by
  rw [Matrix.det_fin_two,Matrix.adjugate_fin_three]
  simp only [gamma,Matrix.of_apply,form_apply,Fin.sum_univ_three]
  have x0 : X p 0 = WithLp.toLp 2 ![(1:ℝ),0,p 0] := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [X,point,axis] <;> rfl
  have x1 : X p 1 = WithLp.toLp 2 ![(0:ℝ),1,p 1] := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [X,point,axis] <;> rfl
  have hq : q p = WithLp.toLp 2 ![-p 0,-p 1,(1:ℝ)] := by
    apply PiLp.ext
    intro i
    fin_cases i <;> rfl
  simp [x0,x1,hq]
  ring

theorem det_gamma {G : Mat 3} (hg : G.PosDef) (p : Plane) :
    (gamma G p).det = G.det * W G p ^ 2 := by
  have he : G.det • G⁻¹ = G.adjugate := by
    rw [Matrix.inv_def,smul_smul,Ring.mul_inverse_cancel _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),
      one_smul]
  rw [det_adjugate,← he,W_sq hg,form_apply,form_apply]
  simp only [Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

namespace Data
variable {b : ℝ} {g : Field} {f dt : Label → ℝ} (h : Data b g f dt)
include h

theorem rho_bounds (w : Label) (hw : w ∈ box b) :
    1/2 ≤ rho g f w ∧ rho g f w ≤ 4 := by
  have hh := EntireGraph.density (Matrix.isHermitian_iff_isSymm.mp
    (h.definite (Φ f w)).isHermitian) (h.bounds _) (h.tilt w hw)
  exact ⟨hh.1,hh.2.trans ((EntireGraph.areaBound_le 1).trans_eq (by norm_num [EntireGraph.M]))⟩

theorem metric_bounds (w : Label) (hw : w ∈ box b) (v : Plane) :
    1/2 * ‖v‖^2 ≤ form (Parabolic.Graph.metric g f w) v v ∧ form (Parabolic.Graph.metric g f w) v v ≤ 4 * ‖v‖^2 := by
  have hh := EntireGraph.bounds (h.bounds (Φ f w)) (h.tilt w hw) v
  rwa [show EntireGraph.M 1 = 4 by norm_num [EntireGraph.M]] at hh

theorem rho_eq (w : Label) : rho g f w = √(g (Φ f w)).det * weight g f w := by
  rw [rho,Parabolic.Graph.metric,det_gamma (h.definite _),Real.sqrt_mul (h.definite _).det_pos.le,
    Real.sqrt_sq (W_pos (h.definite _) _).le]
  rfl

theorem density_eq (w : Label) :
    a g f dt w * rho g f w = dt w * √(g (Φ f w)).det := by
  have hw : 0 < weight g f w := W_pos (h.definite _) _
  rw [a,h.rho_eq]
  field_simp

theorem continuous_weight : ContinuousOn (weight g f) (box b) := by
  have hi := (inverse_smooth h.metric h.definite).comp_contDiffOn h.smooth_graph
  have hq : ContDiffOn ℝ ∞ (fun w => q (slope f w)) (box b) :=
    pointMap.contDiff.comp_contDiffOn (h.smooth_slope.neg.prodMk contDiffOn_const)
  have hc : ContDiffOn ℝ ∞ (fun w => form (g (Φ f w))⁻¹ (q (slope f w)) (q (slope f w))) (box b) := by
    simp only [form_apply]
    exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ((coord i j).contDiff.comp_contDiffOn hi).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hq).mul
          ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp_contDiffOn hq))
  exact hc.continuousOn.sqrt

theorem a_continuous : ContinuousOn (a g f dt) (box b) :=
  h.smooth_dt.continuousOn.div h.continuous_weight (fun _ _ => (W_pos (h.definite _) _).ne')

theorem rho_continuous : ContinuousOn (rho g f) (box b) := by
  rw [funext h.rho_eq]
  exact (h.metric.continuous.matrix_det.sqrt.comp_continuousOn h.smooth_graph.continuousOn).mul
    h.continuous_weight

end Data
end Curvature.Initial.GraphMeasures
