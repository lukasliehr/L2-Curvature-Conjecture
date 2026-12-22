import Curvature.Exterior.Curvature.Model.Formula
import Curvature.Exterior.GraphJets.Model
import Curvature.Exterior.Velocity.Christoffel

/-!
# Model curvature in a comparison chart

For `st:fd094-1:curvature` use the full covariant curvature array.
The zeroth-order coefficient bounds the amplitude and the metric
inverse. The single order-(m+2) sum controls all positive derivatives
used by the curvature formula. No smallness of the amplitude alone is
needed.
-/

open Metric Set
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

namespace Curvature.Exterior.CurvatureModel

open Einstein (X SpatialVector Sym eta metric entryNorm)
open Sobolev (axis)

def cost (m : ℕ) (c₀ ctop : ℝ) :=
  (curvature_estimate m (8*c₀)⁻¹ (4^(m+2)*ctop)).choose

theorem cost_pos (m : ℕ) (c₀ ctop : ℝ) : 0 < cost m c₀ ctop :=
  (curvature_estimate m (8*c₀)⁻¹ (4^(m+2)*ctop)).choose_spec.1

private theorem lower_form {G : Sym 4} (hb : entryNorm (G-eta) ≤ 1/8) :
    ‖RicciCoordinates.form G.val‖ ≤ 2 := by
  have hg : ‖euclideanOperator G.val‖ ≤ 2 := by
    have hi : ‖G.val - eta.val‖ ≤ 1/8 := (Einstein.op_le_entryNorm (G-eta)).trans hb
    change ‖G.val‖ ≤ 2
    linarith [norm_le_norm_sub_add G.val eta.val,Einstein.eta_norm]
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by norm_num) fun u v => ?_
  rw [mul_assoc]
  exact (Parabolic.Graph.form_bound G.val u v).trans
    (mul_le_mul_of_nonneg_right hg (by positivity))

variable {p : Parameters} {η τ M : ℝ} {f : Fields} {j : ℕ} {c : SpatialVector}
    {C : ℕ → ℝ} (d : Comparison p η f j c τ M C) {z : X}

theorem positive_word (hz : z ∈ target τ) (m : ℕ) (l : List (Fin 4))
    (hp : 0 < l.length) (hl : l.length ≤ m+2) :
    ‖Graph.TensorJets.jet l (metric d.G) z‖ ≤ 4^(m+2) * C (m+2) * f.amplitude j := by
  have hd := (Optical.JetProducts.term (show l.length - 1 ≤ m+1 by omega)).trans
    (GraphJets.Model.derivative d hz (m+1))
  rw [norm_iteratedFDeriv_fderiv,show l.length - 1 + 1 = l.length by omega] at hd
  have he := Sobolev.directional_eq_iteratedFDeriv d.opened
    ((Einstein.metric_smooth d.smooth).of_le (Graph.JetBound.finite l.length)) le_rfl
    (axis ∘ l.get) (d.contains hz)
  rw [← List.map_ofFn,List.ofFn_get] at he
  rw [Graph.TensorJets.jet,he]
  exact (ContinuousMultilinearMap.unit_le_opNorm _ ((pi_norm_le_iff_of_nonneg zero_le_one).mpr
    fun _ => (Sobolev.norm_axis _).le)).trans hd

theorem bound (hs : C 0 * f.amplitude j ≤ 1/8) (hz : z ∈ target τ) (m : ℕ) :
    ‖Chart.curvatureJet (metric d.G) m z‖ ≤ cost m (C 0) (C (m+2)) * f.amplitude j := by
  have hb := (d.metric_bound hz).trans hs
  have hi := Comparison.close_inverse (hb.trans (by norm_num))
  have hr : d.G z ∈ Einstein.regular := by
    have hd := Chart.gram_det_ne_zero hi.1 (RicciCoordinates.basis 4)
    rw [RicciCoordinates.gram_form] at hd
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)
  have ho := d.smooth.continuousOn.isOpen_inter_preimage d.opened Einstein.isOpen_regular
  have hm := Einstein.isMetricOn ho (d.smooth.mono inter_subset_left) inter_subset_right
  have ha : f.amplitude j ≤ (8 * C 0)⁻¹ := by
    have := d.costs 0
    rw [← one_div,le_div_iff₀ (by positivity)]
    linarith only [hs]
  exact (curvature_estimate m (8 * C 0)⁻¹ (4^(m+2) * C (m+2))).choose_spec.2
    hm z ⟨d.contains hz,hr⟩ _ (d.input.amplitude_nonneg _) ha (lower_form hb) hi.2
    (positive_word d hz m)

end Curvature.Exterior.CurvatureModel
