import Curvature.Graph.FirstJets.Quadratic

/-!
# The dual norm for the induced form

At the smaller slope used in `st:a15-graph:ordered`, scaling
the covector by three halves places it in the closed range of
the coefficient lemma. Apply its loss bound to the raised slope
of the induced metric itself.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Real
noncomputable section

namespace Curvature.Graph.Ordered
open FirstJets (Bounds Ch Ch_pos graphForm graphForm_apply)

variable {C a n : ℝ} {H : Chart.Form X} {p : Slope}

theorem slope_lt (hC : 1 ≤ C) (a : ℝ) : (3*Ch C a)⁻¹ < FirstJets.slope C a :=
  by
    have h := Ch_pos hC a
    rw [FirstJets.slope,← one_div,← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

theorem loss_ninth (b : Bounds C a n H) (hp : ‖p‖ ≤ (3*Ch C a)⁻¹) (v : X) :
    n ^ 2 * p v ^ 2 ≤ H v v / 9 := by
  have hh : ‖(3/2:ℝ) • p‖ ≤ FirstJets.slope C a := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 3/2)]
    refine (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 3/2)).trans_eq ?_
    have h := Ch_pos b.one a
    unfold FirstJets.slope
    field_simp
  have h := b.loss hh v
  rw [smul_apply,smul_eq_mul] at h
  linarith

theorem induced_pos (b : Bounds C a n H) (hp : ‖p‖ ≤ (3*Ch C a)⁻¹)
    {v : X} (hv : v ≠ 0) : 0 < graphForm H n p v v := by
  have hh := b.form_bounds (hp.trans (slope_lt b.one a).le) v
  exact (mul_pos (inv_pos.mpr (FirstJets.gramBound_pos b.one a))
    (sq_pos_of_pos (norm_pos_iff.mpr hv))).trans_le hh.2.1

theorem induced_invertible (b : Bounds C a n H) (hp : ‖p‖ ≤ (3*Ch C a)⁻¹) :
    (graphForm H n p).IsInvertible := by
  apply Chart.Form.invertible_of_injective
  intro u v huv
  by_contra h
  have hh := induced_pos b hp (sub_ne_zero.mpr h)
  rw [map_sub (graphForm H n p),huv,sub_self,zero_apply] at hh
  exact lt_irrefl _ hh

theorem dual_estimate (b : Bounds C a n H) (hp : ‖p‖ ≤ (3*Ch C a)⁻¹) :
    n * √(p ((graphForm H n p).inverse p)) ≤ 1/2 := by
  let G := graphForm H n p
  let v := G.inverse p
  have he : G v = p := (induced_invertible b hp).self_apply_inverse p
  have hh : n^2 * p v ^ 2 ≤ G v v / 8 := by
    rw [show G = graphForm H n p from rfl,graphForm_apply,← sq]
    linarith [loss_ninth b hp v]
  have hv : 0 ≤ G v v := (mul_nonneg (by norm_num) (b.nonneg _)).trans
    (b.form_bounds (hp.trans (slope_lt b.one a).le) v).1
  rw [he] at hv hh
  change n * √(p v) ≤ _
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow,Real.sq_sqrt hv]
  rcases hv.eq_or_lt with hz|hz
  · rw [← hz,mul_zero]
    norm_num
  apply (mul_le_mul_iff_left₀ hz).mp
  linarith

end Curvature.Graph.Ordered
