import Curvature.Initial.HorizontalCalculus.Basic
import Curvature.Initial.ForcedStrip.Norms.Comparison

/-!
# Ambient component sizes on one leaf

The frame estimates for `st:fd062-2:products` use the ellipticity
of the given metric only. The count includes arbitrary words of
vector and covector slots, including the empty word.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Topology InnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.HorizontalTensor
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box)
open RicciCoordinates (form Mat)
open Sobolev (Hs axis classicalGradient)
open ForcedStrip
open ForcedStrip (Phase Types Slot AmbientTensor)
open ForcedStrip.Norms (Horizontal Represents size leafLp)
open ForcedStrip.Leaf (ComplexField Columns part combined pull tensorSize lpRow SmoothRow
  MeasurableRow TestRow derivativeColumns columnSize columnNorm hRow FirstOrderGraph Completed)
open HorizontalCalculus (LeafData symbols)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {C ε d s : ℝ} {g : Field} {F : Phase} {w : Sphere}
    (h : LeafData C ε d g F w s) {r t : ℕ}

open Norms (dual change change_le count)
open Continuity (invRoot)

theorem count_one (r t : ℕ) : 1 ≤ count r t := by
  unfold count
  exact_mod_cast Fintype.card_pos_iff.mpr (inferInstance : Nonempty (Slot r t))

theorem lengthCost_one (r t : ℕ) : 1 ≤ Norms.cost r t :=
  one_le_mul_of_one_le_of_one_le (count_one _ _) (one_le_pow₀ (by norm_num))

private theorem entry_op (A : Mat 3) (ha : ‖euclideanOperator A‖ ≤ 2) (i j : Fin 3) :
    |A i j| ≤ 2 := by
  have he : euclideanOperator A (axis j) i = A i j := by simp [euclideanOperator_apply,axis]
  rw [← he]
  exact (PiLp.norm_apply_le _ _).trans (((euclideanOperator A).le_opNorm _).trans
    (by simpa [axis] using ha))

include h

open scoped MatrixOrder in
theorem frame_bounds (x : Ambient) :
    (∀ i j, |dual (g x) i j| ≤ 2) ∧ (∀ i j, |invRoot (g x) i j| ≤ 2) ∧
    invRoot (g x) * dual (g x) = 1 ∧ dual (g x) * invRoot (g x) = 1 := by
  obtain ⟨_,Q,hq,he,_,_,hu,hi,_⟩ := MatrixBounds.elliptic
    (Matrix.isHermitian_iff_isSymm.mp (h.metric x).isHermitian)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) ≤ 2)
    (fun v => by rw [← Parabolic.Graph.form_dot]; exact h.elliptic x v)
  have he' : dual (g x) = Q := by rw [dual,← he,CFC.sqrt_sq Q hq.posSemidef.nonneg]
  have hi' : invRoot (g x) = Q⁻¹ := by
    rw [invRoot,← he,← Matrix.inv_pow',CFC.sqrt_sq _ hq.inv.posSemidef.nonneg]
  rw [he',hi']
  have hu' := isUnit_iff_ne_zero.mpr hq.det_pos.ne'
  refine ⟨entry_op _ (hu.trans ?_),entry_op _ (hi.trans ?_),
    Matrix.nonsing_inv_mul Q hu',Matrix.mul_nonsing_inv Q hu'⟩
  · exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  · rw [Real.rpow_neg (by norm_num),← Real.sqrt_eq_rpow,← Real.sqrt_inv]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩

theorem real_length (x : Ambient) (u : AmbientTensor r t) :
    Norms.length (g x) u ≤ Norms.cost r t * ∑ i, |u i| := by
  obtain ⟨ha,hb,_⟩ := frame_bounds h x
  refine (Norms.norm_le_sum _).trans ((Finset.sum_le_sum fun i _ =>
    change_le ha hb u i).trans_eq ?_)
  simp [Norms.cost,count,mul_assoc]

theorem real_entry (x : Ambient) (u : AmbientTensor r t) (I : Slot r t) :
    |u I| ≤ Norms.cost r t * Norms.length (g x) u := by
  obtain ⟨ha,hb,h₁,h₂⟩ := frame_bounds h x
  have he := (change_le hb ha (change (dual (g x)) (invRoot (g x)) u) I).trans
    (mul_le_mul_of_nonneg_left (Norms.sum_le_norm _) (by positivity))
  rw [Norms.change_change,h₁,h₂,Norms.change_one] at he
  rw [Norms.cost,mul_comm (count _ _),mul_assoc]
  exact he

theorem component_le (x : Ambient) (u : ComplexField r t) (I : Slot r t) :
    ‖u I x‖ ≤ Norms.cost r t * tensorSize g u x := by
  have h₁ := real_entry h x (part Complex.re u x) I
  have h₂ := real_entry h x (part Complex.im u x) I
  have hb (v z : ℝ) (hv : |v| ≤ Norms.cost r t * z) :
      v ^ 2 ≤ Norms.cost r t ^ 2 * z ^ 2 := by
    rw [← mul_pow,← sq_abs v]
    exact pow_le_pow_left₀ (abs_nonneg _) hv 2
  have hc := Norms.cost_nonneg r t
  apply le_of_sq_le_sq _ (mul_nonneg hc (Real.sqrt_nonneg _))
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,← sq,← sq,mul_pow,
    Real.sq_sqrt (by positivity),mul_add]
  exact add_le_add (hb _ _ h₁) (hb _ _ h₂)

theorem tensorSize_le (x : Ambient) (u : ComplexField r t) :
    tensorSize g u x ≤ 2 * Norms.cost r t * ∑ i, ‖u i x‖ := by
  have he (f : ℂ → ℝ) (hf : ∀ z, |f z| ≤ ‖z‖) :
      Norms.magnitude g (part f u) x ≤ Norms.cost r t * ∑ i, ‖u i x‖ :=
    (real_length h x _).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => hf (u i x)) (Norms.cost_nonneg ..))
  rw [mul_assoc,two_mul]
  refine le_trans ?_ (add_le_add (he _ Complex.abs_re_le_norm) (he _ Complex.abs_im_le_norm))
  have ha : 0 ≤ Norms.magnitude g (part Complex.re u) x := Norms.length_nonneg _ _
  have hb : 0 ≤ Norms.magnitude g (part Complex.im u) x := Norms.length_nonneg _ _
  rw [tensorSize,combined,Real.sqrt_le_iff]
  exact ⟨add_nonneg ha hb,by nlinarith [mul_nonneg ha hb]⟩

end Curvature.Initial.HorizontalTensor
