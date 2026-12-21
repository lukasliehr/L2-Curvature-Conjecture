import Curvature.Registration.SmallGraph.Constants
import Curvature.Extension.Ball.Density.Array

/-!
# Entry norm and integration along a registered line

For Lemma 1.23 use the full ordered array of metric derivatives.
The operator estimates lose no extra dimension factor. The terminal
bounds then use derivatives within the given time segment.

See `st:fe001-1:graphs`.
-/

open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

namespace Curvature.Registration.SmallGraph

open Sobolev (axis)
open Einstein (X)
open Chart (Form)

variable {a ε A B T t : ℝ}

open Extension.Ball.Density (first norm_apply_le_first)

def entryLength (d : X →L[ℝ] Form X) :=
  Real.sqrt (∑ i : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, (d (axis i) (axis j) (axis k))^2)

private theorem operator_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : X →L[ℝ] E) : ‖L‖^2 ≤ ∑ i, ‖L (axis i)‖^2 := by
  have he : ‖L‖ ≤ ‖first L‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (norm_apply_le_first L)
  exact (pow_le_pow_left₀ (norm_nonneg _) he 2).trans_eq (Sobolev.gradient_norm_sq _)

theorem operator_le_entries (d : X →L[ℝ] Form X) : ‖d‖ ≤ entryLength d := by
  apply Real.le_sqrt_of_sq_le
  refine (operator_sq d).trans (Finset.sum_le_sum fun i _ =>
    (operator_sq _).trans (Finset.sum_le_sum fun j _ => (operator_sq _).trans ?_))
  simp only [Real.norm_eq_abs,sq_abs,le_refl]

theorem koszul_bound (d : X →L[ℝ] Form X) (u : X) :
    ‖Chart.koszul d u u‖ ≤ (3/2:ℝ) * ‖d‖ * ‖u‖^2 := by
  have he (v w y : X) : |d v w y| ≤ ‖d‖ * ‖v‖ * ‖w‖ * ‖y‖ :=
    ((d v w).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (((d v).le_opNorm _).trans (mul_le_mul_of_nonneg_right (d.le_opNorm _) (norm_nonneg _)))
      (norm_nonneg _))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [Chart.koszul_apply,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have hh := abs_sub (d u u w + d u u w) (d w u u)
  linarith only [hh,abs_add_le (d u u w) (d u u w),he u u w,he w u u]

theorem christoffel_bound {G : X → Form X} {z u : X} (hi : ‖(G z).inverse‖ ≤ 8)
    (hd : entryLength (fderiv ℝ G z) ≤ B) (hu : ‖u - axis 0‖ ≤ 1/100) :
    ‖Chart.christoffel G z u u‖ ≤ 48*B := by
  rw [Chart.christoffel_apply]
  have hB := (operator_le_entries _).trans hd
  have hb : 0 ≤ B := (norm_nonneg (fderiv ℝ G z)).trans hB
  have hn : ‖u‖ ≤ 2 := by
    have hh := norm_le_norm_sub_add u (axis 0)
    rw [Sobolev.norm_axis] at hh
    linarith
  refine ((G z).inverse.le_of_opNorm_le hi _).trans ?_
  calc
    _ ≤ 8 * (3/2 * B * (2:ℝ)^2) := mul_le_mul_of_nonneg_left
      ((koszul_bound _ _).trans (by gcongr)) (by norm_num)
    _ = _ := by ring

theorem line_estimates {Y S W : ℝ → X} {n : ℝ → ℝ} {G : X → Form X}
    (ht : t ≤ T) (hA : 0 ≤ A) (hn : ∀ s ∈ Icc t T, n s ∈ Icc 0 1)
    (hs : ∀ s ∈ Icc t T, ‖S s - axis 0‖ ≤ 1/100)
    (hW : ∀ s ∈ Icc t T, ‖W s‖^2 / 5 ≤ A^2)
    (hi : ∀ s ∈ Icc t T, ‖(G (Y s)).inverse‖ ≤ 8)
    (hd : ∀ s ∈ Icc t T, entryLength (fderiv ℝ G (Y s)) ≤ B)
    (hy : ∀ s ∈ Icc t T, HasDerivWithinAt Y (n s • S s) (Icc t T) s)
    (hv : ∀ s ∈ Icc t T, HasDerivWithinAt S
      (n s • W s - n s • Chart.christoffel G (Y s) (S s) (S s)) (Icc t T) s)
    (h₀ : Y T 0 = 0) (h₁ : S T = axis 0) :
    ‖S t - axis 0‖ ≤ rate A B * (T-t) ∧ |Y t 0| ≤ 2 * (T-t) := by
  have hu (s) (h : s ∈ Icc t T) : ‖n s • S s‖ ≤ 2 := by
    rw [norm_smul,Real.norm_of_nonneg (hn s h).1]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hn s h).2).trans ?_
    have he := norm_le_norm_sub_add (S s) (axis 0)
    rw [Sobolev.norm_axis] at he
    linarith [hs s h]
  have hw (s) (h : s ∈ Icc t T) :
      ‖n s • W s - n s • Chart.christoffel G (Y s) (S s) (S s)‖ ≤ rate A B := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (hn s h).1]
    have h₃ : ‖W s‖ ≤ 3*A := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith [hW s h]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (hn _ h).2).trans h₃)
      ((mul_le_of_le_one_left (norm_nonneg _) (hn _ h).2).trans
        (christoffel_bound (hi s h) (hd s h) (hs s h)))
  have ha := left_mem_Icc.mpr ht
  have hb := right_mem_Icc.mpr ht
  have hS := (convex_Icc t T).norm_image_sub_le_of_norm_hasDerivWithin_le hv hw hb ha
  have hY := (convex_Icc t T).norm_image_sub_le_of_norm_hasDerivWithin_le hy hu hb ha
  rw [h₁,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr ht),neg_sub] at hS
  rw [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr ht),neg_sub] at hY
  refine ⟨hS,?_⟩
  have hh := PiLp.norm_apply_le (Y t - Y T) (0 : Fin 4)
  simp only [PiLp.sub_apply,Real.norm_eq_abs,h₀,sub_zero] at hh
  exact hh.trans hY

end Curvature.Registration.SmallGraph
