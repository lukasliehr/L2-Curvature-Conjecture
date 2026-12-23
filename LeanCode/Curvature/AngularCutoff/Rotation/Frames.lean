import Curvature.AngularCutoff.Rotation.Arrays
import Curvature.Optical.ScreenRules.FrameEquation
import Curvature.Restart.Completed.Covectors

/-!
# Oscillation of an orthonormal frame

First half of Lemma `st:a16-alignment:rotation`. In the Cartesian chart the
derivative of a field of the frame is a Christoffel term and a sum of the
entries of the spatial connection. The metric bounds control the frame, its
metric components and the Christoffel symbols. Hence each field of the frame
stays within a multiple of `η` of its value at the origin.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal
noncomputable section

namespace Curvature.AngularCutoff.Rotation

open Angular (Space)
open Chart (Form christoffel IsMetricOn)
open Optical.ScreenRules (chartArray chartNabla frame_vector frame_expand)
open Restart.Completed (opNorm_le_sum)
open Sobolev (Domain axis norm_axis classicalGradient S₃)

/-- A metric form in the Cartesian chart between multiples of the identity, with a smooth
orthonormal frame. -/
structure FrameChart (K : ℝ) (g : Space → Form Space) (E : Fin 3 → Space → Space) : Prop where
  one_le : 1 ≤ K
  metric : IsMetricOn g univ
  lower : ∀ x v, K⁻¹ * ‖v‖ ^ 2 ≤ g x v v
  upper : ∀ x v, g x v v ≤ K * ‖v‖ ^ 2
  smooth : ∀ i, ContDiff ℝ ∞ (E i)
  ortho : ∀ x i l, g x (E i x) (E l x) = if i = l then 1 else 0

namespace FrameChart

variable {K : ℝ} {g : Space → Form Space} {E : Fin 3 → Space → Space} (H : FrameChart K g E)
    {x : Space}
include H

theorem pos : 0 < K := one_pos.trans_le H.one_le

theorem norm_sq_le (x v : Space) : ‖v‖ ^ 2 ≤ K * g x v v := by
  have h := mul_le_mul_of_nonneg_left (H.lower x v) H.pos.le
  rwa [← mul_assoc,mul_inv_cancel₀ H.pos.ne',one_mul] at h

theorem frame_norm (x : Space) (i : Fin 3) : ‖E i x‖ ≤ K := by
  refine (sq_le_sq₀ (norm_nonneg _) H.pos.le).mp ((H.norm_sq_le x _).trans ?_)
  rw [H.ortho,if_pos rfl,mul_one,sq]
  exact le_mul_of_one_le_right H.pos.le H.one_le

theorem sum_sq (x v : Space) : ∑ m, g x v (E m x) ^ 2 = g x v v := by
  conv_rhs => rw [← frame_expand (H.ortho x) v]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  simp [H.ortho,sq]

theorem component_norm (x v : Space) (m : Fin 3) : |g x v (E m x)| ≤ K * ‖v‖ := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg H.pos.le (norm_nonneg v))
  refine ((Finset.single_le_sum (f := fun m => g x v (E m x) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ m)).trans_eq (H.sum_sq x v)).trans ((H.upper x v).trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ H.one_le two_ne_zero) (sq_nonneg _)

theorem christoffel_norm (x u v : Space) :
    ‖christoffel g x u v‖ ≤ 3/2 * K * ‖fderiv ℝ g x‖ * ‖u‖ * ‖v‖ := by
  set w := christoffel g x u v with hw
  have h (a b c : Space) : |fderiv ℝ g x a b c| ≤ ‖fderiv ℝ g x‖ * ‖a‖ * ‖b‖ * ‖c‖ := by
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ g x a b).le_opNorm c).trans (mul_le_mul_of_nonneg_right
      ((fderiv ℝ g x).le_opNorm₂ a b) (norm_nonneg c))
  have h₁ := H.norm_sq_le x w
  have h₂ := H.metric.christoffel_lower (mem_univ x) u v w
  rw [← hw] at h₂
  have hb : g x w w ≤ 3/2 * ‖fderiv ℝ g x‖ * ‖u‖ * ‖v‖ * ‖w‖ := by
    have a₁ := (le_abs_self _).trans (h u v w)
    have a₂ := (le_abs_self _).trans (h v u w)
    have a₃ := (neg_abs_le _).trans' (neg_le_neg (h w u v))
    rw [h₂]
    linarith
  by_cases hz : ‖w‖ = 0
  · rw [hz]
    have := H.pos
    positivity
  have hp : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hz)
  refine le_of_mul_le_mul_right ?_ hp
  calc ‖w‖ * ‖w‖ = ‖w‖ ^ 2 := (sq _).symm
    _ ≤ K * g x w w := h₁
    _ ≤ K * (3/2 * ‖fderiv ℝ g x‖ * ‖u‖ * ‖v‖ * ‖w‖) := mul_le_mul_of_nonneg_left hb H.pos.le
    _ = _ := by ring

/-- The Cartesian derivatives of the components of the metric. -/
def metricD (g : Space → Form Space) (I : Fin 3 × Fin 3 × Fin 3) (x : Space) : ℝ :=
  arrayD (fun (J : Fin 3 × Fin 3) y => g y (axis J.1) (axis J.2)) I x

theorem metricD_eq (I : Fin 3 × Fin 3 × Fin 3) (x : Space) :
    metricD g I x = fderiv ℝ g x (axis I.1) (axis I.2.1) (axis I.2.2) := by
  have hd : HasFDerivAt g (fderiv ℝ g x) x :=
    ((contDiffOn_univ.mp H.metric.smooth).differentiable (by simp) x).hasFDerivAt
  have h := ((hd.clm_apply (hasFDerivAt_const (axis I.2.1) x)).clm_apply
    (hasFDerivAt_const (axis I.2.2) x)).fderiv
  exact (DFunLike.congr_fun h (axis I.1)).trans (by simp)

theorem fderiv_norm (x : Space) : ‖fderiv ℝ g x‖ ≤ ∑ I, |metricD g I x| := by
  rw [Fintype.sum_prod_type]
  refine (opNorm_le_sum _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [Fintype.sum_prod_type]
  refine (opNorm_le_sum _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (opNorm_le_sum _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [H.metricD_eq,Real.norm_eq_abs]

/-- The scalar functions which control the gradient of the frame, the first derivatives of the
metric and the entries of the connection. -/
def entries (g : Space → Form Space) (E : Fin 3 → Space → Space) :
    (Fin 3 × Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3 × Fin 3) → Space → ℝ :=
  Sum.elim (metricD g) fun I x => chartArray g E I.1 x I.2.1 I.2.2

theorem frame_partial (x : Space) (i j : Fin 3) :
    ‖fderiv ℝ (E i) x (axis j)‖ ≤ 3/2 * K ^ 2 * ∑ I, |entries g E I x| := by
  have hK := H.pos
  have hs : ∑ I, |entries g E I x| = (∑ I, |metricD g I x|) +
      ∑ m, ∑ l, ∑ k, |chartArray g E m x l k| := by
    rw [Fintype.sum_sum_type]
    simp only [entries,Sum.elim_inl,Sum.elim_inr,Fintype.sum_prod_type]
  have h₁ : ‖christoffel g x (axis j) (E i x)‖ ≤ 3/2 * K ^ 2 * ∑ I, |metricD g I x| := by
    refine (H.christoffel_norm x _ _).trans ?_
    rw [norm_axis,mul_one]
    calc 3/2 * K * ‖fderiv ℝ g x‖ * ‖E i x‖ ≤ 3/2 * K * (∑ I, |metricD g I x|) * K := by
          gcongr
          · exact H.fderiv_norm x
          · exact H.frame_norm x i
      _ = _ := by ring
  have h₂ : ‖∑ m, ∑ l, (g x (axis j) (E m x) * chartArray g E m x l i) • E l x‖ ≤
      3/2 * K ^ 2 * ∑ m, ∑ l, ∑ k, |chartArray g E m x l k| := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_mul]
    have hc := H.component_norm x (axis j) m
    rw [norm_axis,mul_one] at hc
    calc |g x (axis j) (E m x)| * |chartArray g E m x l i| * ‖E l x‖
        ≤ K * (∑ k, |chartArray g E m x l k|) * K := by
          gcongr
          · exact Finset.single_le_sum (f := fun k => |chartArray g E m x l k|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
          · exact H.frame_norm x l
      _ ≤ 3/2 * K ^ 2 * ∑ k, |chartArray g E m x l k| := by
          have : 0 ≤ ∑ k, |chartArray g E m x l k| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          nlinarith [mul_nonneg (sq_nonneg K) this]
  rw [frame_vector (H.ortho x),hs,mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ h₂)
  rwa [norm_neg]

theorem frame_gradient (i : Fin 3) (x : Space) :
    ‖classicalGradient (E i) x‖ ≤ 9/2 * K ^ 2 * ∑ I, |entries g E I x| := by
  have hK := H.pos
  have hn : 0 ≤ ∑ I, |entries g E I x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2]
  refine (Finset.sum_le_card_nsmul _ _ ((3/2 * K ^ 2 * ∑ I, |entries g E I x|) ^ 2)
    fun j _ => pow_le_pow_left₀ (norm_nonneg _) (H.frame_partial x i j) 2).trans ?_
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  nlinarith [sq_nonneg (K ^ 2 * ∑ I, |entries g E I x|)]

theorem smooth_metric (u v : Space) : ContDiff ℝ ∞ fun y => g y u v :=
  ((contDiffOn_univ.mp H.metric.smooth).clm_apply contDiff_const).clm_apply contDiff_const

theorem smooth_metricD (I : Fin 3 × Fin 3 × Fin 3) : ContDiff ℝ ∞ (metricD g I) :=
  ((H.smooth_metric _ _).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem smooth_array (m l i : Fin 3) : ContDiff ℝ ∞ fun x => chartArray g E m x l i := by
  have hg := contDiffOn_univ.mp H.metric.smooth
  have hΓ := contDiffOn_univ.mp H.metric.smooth_christoffel
  have hn : ContDiff ℝ ∞ fun x => chartNabla g (E i) x (E m x) :=
    (((H.smooth i).fderiv_right (m := ∞) (by simp)).clm_apply (H.smooth m)).add
      ((hΓ.clm_apply (H.smooth m)).clm_apply (H.smooth i))
  exact (hg.clm_apply hn).clm_apply (H.smooth l)

theorem smooth_entries : ∀ I, ContDiff ℝ ∞ (entries g E I)
  | .inl I => H.smooth_metricD I
  | .inr I => H.smooth_array I.1 I.2.1 I.2.2

/-- The constant of the oscillation estimate. -/
def frameConstant (K : ℝ) : ℝ :=
  Sobolev.Morrey.oscillationConstant * (9/2 * K ^ 2 * 54 * (1 + S₃)) * K

omit H in
theorem frameConstant_nonneg (hK : 0 ≤ K) : 0 ≤ frameConstant K := by
  have := Sobolev.Morrey.oscillationConstant_nonneg
  have := S₃_nonneg
  unfold frameConstant
  positivity

/-- The bounds of the connection array for one direction. -/
theorem array_six {δ : ℝ} {m : Fin 3}
    (h₀ : arrayL2 (fun (I : Fin 3 × Fin 3) x => chartArray g E m x I.1 I.2) ≤ ENNReal.ofReal δ)
    (h₁ : arrayL2 (arrayD fun (I : Fin 3 × Fin 3) x => chartArray g E m x I.1 I.2) ≤
      ENNReal.ofReal δ) (l i : Fin 3) :
    eLpNorm (fun x => chartArray g E m x l i) 2 volume ≤ ENNReal.ofReal δ ∧
      eLpNorm (fun x => chartArray g E m x l i) 6 volume ≤ ENNReal.ofReal (S₃ * δ) :=
  ⟨(component_le (fun (J : Fin 3 × Fin 3) x => chartArray g E m x J.1 J.2) (l,i)).trans h₀,
    component_six (F := fun (J : Fin 3 × Fin 3) x => chartArray g E m x J.1 J.2)
      (fun J => (H.smooth_array m J.1 J.2).of_le (by simp))
      (h₀.trans_lt ENNReal.ofReal_lt_top) h₁ (l,i)⟩

theorem entries_bounds {δ : ℝ} (hg₀ : arrayL2 (metricD g) ≤ ENNReal.ofReal δ)
    (hg₁ : arrayL2 (arrayD (metricD g)) ≤ ENNReal.ofReal δ)
    (hA₀ : ∀ m, arrayL2 (fun (I : Fin 3 × Fin 3) x => chartArray g E m x I.1 I.2) ≤
      ENNReal.ofReal δ)
    (hA₁ : ∀ m, arrayL2 (arrayD fun (I : Fin 3 × Fin 3) x => chartArray g E m x I.1 I.2) ≤
      ENNReal.ofReal δ) (I : (Fin 3 × Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3 × Fin 3)) :
    eLpNorm (entries g E I) 2 volume ≤ ENNReal.ofReal δ ∧
      eLpNorm (entries g E I) 6 volume ≤ ENNReal.ofReal (S₃ * δ) := by
  rcases I with I | ⟨m,l,i⟩
  · change eLpNorm (metricD g I) 2 volume ≤ _ ∧ eLpNorm (metricD g I) 6 volume ≤ _
    exact ⟨(component_le _ I).trans hg₀,
      component_six (fun J => (H.smooth_metricD J).of_le (by simp))
        (hg₀.trans_lt ENNReal.ofReal_lt_top) hg₁ I⟩
  · exact H.array_six (hA₀ m) (hA₁ m) l i

/-- Each field of the frame oscillates by at most a multiple of `η`. -/
theorem frame_oscillation {η : ℝ} (hη : 0 ≤ η)
    (hg₀ : arrayL2 (metricD g) ≤ ENNReal.ofReal (K * η))
    (hg₁ : arrayL2 (arrayD (metricD g)) ≤ ENNReal.ofReal (K * η))
    (hA₀ : ∀ m, arrayL2 (fun (I : Fin 3 × Fin 3) x => chartArray g E m x I.1 I.2) ≤
      ENNReal.ofReal (K * η))
    (hA₁ : ∀ m, arrayL2 (arrayD fun (I : Fin 3 × Fin 3) x => chartArray g E m x I.1 I.2) ≤
      ENNReal.ofReal (K * η)) (i : Fin 3) (x y : Space) :
    ‖E i x - E i y‖ ≤ frameConstant K * η := by
  have hK := H.pos
  have hb := H.entries_bounds hg₀ hg₁ hA₀ hA₁
  have h := oscillation_bound (F := entries g E) (δ := K * η) (b := 9/2 * K ^ 2)
    ((H.smooth i).of_le (by simp)) (by positivity) (by positivity)
    (fun I => (H.smooth_entries I).of_le (by simp)) (H.frame_gradient i)
    (fun I => (hb I).1) (fun I => (hb I).2) x y
  refine h.trans_eq ?_
  rw [frameConstant,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]
  norm_num
  ring

end FrameChart

end Curvature.AngularCutoff.Rotation
