import Curvature.Registration.TiltedK.Moments

/-!
# Scalar fourth-norm estimate on a measurable graph

The analytic estimate in `st:fd034-2:tilted-k` uses separate full
slice bounds. The endpoint and derivative integrals use second and
sixth moments on Euclidean balls. The moving graph itself has no
regularity requirement beyond measurability.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real

noncomputable section

namespace Curvature.Registration.TiltedK

open Harmonic (X)

variable {r R M η a b d : ℝ} {q w : ℝ × X → ℝ}

theorem scalar (hr : r ≤ R) (hM : 1 ≤ M) (hη : 0 ≤ η)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hs : a + b + d ≤ M * η)
    (hq : ContinuousOn q (times ×ˢ closedBall (0:X) R))
    (hw : ContinuousOn w (times ×ˢ closedBall (0:X) R))
    (hn : ∀ p ∈ times ×ˢ closedBall (0:X) R, 0 ≤ q p ∧ 0 ≤ w p)
    (hder : ∀ x ∈ ball (0:X) R, ∀ t ∈ Ioo (-(1/2):ℝ) 0, ∃ d : ℝ,
      HasDerivAt (fun s => q (s,x)^4) d t ∧ |d| ≤ 4 * q (t,x)^3 * w (t,x))
    (h₂ : ∀ t ∈ times, (∫ x in ball (0:X) r, q (t,x)^2) ≤ M ^ (3/2:ℝ) * a^2)
    (h₆ : ∀ t ∈ times, (∫ x in ball (0:X) r, q (t,x)^6) ≤ M ^ (3/2:ℝ) * b^6)
    (hD : ∀ t ∈ times, (∫ x in ball (0:X) r, w (t,x)^2) ≤ M ^ (3/2:ℝ) * d^2)
    {H : X → ℝ} (hm : Measurable ((ball (0:X) r).restrict H))
    (hH : ∀ x ∈ ball (0:X) r, H x ∈ times) :
    MemLp (fun x => q (H x,x)) 4 (volume.restrict (ball (0:X) r)) ∧
      lpNorm (fun x => q (H x,x)) 4 (volume.restrict (ball (0:X) r)) ≤ Threshold.K₄ M * η := by
  let L := M ^ (3/2 : ℝ)
  let f (z : ℝ × X) := 4 * q z ^ 3 * w z
  have hp := zero_lt_one.trans_le hM
  have hl : 0 ≤ L := Real.rpow_nonneg hp.le _
  have ht : (-(1/2):ℝ) ≤ 0 := by norm_num
  have ho : (0 : ℝ) ∈ times := right_mem_Icc.mpr ht
  have cq (s : ℝ) (h : s ∈ times) : ContinuousOn (fun x => q (s,x)) (closedBall 0 R) :=
    hq.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨h,hx⟩)
  have cw (s : ℝ) (h : s ∈ times) : ContinuousOn (fun x => w (s,x)) (closedBall 0 R) :=
    hw.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨h,hx⟩)
  have h₀ : (∫ x in ball (0:X) r, q (0,x)^4) ≤ L * b^3 * a := by
    simpa only [show (4:ℕ) = 3 + 1 from rfl, pow_succ _ 3] using
      slice_product hr (cq 0 ho) (cq 0 ho) hl hb ha (h₆ _ ho) (h₂ _ ho)
  have hslice (s : ℝ) (h : s ∈ times) :
      (∫ x in ball (0:X) r, f (s,x)) ≤ 4 * (L * b^3 * d) := by
    simp only [f,mul_assoc (4:ℝ),integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (slice_product hr (cq s h) (cw s h) hl hb hd (h₆ s h) (hD s h)) (by norm_num)
  obtain ⟨hfi,hfb⟩ := box_integral ht hr (f := f)
    ((continuousOn_const.mul (hq.pow 3)).mul hw) hslice
  have hi : IntegrableOn (fun x => q (0,x)^4) (ball (0:X) r) volume :=
    (((cq 0 ho).pow 4).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      (ball_subset_closedBall.trans (closedBall_subset_closedBall hr))
  have hm' := graph_mem hr hq hm hH
  refine ⟨hm',?_⟩
  have hsum := integral_mono_ae (fourth_integrable hm') (hi.add hfi)
    ((ae_restrict_mem measurableSet_ball).mono fun x hx => column hr hq hw hn hder hx (hH x hx))
  rw [integral_add' hi hfi,← fourth_power hm'] at hsum
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (mul_nonneg (Threshold.K₄_pos hM).le hη)
  refine hsum.trans ((add_le_add h₀ hfb).trans ?_)
  exact (by ring : L * b ^ 3 * a + (0 - -(1/2)) * (4 * (L * b^3*d)) =
    L * b ^ 3 * (a + 2*d)).le.trans (numerical hM hη ha hb hd hs)

end Curvature.Registration.TiltedK
