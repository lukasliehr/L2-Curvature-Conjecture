import Curvature.Registration.Threshold
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Vertical increments and the integral over the full reference box

For `st:fd034-2:tilted-k`, the moving endpoint is only Borel.
All derivatives and all uses of Fubini concern the full fixed time
interval. The estimate includes a zero-length vertical segment.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

namespace Curvature.Registration.TiltedK

open Harmonic (X)

abbrev times : Set ℝ := Icc (-(1/2)) 0

theorem increment {a b t : ℝ} {f g : ℝ → ℝ} (ht : t ∈ Icc a b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hn : ∀ s ∈ Icc a b, 0 ≤ g s)
    (hd : ∀ s ∈ Ioo a b, ∃ d : ℝ, HasDerivAt f d s ∧ |d| ≤ g s) :
    f t ≤ f b + ∫ s in Icc a b, g s := by
  have hab := ht.1.trans ht.2
  have hs : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
  have hi : Ioo t b ⊆ Ioo a b := Ioo_subset_Ioo_left ht.1
  have he : ‖f b - f t‖ ≤ ∫ s in t..b, g s := by
    refine norm_sub_le_integral_of_norm_deriv_le_of_le ht.2 (hf.mono hs)
      (fun s h => ?_) (.of_forall fun s h => ?_) ((hg.mono hs).intervalIntegrable_of_Icc ht.2)
    · obtain ⟨_,h',_⟩ := hd _ (hi h)
      exact h'.differentiableAt.differentiableWithinAt
    · obtain ⟨_,h',hb⟩ := hd _ (hi h)
      rwa [h'.deriv,Real.norm_eq_abs]
  have hw := intervalIntegral.integral_mono_interval (μ := volume) ht.1 ht.2 le_rfl
    ((ae_restrict_mem measurableSet_Ioc).mono fun s h => hn _ (Ioc_subset_Icc_self h))
    (hg.intervalIntegrable_of_Icc hab)
  rw [Real.norm_eq_abs] at he
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  linarith [(abs_le.mp he).1]

variable {r R : ℝ} {q w : ℝ × X → ℝ}

theorem graph_mem (hr : r ≤ R)
    (hq : ContinuousOn q (times ×ˢ closedBall (0:X) R))
    {H : X → ℝ} (hm : Measurable ((ball (0:X) r).restrict H))
    (hH : ∀ x ∈ ball (0:X) r, H x ∈ times) :
    MemLp (fun x => q (H x,x)) 4 (volume.restrict (ball (0:X) r)) := by
  have hx (x : X) (h : x ∈ ball (0:X) r) : (H x,x) ∈ times ×ˢ closedBall (0:X) R :=
    ⟨hH _ h,closedBall_subset_closedBall hr (ball_subset_closedBall h)⟩
  have ha : Measurable (fun x : ball (0:X) r => q (H x.val,x.val)) :=
    hq.restrict.measurable.comp ((hm.prodMk measurable_subtype_coe).subtype_mk
      (h := fun x => hx x.val x.property))
  letI : IsFiniteMeasure (volume.restrict (ball (0:X) r)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_closedBall (0:X) R)).exists_bound_of_continuousOn hq
  exact MemLp.of_bound
    (aemeasurable_restrict_of_measurable_subtype measurableSet_ball ha).aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_ball).mono fun _ h => hC _ (hx _ h))

theorem column (hr : r ≤ R)
    (hq : ContinuousOn q (times ×ˢ closedBall (0:X) R))
    (hw : ContinuousOn w (times ×ˢ closedBall (0:X) R))
    (hn : ∀ p ∈ times ×ˢ closedBall (0:X) R, 0 ≤ q p ∧ 0 ≤ w p)
    (hd : ∀ x ∈ ball (0:X) R, ∀ t ∈ Ioo (-(1/2):ℝ) 0, ∃ d : ℝ,
      HasDerivAt (fun s => q (s,x)^4) d t ∧ |d| ≤ 4 * q (t,x)^3 * w (t,x))
    {x : X} (hx : x ∈ ball (0:X) r) {t : ℝ} (ht : t ∈ times) :
    q (t,x)^4 ≤ q (0,x)^4 + ∫ s in times, 4 * q (s,x)^3 * w (s,x) := by
  have hi : MapsTo (fun s => (s,x)) times (times ×ˢ closedBall (0:X) R) :=
    fun _ h => ⟨h,ball_subset_closedBall (ball_subset_ball hr hx)⟩
  have hc : ContinuousOn (fun s : ℝ => (s,x)) times :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hq' := hq.comp hc hi
  refine increment (f := fun s => q (s,x)^4) (g := fun s => 4 * q (s,x)^3 * w (s,x))
    ht (hq'.pow _) ((continuousOn_const.mul (hq'.pow _)).mul (hw.comp hc hi))
    (fun s h => ?_) (hd x (ball_subset_ball hr hx))
  obtain ⟨h₁,h₂⟩ := hn (s,x) (hi h)
  positivity

theorem box_integral {a b C : ℝ} (hab : a ≤ b) (hr : r ≤ R)
    {f : ℝ × X → ℝ} (hf : ContinuousOn f (Icc a b ×ˢ closedBall (0:X) R))
    (h : ∀ s ∈ Icc a b, (∫ x in ball (0:X) r, f (s,x)) ≤ C) :
    IntegrableOn (fun x => ∫ s in Icc a b, f (s,x)) (ball (0:X) r) volume ∧
    (∫ x in ball (0:X) r, ∫ s in Icc a b, f (s,x)) ≤ (b-a)*C := by
  have hi : Integrable f
      ((volume.restrict (Icc a b)).prod (volume.restrict (ball (0:X) r))) := by
    rw [Measure.prod_restrict]
    exact (hf.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))).mono_set
      (prod_mono Subset.rfl (ball_subset_closedBall.trans (closedBall_subset_closedBall hr)))
  refine ⟨hi.integral_prod_right,?_⟩
  rw [← integral_prod_symm f hi,integral_prod f hi]
  have hh : IntegrableOn (fun _ : ℝ => C) (Icc a b) volume := integrableOn_const isCompact_Icc.measure_lt_top.ne
  refine (integral_mono_ae hi.integral_prod_left hh
    ((ae_restrict_mem measurableSet_Icc).mono h)).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Icc_of_le hab,smul_eq_mul]

end Curvature.Registration.TiltedK
