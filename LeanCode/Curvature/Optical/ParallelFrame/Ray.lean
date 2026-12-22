import Curvature.Sharp.Setting.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# An everywhere bound on the ray integral

In `st:fd096-1:frame-evolution` the hypothesis on the optical
second form is an essential supremum in the spatial variable.
First use Hölder on the time interval, then continuity of the
integral to recover the estimate at every point of the plane.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Optical.ParallelFrame

open Sharp (X time Q)

variable {s h : ℝ} {f : ℝ × X → ℝ}

theorem ray_continuous (hs : 0 ≤ s)
    (hf : ContinuousOn f (Icc 0 s ×ˢ univ)) :
    Continuous (fun x => ∫ t, f (t,x) ∂time s) := by
  let g (x : X) (t : ℝ) := f (max 0 (min t s),x)
  have hc : Continuous (Function.uncurry g) :=
    hf.comp_continuous (f := fun z : X × ℝ => (max 0 (min z.2 s),z.1))
      (by fun_prop) (fun _ => ⟨⟨le_max_left _ _,max_le hs (min_le_right _ _)⟩,mem_univ _⟩)
  have he (x : X) : (∫ t, f (t,x) ∂time s) = ∫ t in Icc (0:ℝ) s, g x t := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    unfold g
    rw [min_eq_left ht.2,max_eq_right ht.1]
  simp_rw [he]
  exact continuous_parametric_integral_of_continuous hc isCompact_Icc

theorem ray_le (hs : s ∈ Ioc 0 1) (hh : 0 ≤ h) (hf : ContinuousOn f (Icc 0 s ×ˢ univ))
    (hq : Q s f ≤ ENNReal.ofReal h) (x : X) :
    (∫ t, f (t,x) ∂time s) ≤ h := by
  have he : ∀ᵐ y ∂(volume : Measure X),
      eLpNorm (fun t => f (t,y)) 2 (time s) ≤ ENNReal.ofReal h := by
    filter_upwards [enorm_ae_le_eLpNormEssSup
      (fun y => eLpNorm (fun t => f (t,y)) 2 (time s)) volume] with y hy
    rw [enorm_eq_self] at hy
    exact hy.trans hq
  have hb : ∀ᵐ y ∂(volume : Measure X), (∫ t, f (t,y) ∂time s) ≤ h := by
    filter_upwards [he] with y hy
    have hc : ContinuousOn (fun t => f (t,y)) (Icc 0 s) :=
      hf.comp (f := fun t => (t,y)) (continuousOn_id.prodMk continuousOn_const)
        (fun _ ht => ⟨ht,mem_univ _⟩)
    have hm : AEStronglyMeasurable (fun t => f (t,y)) (time s) :=
      hc.aestronglyMeasurable measurableSet_Icc
    have hl := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1:ℝ≥0∞) ≤ 2) hm
    rw [Sharp.time_mass] at hl
    have ht : ENNReal.ofReal s ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hs.2
    have hh' := hl.trans ((mul_le_of_le_one_right zero_le (ENNReal.rpow_le_one ht
      (by norm_num))).trans hy)
    rw [eLpNorm_one_eq_lintegral_enorm] at hh'
    have h₁ := (enorm_integral_le_lintegral_enorm _).trans hh'
    rw [← ofReal_norm,Real.norm_eq_abs,ENNReal.ofReal_le_ofReal_iff hh] at h₁
    exact (le_abs_self _).trans h₁
  have hx := Measure.dense_of_ae hb x
  rwa [(isClosed_le (ray_continuous hs.1.le hf) continuous_const).closure_eq] at hx

variable {L : ℝ} {g : ℝ → ℝ}

theorem increment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u v : ℝ → E} {t : ℝ} (ht : t ∈ Icc 0 s) (hL : 0 ≤ L)
    (hg : ContinuousOn g (Icc 0 s)) (hp : ∀ r ∈ Icc 0 s, 0 ≤ g r)
    (hd : ∀ r ∈ Icc 0 s, HasDerivWithinAt u (v r) (Icc 0 s) r)
    (hv : ContinuousOn v (Icc 0 s))
    (hb : ∀ r ∈ Icc 0 s, ‖v r‖ ≤ L * g r) :
    ‖u t - u 0‖ ≤ L * ∫ r, g r ∂time s := by
  have hi : Icc 0 t ⊆ Icc 0 s := Icc_subset_Icc_right ht.2
  have hu : ContinuousOn u (Icc 0 s) := fun r hr => (hd r hr).continuousWithinAt
  have ha (r) (hr : r ∈ Ioo 0 t) : HasDerivAt u (v r) r := by
    have hm := Ioo_subset_Ioo_right ht.2 hr
    exact (hd r (Ioo_subset_Icc_self hm)).hasDerivAt (Icc_mem_nhds hm.1 hm.2)
  have hvi := (hv.mono hi).intervalIntegrable_of_Icc (μ := volume) ht.1
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (hu.mono hi) ha hvi]
  refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
    ((intervalIntegral.integral_mono_on ht.1 hvi.norm
      (((hg.const_mul L).mono hi).intervalIntegrable_of_Icc ht.1)
      (fun _ hr => hb _ (hi hr))).trans ?_)
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le ht.1]
  apply mul_le_mul_of_nonneg_left _ hL
  exact setIntegral_mono_set (hg.integrableOn_Icc)
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hr => hp _ hr)
    (Eventually.of_forall (fun _ hr => hi (Ioc_subset_Icc_self hr)))

end Curvature.Optical.ParallelFrame
