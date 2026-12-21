import Curvature.Registration.Prefix.Trace.Box
import Curvature.Registration.TiltedK.Moments

/-!
# Fourth powers on a graph of variable time

Lemma 130.14 (`jet:trace`), Step 1. Start the column estimate at the
terminal slice. The same full time interval bounds the increment in
every column, even when the graph meets an endpoint.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology
noncomputable section

namespace Curvature.Registration.JetTrace

open Harmonic (X)
open SpatialCap (times)

variable {r B : ℝ} {q w : ℝ × X → ℝ}

theorem compact_mem {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [T2Space Y] {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    {K : Set Y} (hk : IsCompact K) {f : Y → ℝ} (hf : ContinuousOn f K) (p : ℝ≥0∞) :
    MemLp f p (μ.restrict K) := by
  letI : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable hk.measurableSet) C
    ((ae_restrict_mem hk.measurableSet).mono hC)

theorem box_mem {f : ℝ × X → ℝ}
    (hf : ContinuousOn f (times ×ˢ closedBall (0:X) r)) (p : ℝ≥0∞) :
    MemLp f p (boxMeasure r) := by
  rw [boxMeasure,timeMeasure,ballMeasure,Measure.prod_restrict]
  exact (compact_mem (μ := volume) (isCompact_Icc.prod (isCompact_closedBall _ _)) hf p).mono_measure
    (Measure.restrict_mono_set _ (prod_mono Subset.rfl ball_subset_closedBall))

private theorem sixth_le {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f : Y → ℝ}
    (hf : MemLp f 6 μ) (hB : 0 ≤ B)
    (hu : eLpNorm f 6 μ ≤ ENNReal.ofReal B) :
    (∫ y, ‖f y ^ 3‖^2 ∂μ) ≤ B^6 := by
  have he : lpNorm f 6 μ ^ 6 = ∫ y, ‖f y ^ 3‖^2 ∂μ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.1,
      ← Real.rpow_mul_natCast (integral_nonneg (fun _ => by positivity))]
    norm_num
    apply integral_congr_ae
    filter_upwards with y
    simp [← pow_mul]
  rw [← he,← toReal_eLpNorm hf.1]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal hB hu) _

private theorem second_le {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {f : Y → ℝ}
    (hf : MemLp f 2 μ) (hB : 0 ≤ B) (hu : eLpNorm f 2 μ ≤ ENNReal.ofReal B) :
    (∫ y, ‖f y‖^2 ∂μ) ≤ B^2 := by
  have he : lpNorm f 2 μ ^ 2 = ∫ y, ‖f y‖^2 ∂μ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.1,
      ← Real.rpow_mul_natCast (integral_nonneg (fun _ => by positivity))]
    norm_num
  rw [← he,← toReal_eLpNorm hf.1]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal hB hu) _

theorem graph_fourth (hB : 0 ≤ B)
    (hq : ContinuousOn q (times ×ˢ closedBall (0:X) r))
    (hw : ContinuousOn w (times ×ˢ closedBall (0:X) r))
    (hn : ∀ z, 0 ≤ q z ∧ 0 ≤ w z)
    (he : eLpNorm (fun x => q (0,x)) 4 (ballMeasure r) ≤ ENNReal.ofReal B)
    (h₆ : eLpNorm q 6 (boxMeasure r) ≤ ENNReal.ofReal B)
    (h₂ : eLpNorm w 2 (boxMeasure r) ≤ ENNReal.ofReal B)
    (hd : ∀ x ∈ ball (0:X) r, ∀ t ∈ Ioo (-1:ℝ) 0, ∃ d : ℝ,
      HasDerivAt (fun s => q (s,x)^4) d t ∧ |d| ≤ 4 * q (t,x)^3 * w (t,x))
    {h : X → ℝ} (hh : ContinuousOn h (closedBall 0 r))
    (hm : MapsTo h (closedBall 0 r) times) :
    eLpNorm (fun x => q (h x,x)) 4 (ballMeasure r) ≤ ENNReal.ofReal (2*B) := by
  let μ := ballMeasure r
  let f (z : ℝ × X) := q z ^ 3 * w z
  have h₀ : (0:ℝ) ∈ times := ⟨by norm_num,le_rfl⟩
  have mem (u : X → ℝ) (hu : ContinuousOn u (closedBall 0 r)) : MemLp u 4 μ :=
    (compact_mem (μ := volume) (isCompact_closedBall _ _) hu 4).mono_measure
      (Measure.restrict_mono_set _ ball_subset_closedBall)
  have hc := mem (fun x => q (0,x)) (hq.comp (continuous_const.prodMk continuous_id).continuousOn
    fun _ hx => ⟨h₀,hx⟩)
  have hg := mem (fun x => q (h x,x)) (hq.comp (hh.prodMk continuousOn_id)
    fun _ hx => ⟨hm hx,hx⟩)
  have hbase : (∫ x, q (0,x)^4 ∂μ) ≤ B^4 := by
    rw [← TiltedK.fourth_power hc,← toReal_eLpNorm hc.1]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_le_of_le_ofReal hB he) _
  have hq' := box_mem (hq.pow 3) 2
  have hw' := box_mem hw 2
  have hi : Integrable f (boxMeasure r) := hq'.integrable_mul hw'
  have hb : (∫ z, f z ∂boxMeasure r) ≤ B^4 := by
    obtain ⟨hi',hcs⟩ := Parabolic.integral_cauchy_schwarz hq' hw'
    have hq6 := sixth_le (box_mem hq 6) hB h₆
    have hw2 := second_le hw' hB h₂
    have hs : √(B^6) = B^3 := by rw [show (6:ℕ) = 3*2 from rfl,pow_mul,Real.sqrt_sq (by positivity)]
    refine (integral_mono hi hi' (fun z => ?_)).trans (hcs.trans
      ((mul_le_mul (Real.sqrt_le_sqrt hq6) (Real.sqrt_le_sqrt hw2)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_))
    · change q z ^ 3 * w z ≤ ‖q z ^ 3‖ * ‖w z‖
      rw [← norm_mul]
      exact Real.le_norm_self _
    · rw [hs,Real.sqrt_sq hB]
      ring
  have hcomp : ∀ᵐ x ∂μ, q (h x,x)^4 ≤ q (0,x)^4 + 4*(∫ t, f (t,x) ∂timeMeasure) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hx' := ball_subset_closedBall hx
    have hmap : MapsTo (fun t => (t,x)) times (times ×ˢ closedBall (0:X) r) :=
      fun _ ht => ⟨ht,hx'⟩
    have hq₁ := hq.comp (continuous_id.prodMk continuous_const).continuousOn hmap
    have hw₁ := hw.comp (continuous_id.prodMk continuous_const).continuousOn hmap
    have H := TiltedK.increment (f := fun t => q (t,x)^4)
      (g := fun t => 4*q (t,x)^3*w (t,x)) (hm hx') (hq₁.pow _)
      ((continuousOn_const.mul (hq₁.pow _)).mul hw₁)
      (fun t _ => mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (hn _).1 _)) (hn _).2)
      (hd x hx)
    simp only [mul_assoc,integral_const_mul] at H
    exact H
  have hmain := integral_mono_ae (TiltedK.fourth_integrable hg)
    ((TiltedK.fourth_integrable hc).add (hi.integral_prod_right.const_mul 4)) hcomp
  rw [integral_add' (TiltedK.fourth_integrable hc) (hi.integral_prod_right.const_mul 4),
    integral_const_mul,← integral_prod_symm f hi,← TiltedK.fourth_power hg] at hmain
  rw [ENNReal.le_ofReal_iff_toReal_le hg.2.ne (by positivity),toReal_eLpNorm hg.1]
  apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by positivity)
  linarith only [hmain,hbase,hb,show 0 ≤ B^4 by positivity]

end Curvature.Registration.JetTrace
