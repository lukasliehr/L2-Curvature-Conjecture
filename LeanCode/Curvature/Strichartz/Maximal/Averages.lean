import Curvature.Strichartz.Maximal.Conventions
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Centred averages of locally integrable functions

For `st:strichartz-abs-a:maximal-function` and
`st:strichartz-abs-a:averages`, define the centred maximal function
by extended integrals over all positive real radii. To move the
centre of a ball use dominated convergence away from its null sphere.
The values on each individual ball depend only on the input class.
-/

open Filter MeasureTheory Metric Set Module
open scoped ENNReal Topology
noncomputable section

namespace Curvature.Strichartz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f g : E → ℂ} {r : ℝ}

def average (f : E → ℂ) (r : ℝ) (x : E) : ℝ≥0∞ :=
  (∫⁻ y in ball x r, ‖f y‖ₑ) / volume (ball x r)

def maximal (f : E → ℂ) (x : E) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ _ : 0 < r, average f r x

theorem average_congr (he : f =ᵐ[volume] g) (r : ℝ) : average f r = average g r := by
  funext x
  exact congrArg (· / volume (ball x r)) (lintegral_congr_ae (ae_restrict_of_ae (he.fun_comp (fun a : ℂ => ‖a‖ₑ))))

theorem maximal_congr (he : f =ᵐ[volume] g) : maximal f = maximal g := by
  funext x
  exact iSup_congr fun r => iSup_congr fun _ => congrFun (average_congr he r) x

theorem average_le (f : E → ℂ) (hr : 0 < r) (x : E) :
    average f r x ≤ maximal f x := le_iSup₂_of_le r hr le_rfl

theorem on_ball (f : E → ℂ) (hr : 0 < r) (x : E) :
    (∫⁻ y in ball x r, ‖f y‖ₑ) ≤ maximal f x * volume (ball x r) :=
  (ENNReal.div_le_iff (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne).mp (average_le f hr x)

theorem integral_continuous [Nontrivial E] (hf : LocallyIntegrable f volume) (r : ℝ) :
    Continuous (fun x => ∫ y in ball x r, ‖f y‖) := by
  let F (y : E) := ‖f y‖
  let G (x : E) := (ball x r).indicator F
  have he (x : E) : (∫ y in ball x r, ‖f y‖) = ∫ y, G x y :=
    (integral_indicator measurableSet_ball).symm
  simp_rw [he]
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hi : Integrable ((closedBall x (r+1)).indicator F) :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (hf.integrableOn_isCompact (isCompact_closedBall x (r+1))).norm
  refine continuousAt_of_dominated (F := G)
    (.of_forall fun z => hf.aestronglyMeasurable.norm.indicator measurableSet_ball) ?_ hi ?_
  · filter_upwards [ball_mem_nhds x one_pos] with z hz
    refine .of_forall fun y => ?_
    unfold G
    by_cases hy : y ∈ ball z r
    · have h : y ∈ closedBall x (r+1) :=
        mem_closedBall.mpr ((dist_triangle y z x).trans (add_le_add (mem_ball.mp hy).le
          (mem_ball.mp hz).le))
      rw [indicator_of_mem hy,indicator_of_mem h,Real.norm_of_nonneg (norm_nonneg _)]
    rw [indicator_of_notMem hy,norm_zero]
    exact indicator_nonneg (fun _ _ => norm_nonneg _) _
  · have hn : ∀ᵐ y ∂(volume : Measure E), dist y x ≠ r :=
      ae_iff.mpr (by simpa only [not_not,Metric.sphere] using Measure.addHaar_sphere volume x r)
    filter_upwards [hn] with y hy
    have hc : ContinuousAt (fun z => dist y z) x := continuousAt_const.dist continuousAt_id
    refine continuousAt_const.congr_of_eventuallyEq (f := fun _ => G x y) ?_
    rcases lt_or_gt_of_ne hy with h|h
    · filter_upwards [hc.eventually (gt_mem_nhds h)] with z hz
      exact (indicator_of_mem (mem_ball.mpr hz) F).trans (indicator_of_mem (mem_ball.mpr h) F).symm
    filter_upwards [hc.eventually (lt_mem_nhds h)] with z hz
    exact (indicator_of_notMem (mt mem_ball.mp (not_lt.mpr hz.le)) F).trans
      (indicator_of_notMem (mt mem_ball.mp h.not_gt) F).symm

variable [Nontrivial E]

theorem average_eq (hf : LocallyIntegrable f volume) (hr : 0 < r) (x : E) :
    average f r x = ENNReal.ofReal ((∫ y in ball x r, ‖f y‖) /
      (omega E * r ^ finrank ℝ E)) := by
  have hi := (hf.integrableOn_isCompact (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  have hω := omega_pos E
  rw [average,ball_volume x hr,ENNReal.ofReal_div_of_pos (by positivity),
    ofReal_integral_eq_lintegral_ofReal hi.norm (.of_forall fun _ => norm_nonneg _)]
  simp only [ofReal_norm]

theorem average_finite (hf : LocallyIntegrable f volume) (hr : 0 < r) (x : E) :
    average f r x < ⊤ := (average_eq hf hr x).trans_lt ENNReal.ofReal_lt_top

theorem average_continuous (hf : LocallyIntegrable f volume) (hr : 0 < r) :
    Continuous (average f r) :=
  (ENNReal.continuous_ofReal.comp ((integral_continuous hf r).div_const _)).congr
    fun x => (average_eq hf hr x).symm

theorem maximal_lsc (hf : LocallyIntegrable f volume) : LowerSemicontinuous (maximal f) :=
  lowerSemicontinuous_biSup fun _ hr => (average_continuous hf hr).lowerSemicontinuous

theorem superlevel_open (hf : LocallyIntegrable f volume) (t : ℝ≥0∞) :
    IsOpen {x | t < maximal f x} :=
  (maximal_lsc hf).isOpen_preimage t

theorem maximal_measurable (hf : LocallyIntegrable f volume) : Measurable (maximal f) :=
  (maximal_lsc hf).measurable

omit [Nontrivial E] in
theorem maximal_add (hf : LocallyIntegrable f volume) (g : E → ℂ) (x : E) :
    maximal (f+g) x ≤ maximal f x + maximal g x := by
  refine iSup₂_le fun r hr => ?_
  apply (ENNReal.div_le_iff (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne).mpr
  rw [add_mul]
  refine le_trans (lintegral_mono (fun y => enorm_add_le (f y) (g y))) ?_
  rw [lintegral_add_left' hf.aestronglyMeasurable.restrict.enorm]
  exact add_le_add (on_ball f hr x) (on_ball g hr x)

omit [Nontrivial E] in
theorem maximal_bound {c : ℝ≥0∞} (hf : ∀ᵐ y ∂volume, ‖f y‖ₑ ≤ c) (x : E) :
    maximal f x ≤ c := by
  refine iSup₂_le fun r hr => ?_
  apply (ENNReal.div_le_iff (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne).mpr
  exact (lintegral_mono_ae (ae_restrict_of_ae hf)).trans_eq (setLIntegral_const _ _)

end Curvature.Strichartz
