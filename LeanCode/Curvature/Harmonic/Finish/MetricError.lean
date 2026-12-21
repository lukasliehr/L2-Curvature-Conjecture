import Curvature.Harmonic.Finish.Product.Sobolev
import Curvature.Harmonic.Finish.Coefficient.Gradient
import Curvature.Harmonic.GluedMetric.Error.Gram
import Curvature.Extension.Ball.Density.Pointwise

/-!
# The metric change after harmonic correction

For `st:fd019-3:finish-chart`, the first derivatives of the metric and
Jacobian tend to zero in L⁶ on the radius-three ball. On this fixed
finite-volume domain L⁴ suffices both for the two mixed products in
the differentiated Gram matrix and for the weight in the metric error.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Finish

open Extension.Ball.Density
open FixedChart (MetricField Grad Strong)
open MetricChange (Data jac error errorSize)
open Approximation (euclideanMetric)
open GluedMetric (FieldLimit mem_inner gram_product gram₁ gram₂ row_strong)
open RicciCoordinates (Mat)
open Transition (strong_of_eqOn)

variable {G : ℕ → MetricField} {Y : ℕ → X → X}

private abbrev inner := ball (0 : X) 3

private theorem first_one : D₁ (1 : MetricField) = 0 := by
  ext x i j k
  simp [D₁,first,Pi.one_def]

private theorem second_one : D₂ (1 : MetricField) = 0 := by
  ext x i j k l
  simp [D₂,second,first,Pi.one_def]

private theorem field_limit (hs : ∀ n, ContDiffOn ℝ ∞ (G n) (ball 0 4))
    (h₀ : Tendsto (fun n => eLpNorm (G n - 1) ⊤ (volume.restrict inner)) atTop (𝓝 0))
    (h₁ : Tendsto (fun n => eLpNorm (D₁ (G n)) 6 (volume.restrict inner)) atTop (𝓝 0))
    (h₂ : Tendsto (fun n => eLpNorm (D₂ (G n)) 2 (volume.restrict inner)) atTop (𝓝 0)) :
    FieldLimit inner 4 G 1 := by
  letI : IsFiniteMeasure (volume.restrict inner) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hc : IsCompact (closure inner) := isBounded_ball.isCompact_closure
  have hi : closure inner ⊆ ball (0:X) 4 :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by norm_num))
  have hg (n) : ContinuousOn (D₁ (G n)) (ball 0 4) :=
    fun _ hx => (continuousAt_D₁ ((hs n).contDiffAt (isOpen_ball.mem_nhds hx))).continuousWithinAt
  have hh (n) : ContinuousOn (D₂ (G n)) (ball 0 4) :=
    fun _ hx => (continuousAt_D₂ ((hs n).contDiffAt (isOpen_ball.mem_nhds hx))).continuousWithinAt
  have h₆ : Strong (volume.restrict inner) 6 (fun n => D₁ (G n)) 0 :=
    ⟨fun n => mem_inner isOpen_ball hc hi (hg n) _, MemLp.zero, by simpa only [sub_zero]⟩
  refine ⟨⟨fun n => mem_inner isOpen_ball hc hi (hs n).continuousOn _,memLp_const _,h₀⟩,?_,?_⟩
  · rw [first_one]
    exact h₆.mono_exponent (by norm_num) (by norm_num)
  · rw [second_one]
    exact ⟨fun n => mem_inner isOpen_ball hc hi (hh n) _,MemLp.zero,by simpa only [sub_zero]⟩

private theorem original_limit (hG : ∀ n, ContDiffOn ℝ ∞ (G n) (ball 0 4))
    (hβ : Tendsto (fun n => beta (G n)) atTop (𝓝 0)) : FieldLimit inner 4 G 1 := by
  apply field_limit hG
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hβ
      (fun _ => zero_le) fun n => ?_
    have hμ := Measure.restrict_mono_set (volume : Measure X)
      (ball_subset_ball (x := 0) (by norm_num : (3:ℝ) ≤ 4))
    exact (eLpNorm_mono_measure _ hμ).trans (le_add_left le_rfl)
  · have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal Coefficient.sixFactor) hβ
      (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at ht
    have hμ := Measure.restrict_mono_set (volume : Measure X)
      (ball_subset_ball (x := 0) (by norm_num : (3:ℝ) ≤ 15/4))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => zero_le) fun n => (eLpNorm_mono_measure _ hμ).trans
        (Coefficient.gradient_six (hG n)).2
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hβ
      (fun _ => zero_le) fun n => (Coefficient.first_bounds (by norm_num) (G n)).2.2

private theorem corrected_limit (hY : ∀ n, ContDiff ℝ ∞ (Y n))
    (hJ : Tendsto (fun n => h2 univ (jac (Y n) - 1)) atTop (𝓝 0)) :
    FieldLimit inner 4 (fun n => jac (Y n)) 1 := by
  have hj (n) : ContDiff ℝ ∞ (jac (Y n)) :=
    contDiffOn_univ.mp (MetricChange.smooth_jac isOpen_univ (hY n).contDiffOn)
  have hs (n) : ContDiff ℝ ∞ (jac (Y n) - 1) := (hj n).sub contDiff_const
  have hf := hJ.eventually (gt_mem_nhds ENNReal.zero_lt_top)
  apply field_limit (fun n => (hj n).contDiffOn)
  · have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal Elliptic.C_X) hJ
      (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [hf] with n hn
    letI := InteriorHessian.frobeniusInner 3
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (h2_top (hs n) hn)
  · have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal Sobolev.S₃) hJ
      (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (.of_forall fun _ => zero_le) ?_
    filter_upwards [hf] with n hn
    rw [← D₁_sub_one]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      ((matrix_h2_six (hs n) hn).trans (mul_le_mul_right (h2_second _) _))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hJ
      (fun _ => zero_le) fun n => ?_
    rw [← D₂_sub_one]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (h2_second _)

private theorem gram_limit (hY : ∀ n, ContDiff ℝ ∞ (Y n))
    (h : FieldLimit inner 4 (fun n => jac (Y n)) 1) :
    FieldLimit inner 4 (fun n => euclideanMetric (Y n)) 1 := by
  letI : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  letI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  have hj (n) (x) : ContDiffAt ℝ ∞ (jac (Y n)) x :=
    (MetricChange.smooth_jac isOpen_univ (hY n).contDiffOn).contDiffAt (univ_mem)
  have h₁ (i : Fin 3) : Strong (volume.restrict inner) 4
      (fun n x => D₁ (jac (Y n)) x i) 0 := by
    have hh := h.first
    rw [first_one] at hh
    exact (hh.comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => Mat 3) i)).congr
      (.of_forall fun _ => rfl)
  have h₂ (i j : Fin 3) : Strong (volume.restrict inner) 2
      (fun n x => D₂ (jac (Y n)) x i j) 0 := by
    have hh := h.second
    rw [second_one] at hh
    exact ((hh.comp (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => Grad) i)).comp
      (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => Mat 3) j)).congr (.of_forall fun _ => rfl)
  constructor
  · exact strong_of_eqOn (gram_product h.value h.value) isOpen_ball
      (fun n x _ => (MetricChange.euclideanMetric_eq (Y n) x).symm) (fun _ _ => by simp)
  · rw [first_one]
    refine row_strong fun i => ?_
    exact strong_of_eqOn
      ((gram_product (r := 4) (h₁ i) h.value).add (gram_product h.value (h₁ i))) isOpen_ball
      (fun n x _ => gram₁ (hj n x) i) (fun _ _ => by simp)
  · rw [second_one]
    refine row_strong fun i => row_strong fun j => ?_
    have h₀ := gram_product (r := 2) (h₂ i j) h.value
    have hm := (h₀.add (gram_product (h₁ j) (h₁ i))).add (gram_product (h₁ i) (h₁ j))
    exact strong_of_eqOn (hm.add (gram_product h.value (h₂ i j))) isOpen_ball
      (fun n x _ => gram₂ (hj n x) i j) (fun _ _ => by simp)

private theorem norm_four {E : Type*} [NormedAddCommGroup E] {F : ℕ → X → E}
    (h : Strong (volume.restrict inner) 4 F 0) :
    Strong (volume.restrict inner) 4 (fun n x => ‖F n x‖) 0 := by
  refine ⟨fun n => (h.mem n).norm,MemLp.zero,?_⟩
  simpa only [sub_zero,eLpNorm_norm] using h.tendsto

private theorem weighted_first {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {v : ℕ → X → E} {w : ℕ → X → F}
    (hv : Strong (volume.restrict inner) 4 v 0) (hw : Strong (volume.restrict inner) 4 w 0) :
    Tendsto (fun n => eLpNorm (fun x => (1 + ‖v n x‖) * ‖w n x‖) 2 (volume.restrict inner))
      atTop (𝓝 0) := by
  letI : IsFiniteMeasure (volume.restrict inner) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  letI : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  letI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  have hc : Strong (volume.restrict inner) 4 (fun _ _ => (1:ℝ)) (fun _ => 1) :=
    ⟨fun _ => memLp_const _,memLp_const _,by simp⟩
  have h := (hc.add (norm_four hv)).mul (r := 2) (norm_four hw)
  simpa only [Pi.sub_def,Pi.zero_apply,mul_zero,sub_zero] using h.tendsto

private theorem error_limit (hG : ∀ n, ContDiffOn ℝ ∞ (G n) (ball 0 4))
    (h : FieldLimit inner 4 G 1) (hY : ∀ n, ContDiff ℝ ∞ (Y n))
    (hj : FieldLimit inner 4 (fun n => jac (Y n)) 1) :
    Tendsto (fun n => errorSize inner (error (G n) (Y n)) (Y n)) atTop (𝓝 0) := by
  letI : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hg := gram_limit hY hj
  have ha (n) (x) (hx : x ∈ inner) := (hG n).contDiffAt
    (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num : (3:ℝ) ≤ 4) hx))
  have hb (n) (x) : ContDiffAt ℝ ∞ (euclideanMetric (Y n)) x :=
    (GluedMetric.smooth_gram isOpen_univ (hY n).contDiffOn).contDiffAt univ_mem
  have h₀ : Strong (volume.restrict inner) ⊤ (fun n => error (G n) (Y n)) 0 := by
    simpa only [sub_self] using! (h.value.sub hg.value)
  have h₁ : Strong (volume.restrict inner) 4 (fun n => D₁ (error (G n) (Y n))) 0 :=
    strong_of_eqOn (h.first.sub hg.first) isOpen_ball
      (fun n x hx => (D₁_sub (ha n x hx) (hb n x)).symm) (fun _ _ => sub_self _)
  have h₂ : Strong (volume.restrict inner) 2 (fun n => D₂ (error (G n) (Y n))) 0 :=
    strong_of_eqOn (h.second.sub hg.second) isOpen_ball
      (fun n x hx => (D₂_sub (ha n x hx) (hb n x)).symm) (fun _ _ => sub_self _)
  have hv := hj.first
  rw [first_one] at hv
  simpa only [errorSize,sub_zero,add_zero] using
    (h₀.tendsto.add (weighted_first hv h₁)).add h₂.tendsto

/-- The full sum of the four Jacobian bounds fits the numerical
constant 4, with both derivative terms together eventually at most 1/2. -/
private theorem data_tail (hG : ∀ n, ContDiffOn ℝ ∞ (G n) (ball 0 4))
    (hY : ∀ n, ContDiff ℝ ∞ (Y n))
    (hj : FieldLimit inner 4 (fun n => jac (Y n)) 1)
    (hi : ∀ᶠ n in atTop, ∀ x, (fderiv ℝ (Y n) x).IsInvertible ∧
      ‖fderiv ℝ (Y n) x‖ ≤ 5/4 ∧ ‖(fderiv ℝ (Y n) x).inverse‖ ≤ 4/3) :
    ∀ᶠ n in atTop, Data inner (Y n) (G n) 4 := by
  have ht := hj.first.tendsto.add hj.second.tendsto
  simp only [first_one,second_one,sub_zero,add_zero] at ht
  filter_upwards [hi,ht.eventually (gt_mem_nhds
    (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 1/2)))] with n hn hb
  apply Data.of_sum isOpen_ball (hY n).contDiffOn
    ((hG n).mono (ball_subset_ball (by norm_num : (3:ℝ) ≤ 4))) (fun x _ => (hn x).1)
    (by norm_num)
  have h₀ : (⨆ x ∈ inner, ‖fderiv ℝ (Y n) x‖ₑ) ≤ ENNReal.ofReal (5/4) :=
    iSup₂_le fun x _ => (ofReal_norm _).symm.le.trans (ENNReal.ofReal_le_ofReal (hn x).2.1)
  have h₁ : (⨆ x ∈ inner, ‖(fderiv ℝ (Y n) x).inverse‖ₑ) ≤ ENNReal.ofReal (4/3) :=
    iSup₂_le fun x _ => (ofReal_norm _).symm.le.trans (ENNReal.ofReal_le_ofReal (hn x).2.2)
  rw [add_assoc (_ + _)]
  refine (add_le_add (add_le_add h₀ h₁) hb.le).trans ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem metric_error (hG : ∀ n, ContDiffOn ℝ ∞ (G n) (ball 0 4))
    (hβ : Tendsto (fun n => beta (G n)) atTop (𝓝 0)) (hY : ∀ n, ContDiff ℝ ∞ (Y n))
    (hJ : Tendsto (fun n => h2 univ (jac (Y n) - 1)) atTop (𝓝 0)) :
    Tendsto (fun n => errorSize (ball 0 3) (error (G n) (Y n)) (Y n)) atTop (𝓝 0) :=
  error_limit hG (original_limit hG hβ) hY (corrected_limit hY hJ)

/-- The corrected coordinate changes meet the metric-change hypotheses
with K = 4, and their error sizes tend to zero on the fixed ball. -/
theorem metric_control (hG : ∀ n, ContDiffOn ℝ ∞ (G n) (ball 0 4))
    (hβ : Tendsto (fun n => beta (G n)) atTop (𝓝 0)) (hY : ∀ n, ContDiff ℝ ∞ (Y n))
    (hJ : Tendsto (fun n => h2 univ (jac (Y n) - 1)) atTop (𝓝 0))
    (hi : ∀ᶠ n in atTop, ∀ x, (fderiv ℝ (Y n) x).IsInvertible ∧
      ‖fderiv ℝ (Y n) x‖ ≤ 5/4 ∧ ‖(fderiv ℝ (Y n) x).inverse‖ ≤ 4/3) :
    (∀ᶠ n in atTop, Data (ball 0 3) (Y n) (G n) 4) ∧
      Tendsto (fun n => errorSize (ball 0 3) (error (G n) (Y n)) (Y n)) atTop (𝓝 0) :=
  ⟨data_tail hG hY (corrected_limit hY hJ) hi,metric_error hG hβ hY hJ⟩

end Curvature.Harmonic.Finish
