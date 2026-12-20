import Curvature.Harmonic.GluedMetric.Error.Gram
import Curvature.Extension.Ball.Density.Pointwise

/-!
# Local metric convergence and bounds for the coordinate change

For `st:fd019-3:glued-metric`, restrict the metric convergence to a
compactly contained open patch. The L∞ estimate for the differentiated
Jacobian controls the weight in the first derivative of the error.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.GluedMetric

open Extension.Ball.Density
open FixedChart (MetricField Strong)
open MetricChange (jac smooth_jac error errorSize Data)
open Approximation (euclideanMetric MetricConvergence)
open Transition (strong_of_eqOn)

variable {U : Set X} {s : ℝ} {A B : ℕ → MetricField} {a : MetricField}
    {f : ℕ → X → X} {u : X → X}

theorem restrict_metric (ho : IsOpen U) (hk : IsCompact (closure U))
    (hs : closure U ⊆ ball 0 (2*s)) (hA : ∀ n, ContDiffOn ℝ ∞ (A n) (ball 0 (2*s)))
    (ha : ContDiffOn ℝ ∞ a (ball 0 (2*s))) (hm : MetricConvergence s A a) :
    FieldLimit U 2 A a := by
  have hsub := subset_closure.trans hs
  have hμ := Measure.restrict_mono_set (volume : Measure X) hsub
  have h₁ {v : MetricField} (hv : ContDiffOn ℝ ∞ v (ball 0 (2*s))) :
      MemLp (D₁ v) 2 (volume.restrict U) :=
    mem_inner ho hk hs (fun _ hx => (continuousAt_D₁
      (hv.contDiffAt (isOpen_ball.mem_nhds hx))).continuousWithinAt) _
  have h₂ {v : MetricField} (hv : ContDiffOn ℝ ∞ v (ball 0 (2*s))) :
      MemLp (D₂ v) 2 (volume.restrict U) :=
    mem_inner ho hk hs (fun _ hx => (continuousAt_D₂
      (hv.contDiffAt (isOpen_ball.mem_nhds hx))).continuousWithinAt) _
  have ht := hm.2
  simp only [orderedSize, if_pos (by decide : 1 ≤ 2), if_pos le_rfl] at ht
  have hf (n) (x) (hx : x ∈ U) := (hA n).contDiffAt (isOpen_ball.mem_nhds (hsub hx))
  have hg (x) (hx : x ∈ U) := ha.contDiffAt (isOpen_ball.mem_nhds (hsub hx))
  refine ⟨uniform_inner ho hk hs (fun n => (hA n).continuousOn) ha.continuousOn (hm.1.mono hsub),
    ⟨fun n => h₁ (hA n),h₁ ha,?_⟩,⟨fun n => h₂ (hA n),h₂ ha,?_⟩⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => zero_le) fun n => ?_
    have he : D₁ (A n) - D₁ a =ᵐ[volume.restrict U] D₁ (A n - a) :=
      (ae_restrict_mem ho.measurableSet).mono fun x hx => (D₁_sub (hf n x hx) (hg x hx)).symm
    rw [eLpNorm_congr_ae he]
    exact (eLpNorm_mono_measure _ hμ).trans (le_add_right (le_add_left le_rfl))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => zero_le) fun n => ?_
    have he : D₂ (A n) - D₂ a =ᵐ[volume.restrict U] D₂ (A n - a) :=
      (ae_restrict_mem ho.measurableSet).mono fun x hx => (D₂_sub (hf n x hx) (hg x hx)).symm
    rw [eLpNorm_congr_ae he]
    exact (eLpNorm_mono_measure _ hμ).trans (le_add_left le_rfl)

section Bounds

variable {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {F : ℕ → X → E} {G : X → E}

private theorem norm_bound (h : Strong (volume.restrict U) p F G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, eLpNorm (F n) p (volume.restrict U) ≤ ENNReal.ofReal C := by
  let C := ‖h.limit.toLp G‖ + 1
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [h.tends_toLp.norm.eventually
    (gt_mem_nhds (show ‖h.limit.toLp G‖ < C from lt_add_of_pos_right _ zero_lt_one))] with n hn
  rw [ENNReal.le_ofReal_iff_toReal_le (h.mem n).2.ne hC,← Lp.norm_toLp _ (h.mem n)]
  exact hn.le

private theorem point_bound (ho : IsOpen U) (hc : ∀ n, ContinuousOn (F n) U)
    (h : Strong (volume.restrict U) ⊤ F G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ x ∈ U, ‖F n x‖ ≤ C := by
  obtain ⟨C,hC,hb⟩ := norm_bound h
  exact ⟨C,hC,hb.mono fun n hn _ hx => continuous_bound ho (hc n) hC hn hx⟩

end Bounds

private theorem first_continuous (ho : IsOpen U) {v : X → X} (hv : ContDiffOn ℝ ∞ v U) :
    ContinuousOn (D₁ (jac v)) U :=
  fun _ hx => (continuousAt_D₁ ((smooth_jac ho hv).contDiffAt (ho.mem_nhds hx))).continuousWithinAt

theorem data_on_patch (ho : IsOpen U) (hvol : volume U < ⊤)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U) (hA : ∀ n, ContDiffOn ℝ ∞ (A n) U)
    (hj : FieldLimit U ⊤ (fun n => jac (f n)) (jac u))
    (hi : ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n in atTop, ∀ x ∈ U,
      (fderiv ℝ (f n) x).IsInvertible ∧ ‖(fderiv ℝ (f n) x).inverse‖ ≤ K) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n in atTop, Data U (f n) (A n) K := by
  letI : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hvol.ne
  haveI : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  obtain ⟨K,hK,hi⟩ := hi
  obtain ⟨C,hC,h₀⟩ := point_bound ho (fun n => (smooth_jac ho (hf n)).continuousOn) hj.value
  obtain ⟨B,hB,h₁⟩ := norm_bound (hj.first.mono_exponent (le_top : (4:ℝ≥0∞) ≤ ⊤) (by norm_num))
  obtain ⟨L,hL,h₂⟩ := norm_bound hj.second
  refine ⟨K+C+B+L,by linarith,?_⟩
  filter_upwards [hi,h₀,h₁,h₂] with n h hn hb hl
  refine ⟨ho,hf n,hA n,fun x hx => (h x hx).1,fun x hx => ?_,
    fun x hx => (h x hx).2.trans (by linarith),hb.trans (ENNReal.ofReal_le_ofReal (by linarith)),
    hl.trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  rw [← MetricChange.operator_jac]
  exact (opNorm_le_frobenius _).trans ((hn x hx).trans (by linarith))

private theorem diff_limit (hA : FieldLimit U 2 A a) (hB : FieldLimit U 2 B a)
    (ho : IsOpen U) (ha : ∀ n, ContDiffOn ℝ ∞ (A n) U) (hb : ∀ n, ContDiffOn ℝ ∞ (B n) U) :
    Strong (volume.restrict U) ⊤ (fun n => A n - B n) 0 ∧
    Strong (volume.restrict U) 2 (fun n => D₁ (A n - B n)) 0 ∧
    Strong (volume.restrict U) 2 (fun n => D₂ (A n - B n)) 0 := by
  have he (n) (x) (hx : x ∈ U) := (ha n).contDiffAt (ho.mem_nhds hx)
  have he' (n) (x) (hx : x ∈ U) := (hb n).contDiffAt (ho.mem_nhds hx)
  refine ⟨?_,?_,?_⟩
  · simpa only [sub_self] using! (hA.value.sub hB.value)
  · refine strong_of_eqOn (hA.first.sub hB.first) ho ?_ ?_
    · exact fun n x hx => (D₁_sub (he n x hx) (he' n x hx)).symm
    · exact fun _ _ => sub_self _
  · refine strong_of_eqOn (hA.second.sub hB.second) ho ?_ ?_
    · exact fun n x hx => (D₂_sub (he n x hx) (he' n x hx)).symm
    · exact fun _ _ => sub_self _

/-- Only the differentiated error of order one carries a weight.
The uniform bound on the derivative of the Jacobian suffices for it. -/
theorem error_on_patch (ho : IsOpen U) (hvol : volume U < ⊤)
    (hf : ∀ n, ContDiffOn ℝ ∞ (f n) U) (hu : ContDiffOn ℝ ∞ u U)
    (ha : ∀ n, ContDiffOn ℝ ∞ (A n) U)
    (hj : FieldLimit U ⊤ (fun n => jac (f n)) (jac u))
    (hm : FieldLimit U 2 A (euclideanMetric u)) :
    Tendsto (fun n => errorSize U (error (A n) (f n)) (f n)) atTop (𝓝 0) := by
  obtain ⟨h₀,h₁,h₂⟩ := diff_limit hm (gram_limit ho hvol hf hu hj) ho ha
    (fun n => smooth_gram ho (hf n))
  obtain ⟨C,hC,hb⟩ := point_bound ho (fun n => first_continuous ho (hf n)) hj.first
  have ht := ENNReal.Tendsto.const_mul (a := ‖1+C‖ₑ) h₁.tendsto (.inr (enorm_ne_top))
  have hs := (h₀.tendsto.add ht).add h₂.tendsto
  simp only [sub_zero,mul_zero,add_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [hb] with n hn
  unfold errorSize error
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  rw [← eLpNorm_const_smul]
  apply eLpNorm_mono_ae
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (add_le_add_right (hn x hx) 1) (norm_nonneg _)

end Curvature.Harmonic.GluedMetric
