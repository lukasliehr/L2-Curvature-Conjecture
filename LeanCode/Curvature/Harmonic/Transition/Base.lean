import Curvature.Harmonic.Transition.Base.Ordered
import Curvature.Harmonic.FixedChart.Compact

/-!
# Initial H² convergence for a scalar chart difference

Step 2 of `st:fd019-2:atlas`. Apply the interior estimate twice. The
first application gives bounded second derivatives on an intermediate
ball. Interpolation there makes the first derivatives small, so that
the second application gives convergence on the requested ball.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Transition

open Sobolev Extension.Ball.Density
open Sobolev.Ball (region size size_nonneg)
open FixedChart (MetricField Strong measure)

variable {U : Set X} {c : X} {r R C : ℝ} {w : ℕ → Scalar} {A : ℕ → MetricField}

open Sobolev.Ball (Q Q_le_sum size_sum gradient_le_Q interpolation)
open Base (ordered interior strong_zero size_zero small_two)

private theorem gradient_bounded (hb : ∀ n, ∀ x ∈ ball c R, ‖fderiv ℝ (w n) x‖ ≤ C) :
    ∃ B : ℝ, ∀ n, size (region c R) (D₁ (w n)) ≤ B := by
  let μ := measure c R
  let M := Real.sqrt 3 * |C|
  have hm : μ univ ^ (2:ℝ≥0∞).toReal⁻¹ ≠ ⊤ := by
    refine ENNReal.rpow_ne_top_of_nonneg (by positivity) ?_
    change volume.restrict (ball c R) univ ≠ ⊤
    rw [Measure.restrict_apply_univ]
    exact measure_ball_lt_top.ne
  refine ⟨_, fun n => ENNReal.toReal_mono (ENNReal.mul_ne_top hm ENNReal.ofReal_ne_top)
    (eLpNorm_le_of_ae_bound (C := M) ?_)⟩
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have he (i : Fin 3) : ‖D₁ (w n) x i‖ ≤ |C| := by
    have h := (fderiv ℝ (w n) x).le_opNorm (axis i)
    rw [norm_axis, mul_one] at h
    exact h.trans ((hb n x hx).trans (le_abs_self _))
  apply le_of_sq_le_sq _ (by unfold M; positivity)
  rw [gradient_norm_sq, show M = _ from rfl, mul_pow, Real.sq_sqrt (by norm_num)]
  calc
    _ ≤ ∑ _ : Fin 3, |C| ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (he i) _
    _ = _ := by simp

private theorem gradient_zero (hr : 0 < r)
    (hd : ∀ n, OrderedData (region c r) 2 2 (w n) (D₁ (w n)) (D₂ (w n)))
    (ht : Tendsto (fun n => size (region c r) (w n)) atTop (𝓝 0))
    {B : ℝ} (hb : ∀ᶠ n in atTop, Q (region c r) 2 (w n) (D₁ (w n)) (D₂ (w n)) ≤ B) :
    Strong (measure c r) 2 (fun n => D₁ (w n)) 0 := by
  have hs := (ht.sqrt.const_mul (Real.sqrt (Sobolev.Ball.M₀ * Sobolev.Ball.A r))).mul_const
    (Real.sqrt B)
  rw [Real.sqrt_zero, mul_zero, zero_mul] at hs
  refine strong_zero (fun n => (hd n).first)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
      (.of_forall fun _ => size_nonneg _ _) ?_)
  filter_upwards [hb] with n hn
  exact (gradient_le_Q le_rfl).trans ((interpolation hr (hd n)).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))

theorem base (ho : IsOpen U) (hr : 0 < r) (hrR : r < R) (hc : Metric.closedBall c R ⊆ U)
    (hw : ∀ n, ContDiffOn ℝ ∞ (w n) U) (ha : ∀ n, ContDiffOn ℝ ∞ (A n) U)
    (hA : ∀ n, ∀ x ∈ U, ‖A n x - 1‖ ≤ 1 / 2)
    (ht : TendstoUniformlyOn w 0 atTop U)
    (hb : ∀ n, ∀ x ∈ U, ‖fderiv ℝ (w n) x‖ ≤ C)
    (hf : Small (ball c R) 2 (fun n => principal (A n) (w n))) :
    Small (ball c r) 2 w := by
  obtain ⟨s,hrs,hsR⟩ := exists_between hrR
  have hs := hr.trans hrs
  have hu {t : ℝ} (h : t ≤ R) : ball c t ⊆ U :=
    (ball_subset_ball h).trans (ball_subset_closedBall.trans hc)
  have hd {t : ℝ} (h : t ≤ R) (n) :=
    ordered ho ((closedBall_subset_closedBall h).trans hc) (hw n)
  have hw₀ {t : ℝ} (h : t ≤ R) : Strong (measure c t) 2 w 0 :=
    ⟨fun n => (hd h n).value, MemLp.zero, FixedChart.uniform_eLpNorm (ht.mono (hu h)) 2⟩
  have hf₀ : Strong (measure c R) 2 (fun n => principal (A n) (w n)) 0 := hf [] (by simp)
  have hi {t t' : ℝ} (ht : 0 < t) (htt' : t < t') (h : t' ≤ R) (n : ℕ) :=
    interior ht htt' ((hw n).mono (hu h)) ((ha n).mono (hu h))
      (fun x hx => hA n x (hu h hx)) (hd h n)
  obtain ⟨B,hB⟩ := gradient_bounded (c := c) (R := R) (C := C) (w := w)
    (fun n x hx => hb n x (hu le_rfl hx))
  obtain ⟨B',hB'⟩ := gradient_bounded (c := c) (R := s) (C := C) (w := w)
    (fun n x hx => hb n x (hu hsR.le hx))
  have hs₀ := size_zero (hw₀ hsR.le)
  have hQ : ∀ᶠ n in atTop,
      Q (region c s) 2 (w n) (D₁ (w n)) (D₂ (w n)) ≤
        1 + B' + InteriorHessian.constant (R-s) * (1 + (1 + B)) := by
    filter_upwards [hs₀.eventually (gt_mem_nhds zero_lt_one),
      (size_zero (hw₀ le_rfl)).eventually (gt_mem_nhds zero_lt_one),
      (size_zero hf₀).eventually (gt_mem_nhds zero_lt_one)] with n h₁ h₂ h₃
    refine (Q_le_sum (hd hsR.le n)).trans ?_
    rw [size_sum (hd hsR.le n), if_pos (by decide : 1 ≤ 2), if_pos le_rfl]
    exact add_le_add (add_le_add h₁.le (hB' n))
      ((hi hs hsR le_rfl n).trans (mul_le_mul_of_nonneg_left
        (add_le_add h₃.le (add_le_add h₂.le (hB n))) (InteriorHessian.constant_pos _).le))
  have hg := gradient_zero hs (hd hsR.le) hs₀ hQ
  have hμ := Measure.restrict_mono_set (volume : Measure X) (ball_subset_ball (x := c) hsR.le)
  have hlim := ((size_zero (hf₀.mono_measure hμ)).add (hs₀.add (size_zero hg))).const_mul
    (InteriorHessian.constant (s-r))
  rw [zero_add, zero_add, mul_zero] at hlim
  refine small_two (fun n => (hw n).mono (hu hrR.le)) (hw₀ hrR.le)
    (hg.mono_measure (Measure.restrict_mono_set _ (ball_subset_ball hrs.le)))
    (strong_zero (fun n => (hd hrR.le n).second) ?_)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => size_nonneg _ _) (hi hr hrs hsR.le)

end Curvature.Harmonic.Transition
