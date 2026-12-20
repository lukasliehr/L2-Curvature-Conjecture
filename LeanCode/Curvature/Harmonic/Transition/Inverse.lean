import Curvature.Harmonic.Transition.Inverse.Calculus
import Curvature.Harmonic.FixedChart.Ordered

/-!
# Strong convergence of the inverse metric and its two ordered derivatives

Step 2 of `st:fd019-2:atlas`. Apply the endpoint estimate on an
intermediate ball so that smoothness on the open outer ball suffices
for membership of every term of the sequence. Use the same restriction
of Euclidean volume for all the products on the inner ball.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.Transition

open Extension.Ball.Density
open Sobolev.Ball (region)
open FixedChart (MetricField Grad Strong measure ordered_of_smooth)
open RicciCoordinates (Metric₂ Mat part Comparable)

variable {s r ρ R Q : ℝ} {g : ℕ → MetricField} {u : MetricField}

private theorem size_mono (h : ρ ≤ R) (u : MetricField) :
    orderedSize (region 0 ρ) 2 2 u (D₁ u) (D₂ u) ≤
      orderedSize (region 0 R) 2 2 u (D₁ u) (D₂ u) := by
  have hm := Measure.restrict_mono_set (volume : Measure X) (ball_subset_ball (x := 0) h)
  simp only [orderedSize, if_pos (by decide : 1 ≤ 2), if_pos le_rfl]
  exact add_le_add (add_le_add (eLpNorm_mono_measure _ hm) (eLpNorm_mono_measure _ hm))
    (eLpNorm_mono_measure _ hm)

private theorem inner_six (hr : 0 < r) (hrρ : r < ρ) (hρ : ρ < R)
    (hu : ContDiffOn ℝ ∞ u (ball 0 R)) :
    MemLp (D₁ u) 6 (measure 0 r) ∧ eLpNorm (D₁ u) 6 (measure 0 r) ≤
      ENNReal.ofReal (endpointConstant ρ) * orderedSize (region 0 R) 2 2 u (D₁ u) (D₂ u) := by
  letI := InteriorHessian.frobeniusInner 3
  obtain ⟨_, _, _, _, hm, h⟩ := endpoint hr hrρ (ordered_of_smooth hu hρ)
  exact ⟨hm, (le_add_right (le_add_left le_rfl)).trans
    (h.trans (mul_le_mul_right (size_mono hρ.le u) _))⟩

private theorem derivatives (hr : 0 < r) (hrR : r < R)
    (hg : ∀ n, ContDiffOn ℝ ∞ (g n) (ball 0 R)) (hu : ContDiffOn ℝ ∞ u (ball 0 R))
    (hsize : Tendsto (fun n => orderedSize (region 0 R) 2 2 (g n - u)
      (D₁ (g n - u)) (D₂ (g n - u))) atTop (𝓝 0)) :
    Strong (measure 0 r) 6 (fun n => D₁ (g n)) (D₁ u) ∧
    Strong (measure 0 r) 2 (fun n => D₂ (g n)) (D₂ u) := by
  obtain ⟨ρ, hrρ, hρ⟩ := exists_between hrR
  have hgc (n) (x) (hx : x ∈ ball 0 r) :=
    (hg n).contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hrR.le hx))
  have huc (x) (hx : x ∈ ball 0 r) :=
    hu.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hrR.le hx))
  constructor
  · refine ⟨fun n => (inner_six hr hrρ hρ (hg n)).1, (inner_six hr hrρ hρ hu).1, ?_⟩
    have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (endpointConstant ρ)) hsize
      (.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
    intro n
    refine le_trans ?_ (inner_six hr hrρ hρ ((hg n).sub hu)).2
    exact (eLpNorm_congr_ae (f := D₁ (g n) - D₁ u) (g := D₁ (g n - u))
      ((ae_restrict_mem measurableSet_ball).mono fun x hx => (D₁_sub (hgc n x hx) (huc x hx)).symm)).le
  · refine ⟨fun n => (ordered_of_smooth (hg n) hrR).second, (ordered_of_smooth hu hrR).second, ?_⟩
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsize (fun _ => zero_le)
    intro n
    apply le_trans _ (size_mono hrR.le (g n - u))
    simp only [orderedSize, if_pos (by decide : 1 ≤ 2), if_pos le_rfl]
    apply le_add_left
    exact (eLpNorm_congr_ae (f := D₂ (g n) - D₂ u) (g := D₂ (g n - u))
      ((ae_restrict_mem measurableSet_ball).mono fun x hx => (D₂_sub (hgc n x hx) (huc x hx)).symm)).le

private theorem as_metric (hr : r < R) (hu : ContDiffOn ℝ ∞ u (ball 0 R))
    (hc : Comparable (region 0 R) Q u) : Metric₂ u (ball 0 r) := by
  have hsub := ball_subset_ball (x := (0:X)) hr.le
  refine ⟨isOpen_ball, ?_, fun _ hx => hc.symmetric _ (hsub hx),
    fun _ hx => (hc.positive _ (hsub hx)).det_pos.ne'⟩
  simpa using contDiffOn_infty.mp (hu.mono hsub) 2

private theorem smooth_inverse (hr : r < R) (hu : ContDiffOn ℝ ∞ u (ball 0 R))
    (hc : Comparable (region 0 R) Q u) :
    ContDiffOn ℝ ∞ (fun x => (u x)⁻¹) (ball 0 r) :=
  (Weighted.matrix_inverse isOpen_ball (by simp) (hu.mono (ball_subset_ball hr.le))
    (as_metric hr hu hc).inv).1

private theorem second_eq (hr : r < R) (hu : ContDiffOn ℝ ∞ u (ball 0 R)) (k i : Fin 3) :
    EqOn (fun x => D₂ u x k i) (part k (part i u)) (ball 0 r) :=
  fun _ hx => (H_apply (hu.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball hr.le hx)))
    (Sobolev.axis k) (Sobolev.axis i)).symm

/-- All estimates refer to the smooth inverse entries themselves on the
same inner ball. In particular there is no extension across its boundary. -/
theorem inverse_convergence (hs : 0 < s) (hg : ∀ n, ContDiffOn ℝ ∞ (g n) (ball 0 (3*s)))
    (hu : ContDiffOn ℝ ∞ u (ball 0 (3*s)))
    (hc : ∀ n, Comparable (region 0 (3*s)) Q (g n)) (hc' : Comparable (region 0 (3*s)) Q u)
    (ht : TendstoUniformlyOn g u atTop (ball 0 (3*s)))
    (hsize : Tendsto (fun n => orderedSize (region 0 (3*s)) 2 2 (g n - u)
      (D₁ (g n - u)) (D₂ (g n - u))) atTop (𝓝 0)) :
    InverseConvergence (ball 0 (2*s)) (fun n x => (g n x)⁻¹) (fun x => (u x)⁻¹) := by
  have hr : 2*s < 3*s := by linarith
  have ht' := ht.mono (ball_subset_ball hr.le)
  have hA := FixedChart.inverse_strong hc hc' hr ht'
  have hg' (n) := as_metric hr (hg n) (hc n)
  have hu' := as_metric hr hu hc'
  obtain ⟨h₁,h₂⟩ := derivatives (by positivity) hr hg hu hsize
  haveI : Fact ((1 : ℝ≥0∞) ≤ 6) := ⟨by norm_num⟩
  letI : IsFiniteMeasure (volume.restrict (ball (0:X) (2*s))) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hF (i : Fin 3) : Strong (measure 0 (2*s)) 6 (fun n => part i (g n)) (part i u) :=
    h₁.comp (PiLp.proj 2 (fun _ : Fin 3 => Mat 3) i)
  have hH (k i : Fin 3) : Strong (measure 0 (2*s)) 2
      (fun n => part k (part i (g n))) (part k (part i u)) := by
    have hv := (h₂.comp (PiLp.proj 2 (fun _ : Fin 3 => Grad) k)).comp
      (PiLp.proj 2 (fun _ : Fin 3 => Mat 3) i)
    exact strong_of_eqOn hv isOpen_ball (fun n => second_eq hr (hg n) k i) (second_eq hr hu k i)
  exact ⟨isOpen_ball, fun n => smooth_inverse hr (hg n) (hc n), smooth_inverse hr hu hc',
    FixedChart.inverse_uniform hc hc' hr ht', hA, first_inverse_strong hg' hu' hA hF,
    second_inverse_strong hg' hu' hA hF hH⟩

end Curvature.Harmonic.Transition
