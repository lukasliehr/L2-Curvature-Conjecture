import Curvature.Harmonic.FixedChart.Compact
import Curvature.Harmonic.FixedChart.Basic

/-!
# Comparison and inverse matrices in a fixed chart

In `sc:harmonic:strong-fixed-chart` the pointwise quadratic bounds
pass to the continuous limit. They give a uniform estimate on
differences of inverses and the Frobenius threshold needed for
`sc:harmonic:interior-H2`.
-/

open Filter Metric Set MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius Topology ENNReal
noncomputable section

namespace Curvature.Harmonic.FixedChart

open Sobolev (Domain)
open Sobolev.Ball (region)
open RicciCoordinates (Mat Region₃ Comparable)

variable {c x : Domain 3} {r ρ ε Λ : ℝ} {Ω : Region₃}
    {g : ℕ → Domain 3 → Mat 3} {u w : Domain 3 → Mat 3}

/-- Pointwise symmetry and both form inequalities persist with the same Λ. -/
theorem comparable_limit (h : ∀ n, Comparable (region c ρ) Λ (g n))
    (ht : ∀ r, 0 < r → r < ρ → TendstoUniformlyOn g u atTop (ball c r)) :
    Comparable (region c ρ) Λ u := by
  have hc (x) (hx : x ∈ ball c ρ) :
      ContinuousAt u x ∧ Tendsto (fun n => g n x) atTop (𝓝 (u x)) := by
    obtain ⟨r,hxr,hrρ⟩ := exists_between (mem_ball.mp hx)
    have hu := ht r (dist_nonneg.trans_lt hxr) hrρ
    have hc := hu.continuousOn (Eventually.frequently (.of_forall fun n =>
      (h n).continuous.mono (ball_subset_ball hrρ.le)))
    exact ⟨hc.continuousAt (isOpen_ball.mem_nhds (mem_ball.mpr hxr)),hu.tendsto_at hxr⟩
  refine ⟨(h 0).lower,fun x hx => (hc x hx).1.continuousWithinAt,?_,?_⟩
  · intro x hx
    have he (i j : Fin 3) : Tendsto (fun n => g n x i j) atTop (𝓝 (u x i j)) :=
      ((RicciCoordinates.coord i j).continuous.tendsto _).comp (hc x hx).2
    exact Matrix.IsSymm.ext fun i j => tendsto_nhds_unique_of_eventuallyEq
      (he j i) (he i j) (.of_forall fun n => ((h n).symmetric x hx).apply i j)
  · intro x hx v
    have hq : Continuous (fun A : Mat 3 => v.ofLp ⬝ᵥ A *ᵥ v.ofLp) :=
      continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
    have hv := (hq.tendsto _).comp (hc x hx).2
    exact ⟨ge_of_tendsto' hv fun n => ((h n).bounds x hx v).1,
      le_of_tendsto' hv fun n => ((h n).bounds x hx v).2⟩

theorem inverse_distance (hu : Comparable Ω Λ u) (hw : Comparable Ω Λ w) (hx : x ∈ Ω) :
    dist (u x)⁻¹ (w x)⁻¹ ≤ dist (u x) (w x) * (Real.sqrt 3 * Λ)^2 := by
  have ha := (u x).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (hu.positive x hx).det_pos.ne')
  have hb := (w x).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (hw.positive x hx).det_pos.ne')
  have hΛ := zero_lt_one.trans_le hu.lower
  rw [dist_eq_norm, Matrix.inv_sub_inv (iff_of_true ha hb), dist_comm, dist_eq_norm]
  refine (Matrix.frobenius_norm_mul _ _).trans ?_
  refine (mul_le_mul ((Matrix.frobenius_norm_mul _ _).trans
    (mul_le_mul_of_nonneg_right (hu.inverse_estimate hx) (norm_nonneg _)))
    (hw.inverse_estimate hx) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem inverse_uniform (h : ∀ n, Comparable (region c ρ) Λ (g n))
    (hu : Comparable (region c ρ) Λ u) (hr : r < ρ)
    (ht : TendstoUniformlyOn g u atTop (ball c r)) :
    TendstoUniformlyOn (fun n x => (g n x)⁻¹) (fun x => (u x)⁻¹) atTop (ball c r) := by
  have hΛ := zero_lt_one.trans_le hu.lower
  have hp : 0 < (Real.sqrt 3 * Λ)^2 := by positivity
  refine Metric.tendstoUniformlyOn_iff.mpr fun δ hδ => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht _ (div_pos hδ hp)] with n hn
  exact fun x hx => (inverse_distance hu (h n) (ball_subset_ball hr.le hx)).trans_lt
    ((lt_div_iff₀ hp).mp (hn x hx))

theorem strong_uniform {E : Type*} [NormedAddCommGroup E]
    {g : ℕ → Domain 3 → E} {u : Domain 3 → E} (h : ∀ n, ContinuousOn (g n) (ball c ρ))
    (hu : ContinuousOn u (ball c ρ)) (hr : r < ρ)
    (ht : TendstoUniformlyOn g u atTop (ball c r)) (p : ℝ≥0∞) :
    Strong (measure c r) p g u := by
  letI : IsFiniteMeasure (measure c r) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hm {v : Domain 3 → E} (hv : ContinuousOn v (ball c ρ)) : MemLp v p (measure c r) := by
    obtain ⟨C,hC⟩ := (isCompact_closedBall c r).exists_bound_of_continuousOn
      (hv.mono (closedBall_subset_ball hr))
    exact MemLp.of_bound ((hv.mono (ball_subset_ball hr.le)).aestronglyMeasurable
      measurableSet_ball) C ((ae_restrict_mem measurableSet_ball).mono
        fun x hx => hC x (ball_subset_closedBall hx))
  exact ⟨fun n => hm (h n), hm hu, uniform_eLpNorm ht p⟩

theorem metric_strong (h : ∀ n, Comparable (region c ρ) Λ (g n))
    (hu : Comparable (region c ρ) Λ u) (hr : r < ρ)
    (ht : TendstoUniformlyOn g u atTop (ball c r)) (p : ℝ≥0∞) :
    Strong (measure c r) p g u :=
  strong_uniform (fun n => (h n).continuous) hu.continuous hr ht p

theorem inverse_strong (h : ∀ n, Comparable (region c ρ) Λ (g n))
    (hu : Comparable (region c ρ) Λ u) (hr : r < ρ)
    (ht : TendstoUniformlyOn g u atTop (ball c r)) :
    Strong (measure c r) ⊤ (fun n x => (g n x)⁻¹) (fun x => (u x)⁻¹) :=
  strong_uniform (fun n => (h n).continuous_inverse) hu.continuous_inverse hr
    (inverse_uniform h hu hr ht) ⊤

/-- The eigenbasis controls the Frobenius distance from the inverse to
the identity. The same bound handles both sides of the spectral interval. -/
theorem inverse_sub_one (h : Comparable Ω Λ u) (hx : x ∈ Ω) :
    ‖(u x)⁻¹ - 1‖ ≤ Real.sqrt 3 * (Λ - 1) := by
  have hp := zero_lt_one.trans_le h.lower
  have hi := inv_pos.mpr hp
  obtain ⟨⟨e,l,hl,-,-,he⟩,_⟩ := positive_matrix_bounds (h.symmetric x hx) hi
    ((inv_le_one_of_one_le₀ h.lower).trans h.lower) (h.bounds x hx)
  have he' (j : Fin 3) : ‖euclideanOperator ((u x)⁻¹ - 1) (e j)‖ ≤ Λ - 1 := by
    have hv : euclideanOperator ((u x)⁻¹ - 1) (e j) = ((l j)⁻¹ - 1) • e j := by
      rw [euclideanOperator_apply, Matrix.sub_mulVec, Matrix.one_mulVec, he, sub_smul, one_smul]
      rfl
    have hj := hi.trans_le (hl j).1
    have hlower : 2 - Λ ≤ Λ⁻¹ := by
      rw [← one_div, le_div_iff₀ hp]
      nlinarith [sq_nonneg (Λ-1)]
    have hb := hlower.trans ((inv_le_inv₀ hp hj).mpr (hl j).2)
    have ht := (inv_le_comm₀ hj hp).mpr (hl j).1
    rw [hv, norm_smul, e.orthonormal.1 j, mul_one, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr h.lower))
  rw [matrix_basis_sum _ e, mul_pow, Real.sq_sqrt (by norm_num)]
  calc
    _ ≤ ∑ _ : Fin 3, (Λ - 1)^2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (he' i) _
    _ = _ := by simp

theorem inverse_small (h : Comparable Ω (Real.exp ε) u)
    (he : 0 < ε) (he' : ε < 1 / 10) (hx : x ∈ Ω) :
    ‖(u x)⁻¹ - 1‖ ≤ 1 / 2 := by
  have hb : Real.exp ε - 1 ≤ 1 / 9 := by
    have h₀ : Real.exp ε ≤ 10/9 := by
      refine (Real.exp_bound_div_one_sub_of_interval he.le (by linarith)).trans ?_
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  have hs : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  exact (inverse_sub_one h hx).trans ((mul_le_mul hs hb (sub_nonneg.mpr h.lower)
    (by norm_num)).trans (by norm_num))

end Curvature.Harmonic.FixedChart
