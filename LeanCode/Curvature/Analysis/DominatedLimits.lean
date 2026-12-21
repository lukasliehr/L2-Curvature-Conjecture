import Curvature.Fourier.Background.Dominated
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Domination of differences

Part 16, `st:xb-161:dominated-limits`. The hypotheses control only
the differences. One member in the space is enough to place every
other member and the limit in it.
-/

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Curvature.DominatedLimits

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {u : ℕ → X → E} {f : X → E} {g : X → ℝ}

/-- Part (a), for every finite positive exponent. -/
theorem norm_limit {p : ℝ≥0∞} (hp : 0 < p) (hfin : p < ∞)
    (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (hg : Integrable g μ) (hb : ∀ n, ∀ᵐ x ∂μ, ‖u n x - f x‖ ^ p.toReal ≤ g x) :
    (∀ n, MemLp (u n - f) p μ) ∧ Tendsto (fun n => lpNorm (u n - f) p μ) atTop (𝓝 0) ∧
    ((∃ j, MemLp (u j) p μ) → MemLp f p μ ∧ ∀ n, MemLp (u n) p μ) := by
  have hf := aestronglyMeasurable_of_tendsto_ae atTop hu ht
  have hp' := ENNReal.toReal_pos hp.ne' hfin.ne
  let v (n : ℕ) (x : X) := ‖u n x - f x‖ ^ p.toReal
  have hv (n) : AEStronglyMeasurable (v n) μ :=
    (Real.continuous_rpow_const hp'.le).comp_aestronglyMeasurable ((hu n).sub hf).norm
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => v n x) atTop (𝓝 0) := by
    filter_upwards [ht] with x hx
    have hh := (hx.sub (tendsto_const_nhds (x := f x))).norm
    rw [sub_self,norm_zero] at hh
    exact hh.rpow_const_nhds_zero hp'
  have hbound (n) : ∀ᵐ x ∂μ, ‖v n x‖ ≤ g x :=
    (hb n).mono fun _ he => (Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)).le.trans he
  have hm (n) : MemLp (u n - f) p μ :=
    (integrable_norm_rpow_iff ((hu n).sub hf) hp.ne' hfin.ne).mp (hg.mono' (hv n) (hbound n))
  refine ⟨hm, ?_, ?_⟩
  · have hi : Tendsto (fun n => ∫ x, v n x ∂μ) atTop (𝓝 0) := by
      simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
        (f := fun _ => 0) g hv hg hbound hl
    have he := hi.rpow_const_nhds_zero (inv_pos.mpr hp')
    simp_rw [lpNorm_eq_integral_norm_rpow_toReal hp.ne' hfin.ne ((hu _).sub hf)]
    exact he
  · rintro ⟨j,hj⟩
    have h : MemLp f p μ := by simpa using hj.sub (hm j)
    exact ⟨h,fun n => by simpa using (hm n).add h⟩

/-- Part (b) uses the norm integral of the differences before subtracting
the two Bochner integrals. -/
theorem integral_limit [NormedSpace ℝ E] [CompleteSpace E]
    (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (ht : ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x)))
    (hj : ∃ j, Integrable (u j) μ)
    (hg : Integrable g μ) (hb : ∀ n, ∀ᵐ x ∂μ, ‖u n x - f x‖ ≤ g x) :
    Integrable f μ ∧ (∀ n, Integrable (u n) μ) ∧
    Tendsto (fun n => ∫ x, u n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  have hf := aestronglyMeasurable_of_tendsto_ae atTop hu ht
  have hl : ∀ᵐ x ∂μ, Tendsto (fun n => (u n - f) x) atTop (𝓝 (0 : E)) :=
    ht.mono fun x hx => by simpa using hx.sub (tendsto_const_nhds (x := f x))
  obtain ⟨hd,_,h⟩ := Fourier.dominated_integration
    (u := fun n => u n - f) (f := fun _ => 0) (fun n => (hu n).sub hf) hl hg hb
  obtain ⟨j,hj⟩ := hj
  have hi : Integrable f μ := by simpa using hj.sub (hd j)
  have he (n) : Integrable (u n) μ := by simpa using (hd n).add hi
  refine ⟨hi,he,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  apply squeeze_zero (fun _ => norm_nonneg _) _ h
  intro n
  simpa only [Pi.sub_apply, sub_zero, integral_sub (he n) hi] using
    norm_integral_le_integral_norm (μ := μ) (fun x => u n x - f x)

end Curvature.DominatedLimits
