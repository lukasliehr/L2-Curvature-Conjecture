import Curvature.Measure.BallsDensity.Integral
import Curvature.Measure.BallsDensity.Smooth
import Curvature.Measure.Mollifier.Classical
import Curvature.Sobolev.Multinomial

/-!
# Sobolev approximation on arbitrary Euclidean balls

Part 1, Lemma 4.20 (`st:fourier:balls-density`). The zero integral is
`HasWeakDeriv.integral_eq_zero`. For density the same sequence of global
smooth functions handles all the multi-indices. Its classical derivatives
are weak derivatives on the ball, with finite norms there.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Distributions

namespace Curvature.Sobolev

open BallApprox

variable {d k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {p : ℝ≥0∞} {c : Domain d} {R : ℝ}
    {f : Domain d → E} {G : MultiIndex d → Domain d → E}

omit [CompleteSpace E] in
private theorem ball_derivatives (hf : ContDiff ℝ ∞ f) (α : MultiIndex d) :
    HasWeakPartial (domain c R) α f (directional (coordinateDirections α) f) ∧
    MemLp (directional (coordinateDirections α) f) p (volume.restrict (ball c R)) := by
  refine ⟨hasWeakPartial_of_contDiffOn hf.contDiffOn _, ?_⟩
  have hc := (directional_contDiff hf (coordinateDirections α)).continuous
  obtain ⟨C, hC⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hc.continuousOn
  haveI : IsFiniteMeasure (volume.restrict (ball c R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  apply MemLp.of_bound hc.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using
    hC x (ball_subset_closedBall hx)

/-- Density in the sum of Lᵖ norms, including order zero. The representatives
of the derivatives can be chosen independently on null sets. -/
theorem balls_density (hp : 1 ≤ p) (hpt : p < ⊤) (hR : 0 < R)
    (hf : MemLp f p (volume.restrict (ball c R)))
    (hw : ∀ α, (∑ j, α j) ≤ k → HasWeakPartial (domain c R) α f (G α))
    (hG : ∀ α, (∑ j, α j) ≤ k → MemLp (G α) p (volume.restrict (ball c R))) :
    ∃ F : ℕ → Domain d → E,
      (∀ n, ContDiff ℝ ∞ (F n)) ∧
      (∀ n α, HasWeakPartial (domain c R) α (F n) (directional (coordinateDirections α) (F n)) ∧
        MemLp (directional (coordinateDirections α) (F n)) p (volume.restrict (ball c R))) ∧
      Tendsto (fun n ↦ ∑ α ∈ indices d k,
        eLpNorm (directional (coordinateDirections α) (F n) - G α) p
          (volume.restrict (ball c R))) atTop (𝓝 0) := by
  obtain ⟨ρ, hρ, -⟩ := exists_unit_mollifier (V := Domain d)
  let u := fun n : ℕ ↦ 1 - 1 / (((n+1 : ℕ) : ℝ) + 1)
  have hu (n) : 0 < u n := by
    unfold u
    rw [sub_pos, div_lt_one (by positivity)]
    simp; positivity
  have ht : Tendsto u atTop (𝓝 1) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa only [u, Function.comp_def, sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub h
  have hr (n) : 0 < (1-u n) * R := by unfold u; rw [sub_sub_cancel]; positivity
  let F := fun n ↦ (ρ.convolve (hr n) ((ball c R).indicator f)) ∘ shrink c (u n)
  have hfi := ((memLp_indicator_iff_restrict measurableSet_ball).mpr hf).locallyIntegrable hp
  have hF (n) : ContDiff ℝ ∞ (F n) :=
    (ρ.contDiff_convolve (hr n) hfi).comp (by unfold shrink; fun_prop)
  refine ⟨F, hF, fun n α ↦ ball_derivatives (hF n) α, ?_⟩
  have h := tendsto_finsetSum (a := fun _ ↦ (0 : ℝ≥0∞)) (indices d k)
    (fun α hα ↦ tendsto_directional ρ hρ hp hpt hf (hG α (mem_indices.mp hα))
      (hw α (mem_indices.mp hα)) hu ht hr)
  simpa only [Finset.sum_const_zero] using! h

end Curvature.Sobolev
