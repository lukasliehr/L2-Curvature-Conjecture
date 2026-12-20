import Curvature.Harmonic.FixedChart.Gradient

/-!
# Cauchy Hessians on a smaller ball

For `sc:harmonic:strong-fixed-chart`, apply the small-perturbation
estimate to the differences on a larger ball. The coefficient is
always that of the first member of the pair. The constant depends
only on the gap between the two radii.
-/

open Filter MeasureTheory Metric
open scoped ENNReal Topology ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.FixedChart
open Sobolev Extension.Ball.Density RicciCoordinates
open Sobolev.Ball (region size)
open InteriorHessian (contract constant)

variable {c : Point} {r R : ℝ} {g A : ℕ → MetricField}

private theorem toReal_zero {u : ℕ × ℕ → ℝ≥0∞} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun ij => (u ij).toReal) atTop (𝓝 0) := by
  simpa only [Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hu

private theorem restrict_memLp {E : Type*} [NormedAddCommGroup E] {u : Point → E}
    (hu : MemLp u 2 (measure c R)) (hrR : r < R) : MemLp u 2 (measure c r) :=
  hu.mono_measure (Measure.restrict_mono_set _ (ball_subset_ball hrR.le))

/-- Only the contracted Hessian difference is assumed small on the
larger ball. The full ordered Hessian is Cauchy on the smaller ball. -/
theorem BoundedH₂.second_cauchy (h : BoundedH₂ c R g) (hr : 0 < r) (hrR : r < R)
    (hs : ∀ n, ContDiffOn ℝ ∞ (g n) (ball c R))
    (hm : ∀ n i j, AEMeasurable (fun x => A n x i j) (measure c R))
    (ha : ∀ n, ∀ᵐ x ∂measure c R, ‖A n x - 1‖ ≤ 1 / 2)
    (hc : CauchyIn (measure c R) 2 g)
    (hd : CauchyIn (measure c R) 2 (fun n => D₁ (g n)))
    (hp : Tendsto (fun ij : ℕ × ℕ => eLpNorm (fun x =>
      contract (A ij.1 x) (D₂ (g ij.1) x - D₂ (g ij.2) x)) 2 (measure c R)) atTop (𝓝 0)) :
    CauchyIn (measure c r) 2 (fun n => D₂ (g n)) := by
  have ht (n : ℕ) : MemLp (D₂ (g n)) 2 (measure c r) :=
    restrict_memLp (h.data n).second hrR
  refine ⟨ht,?_⟩
  apply (ENNReal.tendsto_toReal_zero_iff fun ij : ℕ × ℕ => ((ht ij.1).sub (ht ij.2)).2.ne).mp
  have hb := ((toReal_zero hp).add ((toReal_zero hc.tendsto).add
    (toReal_zero hd.tendsto))).const_mul (constant (R-r))
  rw [zero_add, zero_add, mul_zero] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
    (fun _ => ENNReal.toReal_nonneg)
  intro ij
  letI := InteriorHessian.frobeniusInner 3
  have hw := h.difference ij.1 ij.2
  have h₁ : OrderedData (region c R) 1 2 (g ij.1 - g ij.2) (D₁ (g ij.1) - D₁ (g ij.2))
      (D₂ (g ij.1) - D₂ (g ij.2)) :=
    ⟨hw.value,hw.first,hw.second,fun _ => hw.gradient (by decide),fun _ => hw.hessian le_rfl⟩
  have he := (InteriorHessian.estimate (w := g ij.1 - g ij.2) hr hrR (hm ij.1) (ha ij.1)
    ((hs ij.1).sub (hs ij.2)) hw).2
  rw [Sobolev.Ball.size_sum h₁, if_pos le_rfl, if_neg (by decide : ¬2 ≤ 1), add_zero] at he
  exact he

end Curvature.Harmonic.FixedChart
