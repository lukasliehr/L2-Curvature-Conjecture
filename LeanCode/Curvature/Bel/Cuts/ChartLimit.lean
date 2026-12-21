import Curvature.Bel.Cuts.ChartLimit.Integral
import Curvature.Bel.Cuts.ChartLimit.Pointwise

/-!
# The one-chart face limit

Lemma 19.30 (`st:fd021-1:chart-limit`). The upper sequence is the
original sequence for a selected index. For an unselected index its
amplitude is nonnegative, so replacing all other cutoff factors by
one on the limiting face gives the required upper bound, including
coincident zero levels.
-/

open Filter MeasureTheory Set
open scoped Topology ContDiff

noncomputable section

namespace Curvature.Bel.Cuts.ChartLimit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Profile) (S : Set ι) (i : ι)
    {U K : Set ChartPoint} {a : ChartPoint → ℝ} {g : ι → ChartPoint → ℝ}

/-- Take `U = Ioo (-ε) ε ×ˢ Y` in the face coordinates. Compact support
inside the chart is expressed relative to that open set. -/
theorem chart_limit (hU : IsOpen U) (ha : ContinuousOn a U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hs : ∀ p ∈ U, p ∉ K → a p = 0)
    (hg : ∀ j, j ≠ i → ContinuousOn (g j) U)
    (hd : ∀ j, j ≠ i → ∀ p ∈ U, g j p = 0 → DifferentiableAt ℝ (g j) p)
    (hn : i ∉ S → ∀ p ∈ U, 0 ≤ a p)
    (hnull : i ∈ S → ∀ j ∈ S, j ≠ i → volume {y ∈ Z U g i | g j (0,y) = 0} = 0) :
    ∃ T : ℕ → ℝ, (∀ m, (∫ p, integrand P S i U a g m p) ≤ T m) ∧
      Tendsto T atTop (𝓝 (∫ y in Z U g i, a (0,y))) ∧
      (i ∈ S → ∀ m, T m = ∫ p, integrand P S i U a g m p) := by
  obtain ⟨b,hb,hb'⟩ := majorant P S i ha hK hKU hs
  have hm (m) := (measurable_upper P S i hU ha hg m).aestronglyMeasurable (μ := volume)
  have hdom (m) : ∀ᵐ p ∂volume, ‖upper P S i U a g m p‖ ≤ b p := by
    filter_upwards with p
    rw [Real.norm_eq_abs]
    exact (abs_upper_le_main P S i m p).trans (hb' m p)
  refine ⟨fun m => ∫ p, upper P S i U a g m p,fun m =>
    integral_mono (integrable P S i hU ha hK hKU hs hg m) (hb.mono' (hm m) (hdom m))
      (integrand_le P S i hn m),?_,fun hi m => ?_⟩
  · have ht := tendsto_integral_of_dominated_convergence b hm hb hdom
      (upper_tendsto P S i hU ha hK hKU hs hg hd hnull)
    have he : (∫ p : ChartPoint, deriv P.θ p.1 *
        (Z U g i).indicator (fun y => a (0,y)) p.2) = ∫ y in Z U g i, a (0,y) := by
      rw [Measure.volume_eq_prod,integral_prod_mul,P.integral,one_mul,
        integral_indicator (measurable_Z i hU hg)]
    rwa [he] at ht
  · dsimp only
    rw [upper_selected _ _ _ _ _ _ hi]

end Curvature.Bel.Cuts.ChartLimit
