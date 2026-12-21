import Curvature.Green.LogLapse.Chart.Derivatives

/-!
# Two nested cutoffs for the logarithmic lapse

For `st:global-maximal:lapse-W2`, the volume, the local Sobolev
inequality, and the differential and Laplacian bounds for both
cutoffs share one constant depending only on the radius.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green.LogLapse
open Harmonic (X IsHarmonicChart laplacian)
open Harmonic.LimitNotation (ε₁)
open RadialCutoff (η c₀)
open Extension.Ball.Density (D₁ D₂)

local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [T2Space M] {g : BilinearField I M} {hg : IsRiemannian I g}
    {χ : OpenPartialHomeomorph M X} {p : M} {ρ : ℝ} (hρ : 0 < ρ)
    (hχ : IsHarmonicChart hg p (4*ρ) ε₁ χ)
    (hK : IsCompact (Harmonic.closedBall hg p (4*ρ)))

omit [T2Space M] in
theorem Cutoff.combined {U V : Opens M} {C : ℝ} {b : M → ℝ} (hb : Cutoff hg U V C b) (x : M) :
    hg.differentialNorm b x + |laplacian hg b x| ≤ 2*C := by
  rw [two_mul]
  exact add_le_add (hb.deriv x) (hb.laplace x)

include hρ hχ hK

theorem chart_cutoff {r s : ℝ} (hr : 0 < r) (hd : ρ/2 ≤ s-r) (hs : s ≤ 2*ρ) :
    ∃ b, Cutoff hg (domain χ r) (domain χ s) (chartCost ρ) b := by
  have hrs : r < s := by linarith
  let v := η (0 : X) r s
  obtain ⟨hv,hc,hv',hb,ho,hD⟩ := radial_cutoff (Or.inr rfl) (0:X) hr hrs
  have ht := (ball_subset_ball hs).trans (ball_target hχ hK)
  let b := χ.source.indicator (v ∘ χ)
  obtain ⟨hbs,hbc,hbt⟩ := extend_chart χ (contMDiffOn_of_mem_maximalAtlas hχ.atlas)
    hv.contMDiff hc (hv'.trans ht)
  have he (x : M) (hx : x ∈ χ.source) : v =ᶠ[𝓝 (χ x)] b ∘ χ.symm := by
    filter_upwards [χ.open_target.mem_nhds (χ.map_source hx)] with y hy
    simp only [Function.comp_apply,b,indicator_of_mem (χ.map_target hy),χ.right_inv hy]
  have hsub : tsupport b ⊆ domain χ s :=
    hbt.trans ((image_mono hv').trans (domain_eq χ ht).symm.subset)
  have h0 := zero_le_one.trans (one_le_chartCost ρ)
  obtain ⟨h₁,h₂⟩ := cutoffCost_le hρ hd
  refine ⟨b,hbs,hbc,hsub,fun x => ?_,fun x hx => ?_,fun x => ?_,fun x => ?_⟩
  · by_cases hx : x ∈ χ.source
    · rw [show b x = v (χ x) from indicator_of_mem hx _]
      exact hb _
    · rw [show b x = 0 from indicator_of_notMem hx _]
      exact ⟨le_rfl,zero_le_one⟩
  · rw [show b x = v (χ x) from indicator_of_mem hx.1 _]
    exact ho hx.2
  · by_cases hx : x ∈ tsupport b
    · have hp := (hsub hx).1
      exact (differential_le hχ hbs hp (he x hp)).trans
        ((mul_le_mul_of_nonneg_left (hD (χ x)).1 (Real.sqrt_nonneg _)).trans h₁)
    · rw [hg.differentialNorm_eq_zero hx]
      exact h0
  · by_cases hx : x ∈ tsupport b
    · have hp := (hsub hx).1
      exact (laplacian_le hχ hbs hv hp (he x hp)).trans
        ((mul_le_mul_of_nonneg_left (hD (χ x)).2 (by norm_num : (0:ℝ) ≤ 18)).trans h₂)
    · rw [laplacian_zero hg hbs hx,abs_zero]
      exact h0

theorem outer_cutoff :
    ∃ b, Cutoff hg (domain χ ρ) (domain χ (2*ρ)) (chartCost ρ) b :=
  chart_cutoff hρ hχ hK hρ (by linarith) le_rfl

theorem inner_cutoff :
    ∃ b, Cutoff hg (domain χ (ρ/2)) (domain χ ρ) (chartCost ρ) b :=
  chart_cutoff hρ hχ hK (half_pos hρ) (by linarith) (by linarith)

end Curvature.Green.LogLapse
