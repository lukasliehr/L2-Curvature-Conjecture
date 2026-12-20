import Curvature.Harmonic.FixedChart.Equation
import Curvature.Harmonic.FixedChart.Glue
import Curvature.Harmonic.FixedChart.Hessian
import Curvature.Harmonic.FixedChart.Inverse
import Curvature.Harmonic.FixedChart.Ordered
import Curvature.Harmonic.FixedChart.Passage

/-!
# Strong convergence in a common harmonic chart

Proposition 17.24 (`sc:harmonic:strong-fixed-chart`). First recover the
Hessians on smaller balls by comparing two members of the sequence.
The pointwise equations for the limit use the very same weak arrays
obtained by this Cauchy argument.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Harmonic.FixedChart
open Sobolev.Ball (region)
open Extension.Ball.Density RicciCoordinates

variable {c : Point} {r ρ ε : ℝ} {g : ℕ → MetricField} {u : MetricField}

/-- The fixed chart hypotheses with the sum of the three ordered norms. -/
structure Sequence (c : Point) (ρ ε : ℝ) (g : ℕ → MetricField) : Prop where
  radius : 0 < ρ
  positive : 0 < ε
  small : ε < 1 / 10
  smooth : ∀ n, ContDiffOn ℝ ∞ (g n) (ball c ρ)
  comparable : ∀ n, Comparable (region c ρ) (Real.exp ε) (g n)
  harmonic : ∀ n, ∀ x ∈ ball c ρ, ∀ j, gauge (g n) j x = 0
  bounded : ∀ r, 0 < r → r < ρ → BoundedH₂ c r g
  decay : ∀ r, 0 < r → r < ρ →
    Tendsto (fun n => eLpNorm (ricci (g n)) 2 (measure c r)) atTop (𝓝 0)

/-- For smooth fields the L² data in `BoundedH₂` are already
available on the interior balls. Only the bound is an assumption. -/
theorem bounded_of_smooth (hs : ∀ n, ContDiffOn ℝ ∞ (g n) (ball c ρ))
    (hr : r < ρ) (hb : ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ n,
      orderedSize (region c r) 2 2 (g n) (D₁ (g n)) (D₂ (g n)) ≤ C) :
    BoundedH₂ c r g := ⟨fun n => ordered_of_smooth (hs n) hr,hb⟩

theorem Sequence.subseq (s : Sequence c ρ ε g) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    Sequence c ρ ε (g ∘ σ) := by
  refine ⟨s.radius,s.positive,s.small,fun n => s.smooth (σ n),fun n => s.comparable (σ n),
    fun n => s.harmonic (σ n),fun r hr h => ?_,fun r hr h => (s.decay r hr h).comp hσ.tendsto_atTop⟩
  obtain ⟨C,hC,hb⟩ := (s.bounded r hr h).bound
  exact ⟨fun n => (s.bounded r hr h).data (σ n),C,hC,fun n => hb (σ n)⟩

theorem Sequence.strong_ricci (s : Sequence c ρ ε g) (hr : 0 < r) (h : r < ρ) :
    Strong (measure c r) 2 (fun n => ricci (g n)) 0 := by
  refine ⟨fun n => ricci_mem (s.comparable n) (s.smooth n) h, MemLp.zero,?_⟩
  simpa only [sub_zero] using s.decay r hr h

theorem Sequence.equation (s : Sequence c ρ ε g) (h : r < ρ) (n : ℕ) :
    ∀ᵐ x ∂measure c r, InteriorHessian.contract (g n x)⁻¹ (D₂ (g n) x) =
      (-2:ℝ) • ricci (g n) x + (2:ℝ) • Q (g n x)⁻¹ (fun i => D₁ (g n) x i) :=
  (ae_restrict_mem measurableSet_ball).mono fun _ hx =>
    ordered_equation (s.comparable n) (s.smooth n) (s.harmonic n) (ball_subset_ball h.le hx)

theorem Sequence.cauchy (s : Sequence c ρ ε g)
    (ht : ∀ r, 0 < r → r < ρ → TendstoUniformlyOn g u atTop (ball c r))
    (hr : 0 < r) (hrρ : r < ρ) :
    CauchyIn (measure c r) 2 (fun n => D₂ (g n)) := by
  obtain ⟨R,hrR,hRρ⟩ := exists_between hrρ
  have hR := hr.trans hrR
  have hu := comparable_limit s.comparable ht
  have hA := inverse_strong s.comparable hu hRρ (ht R hR hRρ)
  have hc := (metric_strong s.comparable hu hRρ (ht R hR hRρ) 2).cauchy (by norm_num)
  have hd := s.bounded R hR hRρ
  obtain ⟨h₂,h₄⟩ := hd.first_cauchy hR hc
  obtain ⟨P,hP⟩ := h₄.exists_strong (by norm_num)
  have hQ := (hA.quadratic hP).cauchy (by norm_num)
  have hp := principal_cauchy hd hA hQ (s.strong_ricci hR hRρ) (s.equation hRρ)
  refine hd.second_cauchy (A := fun n x => (g n x)⁻¹) hr hrR
    (fun n => (s.smooth n).mono (ball_subset_ball hRρ.le)) ?_ ?_ hc h₂ hp
  · exact fun n i j => ((hA.mem n).continuousLinearMap_comp (coord i j)).1.aemeasurable
  · exact fun n => (ae_restrict_mem measurableSet_ball).mono fun _ hx =>
      inverse_small (s.comparable n) s.positive s.small (ball_subset_ball hRρ.le hx)

/-- All smaller balls use the same representatives. The convergence
statement is given in the extended norm, with finite constituent norms. -/
def Converges (c : Point) (ρ : ℝ) (g : ℕ → MetricField) (u : MetricField) : Prop :=
  ∃ (P : Point → Grad) (T : Point → Hess),
    OrderedJets (region c ρ) u (fun x i => P x i) (fun x i j => T x i j) ∧
    ∀ r, 0 < r → r < ρ → JetLimit c r g u P T ∧
      TendstoUniformlyOn g u atTop (ball c r) ∧
      Tendsto (fun n => eLpNorm (g n - u) ⊤ (measure c r) +
        orderedSize (region c r) 2 2 (g n - u) (D₁ (g n) - P) (D₂ (g n) - T)) atTop (𝓝 0)

theorem Sequence.limit (s : Sequence c ρ ε g)
    (ht : ∀ r, 0 < r → r < ρ → TendstoUniformlyOn g u atTop (ball c r)) :
    WeakHarmonicRicciFlat (region c ρ) (Real.exp ε) u ∧ Converges c ρ g u := by
  have hu := comparable_limit s.comparable ht
  have hm (r) (hr : 0 < r) (h : r < ρ) := metric_strong s.comparable hu h (ht r hr h) 2
  have hF (r) (hr : 0 < r) (h : r < ρ) := (s.bounded r hr h).first_cauchy hr
    ((hm r hr h).cauchy (by norm_num))
  obtain ⟨P,T,hw,hJ⟩ := jet_limit s.radius s.bounded hm (fun r hr h => (hF r hr h).1)
    (fun _ => s.cauchy ht)
  refine ⟨⟨hu,_,_,hw,?_⟩,P,T,hw,fun r hr h => ⟨hJ r hr h,ht r hr h,?_⟩⟩
  · apply ae_ball s.radius
    intro r hr h
    exact limit_equations (inverse_strong s.comparable hu h (ht r hr h)) (hF r hr h).2 (hJ r hr h)
      (s.strong_ricci hr h) (fun n => (ae_restrict_mem measurableSet_ball).mono
        fun x hx => s.harmonic n x (ball_subset_ball h.le hx)) (s.equation h)
  · have hs := (metric_strong s.comparable hu h (ht r hr h) ⊤).tendsto
    have hl := hs.add (((hm r hr h).tendsto.add (hJ r hr h).first.tendsto).add
      (hJ r hr h).second.tendsto)
    simpa only [orderedSize, if_pos (by decide : 1 ≤ 2), if_pos le_rfl, zero_add] using! hl

/-- Proposition 17.24. One subsequence and one weak harmonic Ricci-flat
metric work on every smaller concentric ball. -/
theorem strong_fixed_chart (s : Sequence c ρ ε g) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u : MetricField,
      WeakHarmonicRicciFlat (region c ρ) (Real.exp ε) u ∧ Converges c ρ (g ∘ σ) u := by
  obtain ⟨σ,hσ,u,_,ht⟩ := compact s.radius (fun n => (s.comparable n).continuous)
    (fun r hr h => (s.bounded r hr h).data) (fun r hr h => (s.bounded r hr h).bound)
  exact ⟨σ,hσ,u,(s.subseq hσ).limit ht⟩

end Curvature.Harmonic.FixedChart
