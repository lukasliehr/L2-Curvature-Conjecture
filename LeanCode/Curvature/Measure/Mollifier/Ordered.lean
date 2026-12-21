import Curvature.Measure.Mollifier.Compact
import Curvature.Weighted.MetricGradients.Ordered
import Curvature.Harmonic.Spaces

/-!
# Approximation of the full array of ordered partials

Lemma 16.4 (`st:fm016-1:local-mollification`). The smooth and weak
arrays use the same list order. The proof works in arbitrary finite
order, also in order zero, where the empty string gives the value.
-/

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Sobolev.Mollifier

open Green (LocalLp)
open Weighted (X Region StringIndex directions vol ordered)
open Harmonic (Array)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Ω : Region} {K : Set X} {f : X → E} {a : ℕ} (ρ : Mollifier X)
    {α : Type*} {l : Filter α} {r : α → ℝ} {p : ℝ≥0∞}

/-- Classical partial derivatives with their ordered array norm. -/
def classicalArray (a : ℕ) (u : X → E) (x : X) : Array E a :=
  WithLp.toLp 2 fun σ => directional (directions σ) u x

variable {F : X → Array E a}
    (hd : ∀ σ, HasWeakDeriv volume Ω (directions σ) f (fun x => F x σ))
    (hf : LocalLp volume Ω p F) (hp : 1 ≤ p)

include hd hf hp in
theorem commute_array {δ : ℝ} (hδ : 0 < δ) {x : X} (hx : closedBall x (δ*ρ.radius) ⊆ Ω) :
    classicalArray a (ρ.convolve hδ f) x = ρ.convolve hδ F x := by
  have hL := (Green.localLp_one_iff Ω.isOpen).mp (hf.mono_exponent hp)
  have hi := ρ.integrable_kernel hδ hx hL
  refine PiLp.ext fun σ => ?_
  let π := PiLp.proj 2 (𝕜 := ℝ) (fun _ : StringIndex a => E) σ
  refine (ρ.weak_derivative hδ hx (hd σ)).trans ?_
  change (∫ y, (ρ.dilate hδ).density (x-y) • π (F y)) =
    π (∫ y, (ρ.dilate hδ).density (x-y) • F y)
  rw [← π.integral_comp_comm hi]
  simp only [map_smul]

include hd hf hp in
theorem local_mollification (hpt : p < ⊤)
    (hK : K ⊆ Ω) (hk : IsCompact K) (hr : ∀ i, 0 < r i) (hl : Tendsto r l (𝓝 0)) :
    (∀ δ : ℝ, ∀ hδ : 0 < δ, ContDiffOn ℝ ∞ (ρ.convolve hδ f) (ρ.interiorRegion δ Ω) ∧
      EqOn (classicalArray a (ρ.convolve hδ f)) (ρ.convolve hδ F) (ρ.interiorRegion δ Ω)) ∧
    Tendsto (fun i => eLpNorm (classicalArray a (ρ.convolve (hr i) f) - F) p
      (volume.restrict K)) l (𝓝 0) ∧
    ∀ G, ContinuousOn G Ω → F =ᵐ[vol Ω] G →
      TendstoUniformlyOn (fun i => classicalArray a (ρ.convolve (hr i) f)) G l K := by
  have he : ∀ᶠ i in l, EqOn (classicalArray a (ρ.convolve (hr i) f)) (ρ.convolve (hr i) F) K := by
    filter_upwards [ρ.compact_ball hK hk hl] with i hi x hx
    exact ρ.commute_array hd hf hp (hr i) (hi x hx)
  refine ⟨fun δ hδ => ⟨?_,fun _ hx => ρ.commute_array hd hf hp hδ
    (ρ.closedBall_subset_of_mem hx)⟩,?_,?_⟩
  · intro x hx
    exact (ρ.contDiffAt_convolve hδ (ρ.closedBall_subset_of_mem hx)
      (hd default).source).contDiffWithinAt
  · apply (ρ.local_convergence hp hpt hf hK hk hr hl).congr'
    filter_upwards [he] with i hi
    exact eLpNorm_congr_ae ((ae_restrict_mem hk.measurableSet).mono fun x hx =>
      congrArg (· - F x) (hi hx).symm)
  · intro G hc hg
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp
      (ρ.uniform_representative hc hg hK hk hr hl) ε hε,he] with i hi hi'
    intro x hx
    rw [hi' hx]
    exact hi x hx

theorem ordered_convergence {m : ℕ} (hu : Weighted.LocalSobolev Ω m f) (ha : a ≤ m)
    (hK : K ⊆ Ω) (hk : IsCompact K) (hr : ∀ i, 0 < r i) (hl : Tendsto r l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (classicalArray a (ρ.convolve (hr i) f) - ordered Ω a f) 2
      (volume.restrict K)) l (𝓝 0) :=
  (ρ.local_mollification (Weighted.ordered_weak hu ha) (hu.ordered_local ha)
    (by norm_num : (1:ℝ≥0∞) ≤ 2) ENNReal.ofNat_lt_top hK hk hr hl).2.1

end Curvature.Sobolev.Mollifier
