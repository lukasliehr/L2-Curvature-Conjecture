import Curvature.Graph.Heights.Translation.Measure
import Curvature.Harmonic.FixedChart.Compact

/-!
# Strong L⁴ convergence under shrinking label translations

For a fixed field approximate by a compact smooth test. The uniform
Jacobian estimate bounds the difference of the transported fields.
The test itself converges uniformly on the ball. No differentiability
of the given L⁴ representative is required.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Graph.Heights.Ball
open WaveAtlas (Layout Selection CollarParameters)
open Labels (Index label working)
variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace X Y]
    {p : CollarParameters} {E : Layout Y p.r p.R p.N} {S : Selection p E} {i : Index S}
    (P : Ball S i) {h x : X}

open scoped Distributions
variable {V : Type*} [NormedAddCommGroup V] {f : X → V}

theorem move_uniform_four (hf : UniformContinuous f) :
    Tendsto (fun h => eLpNorm (f ∘ P.move h - f) 4 P.μ) (𝓝 0) (𝓝 0) := by
  apply Harmonic.FixedChart.uniform_eLpNorm
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp hf ε hε
  filter_upwards [P.small_nhds,Metric.tendstoUniformly_iff.mp P.move_uniform δ hδ] with h _ hh x _
  exact hu (hh x)

theorem translated_error (hh : P.small h) (hf : MemLp f 4 P.μ)
    {g : X → V} (hg : MemLp g 4 P.μ) :
    eLpNorm (f ∘ P.move h - f) 4 P.μ ≤
      pullCost * eLpNorm (g-f) 4 P.μ + (eLpNorm (g ∘ P.move h - g) 4 P.μ + eLpNorm (g-f) 4 P.μ) := by
  have hm := (P.move_pull hh (hf.sub hg)).1
  have hm' := ((P.move_pull hh hg).1.sub hg)
  have he : f ∘ P.move h - f = (f-g) ∘ P.move h + ((g ∘ P.move h - g) + (g-f)) := by
    funext x
    simp only [Function.comp_apply,Pi.sub_apply,Pi.add_apply]
    abel
  rw [he]
  refine (eLpNorm_add_le hm.1 (hm'.add (hg.sub hf)).1 (by norm_num)).trans
    (add_le_add ?_ (eLpNorm_add_le hm'.1 (hg.sub hf).1 (by norm_num)))
  rw [eLpNorm_sub_comm g f]
  exact (P.move_pull hh (hf.sub hg)).2

variable [NormedSpace ℝ V]

theorem move_tendsto (hf : MemLp f 4 P.μ) :
    Tendsto (fun h => eLpNorm (f ∘ P.move h - f) 4 P.μ) (𝓝 0) (𝓝 0) := by
  obtain ⟨φ,hφ⟩ := l4_density (Ω := P.O) hf
  let b (m) := eLpNorm (⇑(φ m) - f) 4 P.μ
  have hlim : Tendsto (fun m => pullCost * b m + b m) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using
      (ENNReal.Tendsto.const_mul hφ (.inr pullCost_finite)).add hφ
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  obtain ⟨m,hm⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  have hg : MemLp (⇑(φ m)) 4 P.μ :=
    (φ m).continuous.memLp_of_hasCompactSupport (φ m).hasCompactSupport
  have hu := P.move_uniform_four ((φ m).hasCompactSupport.uniformContinuous_of_continuous
    (φ m).continuous)
  have ht := (tendsto_const_nhds (x := pullCost * b m)).add
    (hu.add (tendsto_const_nhds (x := b m)))
  rw [zero_add] at ht
  filter_upwards [P.small_nhds,ht.eventually (gt_mem_nhds hm)] with h hh hl
  exact (P.translated_error hh hf hg).trans hl.le

end Curvature.Graph.Heights.Ball
