import Curvature.Showcase.Data.Metric
import Curvature.Harmonic.TensorComparison
import Curvature.Introduction.Size

/-!
# Volume, `L²` norms and volume radius of the showcase

The volume of the showcase is any measure with the density `√det(gᵢⱼ)` in the preferred charts. The
volume measure of the library has this density in every smooth chart, and countably many preferred
charts cover the manifold, so the two measures agree. The `L²` norm and the volume radius follow.
-/

open Set Filter MeasureTheory Manifold Bundle
open scoped ContDiff ENNReal Topology

noncomputable section

universe u

namespace Curvature.Showcase

local notation "𝓘₃" => 𝓘(ℝ, E3)

variable {S : Type u} [TopologicalSpace S] [ChartedSpace E3 S] [IsManifold 𝓘₃ ∞ S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (g : Metric S) (h : IsRiemannian 𝓘₃ g.inner)

/-- The defining property of the volume of the showcase. -/
theorem volumeMeasure_chart (x : S) {B : Set S} (hB : B ⊆ (chartAt E3 x).source)
    (hm : MeasurableSet B) : Harmonic.volumeMeasure h B =
      ∫⁻ y in chartAt E3 x '' B, .ofReal √(comp (chartAt E3 x) g.inner y).det :=
  Harmonic.volume_chart_sqrt_det h (IsManifold.chart_mem_maximalAtlas x) hm hB

theorem vol_eq : vol g = Harmonic.volumeMeasure h := by
  have he : ∃ μ : Measure S, ∀ x, ∀ B ⊆ (chartAt E3 x).source, MeasurableSet B →
      μ B = ∫⁻ y in chartAt E3 x '' B, .ofReal √(comp (chartAt E3 x) g.inner y).det :=
    ⟨_, fun x _ hB hm => volumeMeasure_chart g h x hB hm⟩
  refine measure_ext_of_open_cover (fun x : S => (chartAt E3 x).open_source)
    (iUnion_eq_univ_iff.mpr fun x => ⟨x, mem_chart_source E3 x⟩) fun x B hm hB => ?_
  exact (Classical.epsilon_spec he x B hB hm).trans (volumeMeasure_chart g h x hB hm).symm

theorem volumeRadius_eq : volumeRadius g = Curvature.volumeRadius h 1 := by
  simp only [volumeRadius, Curvature.volumeRadius, vol_eq g h, dist_eq g h]
  refine iInf_congr fun p => le_antisymm (le_iInf fun ρ => ?_) (le_iInf₂ fun r hr => ?_)
  · have he := ENNReal.ofReal_pow ρ.2.1.le 3
    exact (iInf₂_le ρ.val.toNNReal
      ⟨Real.toNNReal_pos.mpr ρ.2.1,Real.toNNReal_le_one.mpr ρ.2.2⟩).trans_eq (by rw [he]; rfl)
  · refine (iInf_le _ ⟨(r : ℝ),hr.1,hr.2⟩).trans_eq ?_
    simp only [ENNReal.ofReal_pow r.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact congrArg (fun B : Set S => Harmonic.volumeMeasure h B / (r : ℝ≥0∞) ^ 3)
      (Set.ext fun y => by simp [IsRiemannian.spatialBall])

/-- The `L²` norm of the showcase in terms of the volume measure of the library. -/
theorem L2_eq (F : S → ℝ) :
    L2 g F = (∫⁻ x, ENNReal.ofReal (F x) ∂Harmonic.volumeMeasure h) ^ (1 / 2 : ℝ) := by
  rw [L2, vol_eq g h]

/-- The `L²` norm of a tensor field with the given squared length. -/
theorem L2_eq_tensorL2 {q : ℕ} (F : Tensor.Field Harmonic.X S 0 q) {f : S → ℝ}
    (hf : ∀ x, f x = h.tensorNorm (F x) ^ 2) : L2 g f = h.tensorL2 F := by
  simp only [L2_eq g h, h.tensorL2_formula, hf]

end Curvature.Showcase
