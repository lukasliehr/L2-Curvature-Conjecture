import Curvature.Geometry.VolumeEvolution.Chart
import Curvature.Measure.CompactIntegrals

/-!
# Evolution of volume in a normal product

Lemma 10.53 (`st:geometry:volume-evolution-lemma`). The time derivative of
the spatial chart density and its constancy on maximal leaves are
`Data.volume_evolution` and `Data.density_eq`. Here we differentiate the
integral with respect to the transported Riemannian volume itself.
Uniform compact support is needed only inside the chart.
-/

open Filter Set Module MeasureTheory Manifold IsManifold TopologicalSpace
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.NormalFoliation.Data

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℝ E] {I : Opens ℝ}
    [IsManifold 𝓘(ℝ,E) ∞ M] (d : Data (E := E) I M) {χ : OpenPartialHomeomorph M E}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M]

theorem integral_evolution (hχ : χ ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)
    {K : Set E} (hK : IsCompact K) (hs : K ⊆ χ.target) {f : ℝ × E → ℝ}
    (hf : ContDiffOn ℝ 1 f ((I : Set ℝ) ×ˢ χ.target))
    (hz : ∀ s ∈ I, ∀ x ∈ χ.target \ K, f (s,x) = 0)
    {t : ℝ} (ht : t ∈ I) :
    let D := fun x => fderiv ℝ f (t,x) (time E) -
      d.lapseIn χ (t,x) * d.meanIn χ (t,x) * f (t,x)
    Integrable (fun x => f (t,x)) (d.chartVolume b χ t) ∧
    Integrable D (d.chartVolume b χ t) ∧
    HasDerivAt (fun s => ∫ x, f (s,x) ∂d.chartVolume b χ s)
      (∫ x, D x ∂d.chartVolume b χ t) t := by
  intro D
  let J := density b.toBasis (d.spatialIn χ)
  let F := fun z => f z * J z
  have hJ : ContDiffOn ℝ 1 J ((I : Set ℝ) ×ˢ χ.target) :=
    ((d.block ⟨t,ht⟩ hχ).density_smooth b.toBasis).of_le (by simp)
  have hF : ContDiffOn ℝ 1 F ((I : Set ℝ) ×ˢ χ.target) := hf.mul hJ
  have hFz : ∀ s ∈ I, ∀ x ∈ χ.target \ K, F (s,x) = 0 :=
    fun s hu x hx => by simp only [F,hz s hu x hx,zero_mul]
  obtain ⟨h₁,h₂,hd⟩ := compact_time_integral I.isOpen χ.open_target hK hs hF hFz ht
  have he : EqOn (fun x => fderiv ℝ F (t,x) (time E)) (fun x => D x * J (t,x)) χ.target := by
    intro x hx
    have hu := (I.isOpen.prod χ.open_target).mem_nhds (show (t,x) ∈ (I : Set ℝ) ×ˢ χ.target
      from ⟨ht,hx⟩)
    have hdf := time_derivative ((hf.contDiffAt hu).differentiableAt one_ne_zero)
    have hdF := time_derivative ((hF.contDiffAt hu).differentiableAt one_ne_zero)
    refine (hdF.unique (hdf.mul (d.volume_evolution b hχ ht hx))).trans ?_
    dsimp only [D,J]
    ring
  refine ⟨(d.chart_integral b hχ ht _).1.mpr h₁,(d.chart_integral b hχ ht _).1.mpr
    (h₂.congr_fun he χ.open_target.measurableSet),?_⟩
  rw [(d.chart_integral b hχ ht D).2,← setIntegral_congr_fun χ.open_target.measurableSet he]
  exact hd.congr_of_eventuallyEq
    ((I.isOpen.eventually_mem ht).mono fun s hu => (d.chart_integral b hχ hu _).2)

end Curvature.NormalFoliation.Data
