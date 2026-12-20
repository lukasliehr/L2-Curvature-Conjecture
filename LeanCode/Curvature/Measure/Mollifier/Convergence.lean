import Curvature.Measure.Mollifier.Translation
import Curvature.Fourier.Background.MixedIntegral
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Lᵖ convergence of mollifications

Part 1, Lemma 4.19 (`sc:fourier:density`), part (c). The product kernel
uses the actual a.e. representative of the input. Translation of a null
set remains null, and the difference kernel has the mixed norm bound
needed for Minkowski.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology Convolution

namespace Curvature.Sobolev.Mollifier

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℝ≥0∞} {f : V → E} (ρ : Mollifier V) {δ : ℝ}

/-- The alternative convolution order isolates a translated difference. -/
theorem convolve_sub (hδ : 0 < δ) (hf : LocallyIntegrable f) (x : V) :
    ρ.convolve hδ f x - f x = ∫ y, (ρ.dilate hδ).density y • (f (x - y) - f x) := by
  let L : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  have hi : Integrable (fun y ↦ (ρ.dilate hδ).density y • f (x-y)) :=
    (ρ.dilate hδ).compact.convolutionExists_left L (ρ.dilate hδ).smooth.continuous hf x
  have he : ρ.convolve hδ f x = ∫ y, (ρ.dilate hδ).density y • f (x-y) :=
    congrFun (convolution_flip L (μ := volume) (f := (ρ.dilate hδ).density) (g := f)) x
  simp_rw [smul_sub]
  rw [integral_sub hi ((ρ.dilate hδ).integrable.smul_const (f x)),
    integral_smul_const, (ρ.dilate hδ).mass, one_smul, he]

/-- A uniform translation estimate on the support of the mollifier
controls the full Lᵖ error with constant one. -/
theorem convolve_sub_le (hδ : 0 < δ) (hp : 1 ≤ p) (hpt : p < ⊤)
    (hf : MemLp f p volume) {ε : ℝ≥0∞} (hε : ε < ⊤)
    (hb : ∀ y : V, ‖y‖ ≤ δ * ρ.radius → eLpNorm ((fun x ↦ f (x-y)) - f) p volume ≤ ε) :
    eLpNorm (ρ.convolve hδ f - f) p volume ≤ ε := by
  let k := (ρ.dilate hδ).density
  let G := fun z : V × V ↦ k z.2 • (f (z.1 - z.2) - f z.1)
  have hc : Continuous (fun z : V × V ↦ k z.2) :=
    (ρ.dilate hδ).smooth.continuous.comp continuous_snd
  have hG : AEStronglyMeasurable G (volume.prod volume) :=
    hc.aestronglyMeasurable.smul
      ((hf.1.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)).sub
        (hf.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))
  have hk (y : V) : ‖k y‖ₑ = ENNReal.ofReal (k y) :=
    Real.enorm_eq_ofReal ((ρ.dilate hδ).nonneg y)
  have hmass : (∫⁻ y, ENNReal.ofReal (k y)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (ρ.dilate hδ).integrable
      (.of_forall (ρ.dilate hδ).nonneg), (ρ.dilate hδ).mass, ENNReal.ofReal_one]
  have hM : Fourier.mixedSize volume volume p G ≤ ε := by
    calc
      _ ≤ ∫⁻ y, ENNReal.ofReal (k y) * ε := by
        apply lintegral_mono
        intro y
        change (∫⁻ x, ‖G (x,y)‖ₑ ^ p.toReal) ^ (1 / p.toReal) ≤ _
        rw [← eLpNorm_eq_lintegral_rpow_enorm_toReal (f := fun x ↦ G (x,y))
          (zero_lt_one.trans_le hp).ne' hpt.ne]
        change eLpNorm (k y • ((fun x ↦ f (x-y)) - f)) p volume ≤ _
        rw [eLpNorm_const_smul, hk]
        by_cases hy : y ∈ tsupport k
        · have hs : ‖y‖ ≤ δ * ρ.radius := by
            simpa [mem_closedBall, Mollifier.dilate] using (ρ.dilate hδ).support hy
          exact mul_le_mul_right (hb y hs) _
        · simp [image_eq_zero_of_notMem_tsupport hy]
      _ = ε := by rw [lintegral_mul_const' ε _ hε.ne, hmass, one_mul]
  have h := Fourier.mixed_integral hp hpt hG (hM.trans_lt hε)
  have he : ρ.convolve hδ f - f = (fun x ↦ ∫ y, G (x,y)) :=
    funext (ρ.convolve_sub hδ (hf.locallyIntegrable hp))
  rw [he]
  exact h.2.2.2.2.2.1.trans (h.2.2.2.2.2.2.1.trans hM)

/-- Positive scales may approach zero along an arbitrary filter. -/
theorem tendsto_convolve (hp : 1 ≤ p) (hpt : p < ⊤) (hf : MemLp f p volume)
    {α : Type*} {l : Filter α} {r : α → ℝ} (hr : ∀ i, 0 < r i)
    (hlim : Tendsto r l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (ρ.convolve (hr i) f - f) p volume) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases ht : ε = ⊤
  · exact .of_forall fun _ ↦ ht.symm ▸ le_top
  have htr := ENNReal.tendsto_nhds_zero.mp (tendsto_translate hp hpt hf) ε hε
  obtain ⟨η, hη, hbound⟩ := Metric.mem_nhds_iff.mp htr
  have h : Tendsto (fun i ↦ r i * ρ.radius) l (𝓝 0) := by simpa using hlim.mul_const ρ.radius
  filter_upwards [h.eventually (gt_mem_nhds hη)] with i hi
  exact ρ.convolve_sub_le (hr i) hp hpt hf (lt_top_iff_ne_top.mpr ht)
    fun y hy ↦ hbound (show y ∈ ball (0 : V) η from by simpa using hy.trans_lt hi)

end Curvature.Sobolev.Mollifier
