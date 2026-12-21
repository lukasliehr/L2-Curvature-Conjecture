import Curvature.Graph.WeakCoordinates.Product
import Curvature.Harmonic.FixedChart.Products
import Curvature.Geometry.HarmonicBackground.Integration

/-!
# Compact change-of-variables bounds

For `st:fm030-1:weak-coordinates`, the absolute determinant of the
inverse is bounded on the image of each compact set in the source.
One bound therefore works for every representative and all members
of an approximating sequence.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Graph
open Sobolev
open Green (LocalLp)
open Harmonic.FixedChart (Strong)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℝ≥0∞} {Ω : Opens X} {f g : X → E}
    {A : X → X →L[ℝ] E} {H : X → X →L[ℝ] X →L[ℝ] E}
    {P : OpenPartialHomeomorph X X} {η : X → ℝ} {K : Set X}

theorem compact_image (hk : IsCompact K) (hK : K ⊆ P.source) :
    IsCompact (P '' K) ∧ P '' K ⊆ P.target :=
  ⟨hk.image_of_continuousOn (P.continuousOn.mono hK),image_subset_iff.mpr
    fun _ hx => P.map_source (hK hx)⟩

theorem compact_map_bound (hi : ContDiffOn ℝ 1 P.symm P.target)
    (hk : IsCompact K) (hK : K ⊆ P.source) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ (volume.restrict K).map P ≤ C • volume.restrict (P '' K) := by
  obtain ⟨hc,hs⟩ := compact_image hk hK
  have hd : ContinuousOn (fun y => (fderiv ℝ P.symm y).det) P.target :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hi.continuousOn_fderiv_of_isOpen P.open_target le_rfl)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn (hd.mono hs)
  refine ⟨ENNReal.ofReal C,ENNReal.ofReal_ne_top,Measure.le_iff.mpr fun S hS => ?_⟩
  have he : P ⁻¹' S ∩ K = P.symm '' (S ∩ P '' K) := by
    ext x
    constructor
    · exact fun h => ⟨P x,⟨h.1,mem_image_of_mem P h.2⟩,P.left_inv (hK h.2)⟩
    rintro ⟨y,⟨hy,⟨x,hx,rfl⟩⟩,rfl⟩
    rw [P.left_inv (hK hx)]
    exact ⟨hy,hx⟩
  have hm : AEMeasurable P (volume.restrict K) := (P.continuousOn.mono hK).aemeasurable hk.measurableSet
  rw [Measure.map_apply_of_aemeasurable hm hS,Measure.restrict_apply' hk.measurableSet,he,
    Measure.smul_apply,Measure.restrict_apply hS,smul_eq_mul]
  have hsub : S ∩ P '' K ⊆ P.target := inter_subset_right.trans hs
  have h := HarmonicBackground.open_substitution (m := volume) P.open_target
    (hS.inter hc.measurableSet) hsub (hi.differentiableOn one_ne_zero) P.symm.injOn
    (fun _ => 1)
  simp only [setLIntegral_const,one_mul,mul_one] at h
  rw [h,← setLIntegral_const]
  refine setLIntegral_mono' (hS.inter hc.measurableSet) fun x hx => ?_
  exact ENNReal.ofReal_le_ofReal (by simpa only [Real.norm_eq_abs] using hC x hx.2)

omit [NormedSpace ℝ E] in
theorem compact_pull_bound (hi : ContDiffOn ℝ 1 P.symm P.target)
    (hk : IsCompact K) (hK : K ⊆ P.source) (p : ℝ≥0∞) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {u : X → E}, MemLp u p (volume.restrict (P '' K)) →
      MemLp (u ∘ P) p (volume.restrict K) ∧
      eLpNorm (u ∘ P) p (volume.restrict K) ≤ C * eLpNorm u p (volume.restrict (P '' K)) := by
  obtain ⟨B,hB,hmap⟩ := compact_map_bound hi hk hK
  refine ⟨B ^ (1 / p).toReal,ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hB,?_⟩
  intro u hu
  have hm : AEMeasurable P (volume.restrict K) := (P.continuousOn.mono hK).aemeasurable hk.measurableSet
  have hh := (hu.smul_measure hB).mono_measure hmap
  refine ⟨hh.comp_of_map hm,?_⟩
  rw [← eLpNorm_map_measure hh.1 hm]
  exact (eLpNorm_mono_measure u hmap).trans (eLpNorm_smul_measure_le _ _ _ _)

omit [NormedSpace ℝ E] in
theorem local_comp (hi : ContDiffOn ℝ 1 P.symm P.target)
    (hf : LocalLp volume P.target p f) : LocalLp volume P.source p (f ∘ P) := by
  intro K hK hk
  obtain ⟨hc,hs⟩ := compact_image hk hK
  obtain ⟨_,_,hb⟩ := compact_pull_bound (E := E) hi hk hK p
  exact (hb (hf _ hs hc)).1

omit [NormedSpace ℝ E] in
theorem strong_comp {u : ℕ → X → E}
    (hi : ContDiffOn ℝ 1 P.symm P.target) (hk : IsCompact K) (hK : K ⊆ P.source)
    (hf : Strong (volume.restrict (P '' K)) p u f) :
    Strong (volume.restrict K) p (fun n => u n ∘ P) (f ∘ P) := by
  obtain ⟨C,hC,hb⟩ := compact_pull_bound (E := E) hi hk hK p
  have ht := ENNReal.Tendsto.const_mul hf.tendsto (.inr hC)
  rw [mul_zero] at ht
  exact ⟨fun n => (hb (hf.mem n)).1,(hb hf.limit).1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => zero_le) fun n => (hb ((hf.mem n).sub hf.limit)).2⟩

theorem strong_smul {u : ℕ → X → E} {μ : Measure X}
    (hf : Strong μ p u f) (hη : MemLp η ⊤ μ) :
    Strong μ p (fun n x => η x • u n x) (fun x => η x • f x) := by
  have ht := ENNReal.Tendsto.const_mul hf.tendsto (.inr hη.eLpNorm_ne_top)
  rw [mul_zero] at ht
  refine ⟨fun n => (hf.mem n).smul hη,hf.limit.smul hη,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => zero_le) fun n => ?_⟩
  have he : (fun x => η x • u n x) - (fun x => η x • f x) = η • (u n - f) := by
    funext x
    simp [smul_sub]
  rw [he]
  exact eLpNorm_smul_le_mul_eLpNorm ((hf.mem n).sub hf.limit).1 hη.1

end Curvature.Graph
