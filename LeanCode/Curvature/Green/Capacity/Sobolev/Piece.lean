import Curvature.Green.Capacity.Core
import Curvature.Green.LogLapse.Chart.Sobolev

/-!
# Sobolev inequality on a single compactly supported piece

For `sc:green:AE-Sobolev`, the metric comparison is required only
on the support of the test. The differential of the extended test
vanishes on the open complement of the chart image of that support.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold
open scoped ENNReal Topology ContDiff Manifold Real
noncomputable section

namespace Curvature.Green.Capacity

open Harmonic (X volumeMeasure)
open Sobolev (classicalGradient S₃ S₃_pos)
local notation "I" => 𝓘(ℝ,X)
local notation "ℝ₀" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]
    {χ : OpenPartialHomeomorph M X} {f : M → ℝ} {Λ : ℝ}

theorem piece_euclidean (ha : χ ∈ maximalAtlas I ∞ M)
    (hf : ContMDiff I ℝ₀ ∞ f) (hk : HasCompactSupport f) (hs : tsupport f ⊆ χ.source) :
    eLpNorm (f ∘ χ.symm) 6 (volume.restrict (χ '' tsupport f)) ≤ ENNReal.ofReal S₃ *
      eLpNorm (Green.entries χ (mvfderiv I f)) 2 (volume.restrict (χ '' tsupport f)) := by
  let v := χ.target.indicator (f ∘ χ.symm)
  obtain ⟨hv,ht,hu⟩ := LogLapse.extend_chart χ.symm (contMDiffOn_symm_of_mem_maximalAtlas ha)
    hf hk hs
  have hc : IsCompact (χ '' tsupport f) := hk.image_of_continuousOn (χ.continuousOn.mono hs)
  have he : tsupport v ⊆ χ '' tsupport f := hu
  have hd : Function.support (classicalGradient v) ⊆ χ '' tsupport f := by
    refine Function.support_subset_iff'.mpr fun y hy => ?_
    have h := fderiv_of_notMem_tsupport (𝕜 := ℝ) (show y ∉ tsupport v from mt (@he y) hy)
    ext i
    simp [classicalGradient,h]
  have hσ : χ '' tsupport f ⊆ χ.target := image_subset_iff.mpr fun _ hy => χ.map_source (hs hy)
  have h₀ : v =ᵐ[volume.restrict (χ '' tsupport f)] f ∘ χ.symm :=
    (ae_restrict_mem hc.measurableSet).mono fun _ hy => indicator_of_mem (hσ hy) _
  have h₁ : classicalGradient v =ᵐ[volume.restrict (χ '' tsupport f)]
      Green.entries χ (mvfderiv I f) := by
    filter_upwards [ae_restrict_mem hc.measurableSet] with y hy
    exact LogLapse.gradient_entries ha hf (hσ hy)
      ((χ.open_target.eventually_mem (hσ hy)).mono fun _ hz => indicator_of_mem hz _)
  rw [← eLpNorm_congr_ae h₀,← eLpNorm_congr_ae h₁,eLpNorm_restrict_eq_of_support_subset hd]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
    (Sobolev.sobolev_three_smooth (contMDiff_iff_contDiff.mp hv |>.of_le (by simp)) ht)

variable [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} (hg : IsRiemannian I g)

theorem piece_sobolev (ha : χ ∈ maximalAtlas I ∞ M)
    (hf : ContMDiff I ℝ₀ ∞ f) (hk : HasCompactSupport f)
    (hc : Comparison g χ (tsupport f) Λ) :
    eLpNorm f 6 (volumeMeasure hg) ≤ ENNReal.ofReal (Λ^(3/2:ℝ) * S₃) *
      eLpNorm (hg.differentialNorm f) 2 (volumeMeasure hg) := by
  have hm := (isClosed_tsupport f).measurableSet.nullMeasurableSet (μ := volumeMeasure hg)
  have hh := (hc.scalar hg ha hm f 6).1
  have hd := (hc.covector_l2 hg ha hm (mvfderiv I f)).2
  rw [show 3/(2*(6:ℝ≥0∞).toReal)=1/4 by norm_num,
    eLpNorm_restrict_eq_of_support_subset (subset_tsupport f)] at hh
  rw [funext (LapseEnergy.energy_length hg f)] at hd
  have he := (piece_euclidean ha hf hk hc.source).trans
    (mul_le_mul_right (hd.trans (mul_le_mul_right
      (eLpNorm_mono_measure _ Measure.restrict_le_self) _)) _)
  refine (hh.trans (mul_le_mul_right he _)).trans_eq ?_
  have hΛ := hc.positive
  have hw : Λ^(1/4:ℝ) * (S₃ * Λ^(5/4:ℝ)) = Λ^(3/2:ℝ) * S₃ := by
    rw [mul_left_comm,← Real.rpow_add hΛ,show (1/4:ℝ)+5/4 = 3/2 by norm_num,mul_comm]
  rw [← hw,ENNReal.ofReal_mul (Real.rpow_nonneg hΛ.le _),
    ENNReal.ofReal_mul S₃_pos.le,mul_assoc,mul_assoc]

end Curvature.Green.Capacity
