import Curvature.Optical.PlaneEnergy.Hodge.Leaf
import Curvature.Optical.PlaneEnergy.Hodge.Smooth
import Curvature.Optical.PlaneEnergy.Mixed

/-!
# Integrating the plane estimate over the slab

For `st:fd109-2:face-hodge`. The slab measure is the integral in time of
the section areas. The lapse lies between one half and one, so its two
measures compare without a measurability hypothesis on the integrand. The
estimate on one plane is used at almost every time.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Optical.PlaneEnergy

open Sharp (X slab)
open Sharp.Frame (basis SlabField Smooth Regular densityMeasure)
open Planar (Base strip)
open Heat.Plane (Comparable)
open Tensor (metricNorm)

variable {K s : ℝ} (H : PlaneEnergy K s) {r : ℕ} {f : Base → ℝ} {t : ℝ}

theorem slab_restrict (s : ℝ) : slab s = volume.restrict (strip s) := WeightedSlab.slab_eq

theorem strip_measurable (s : ℝ) : MeasurableSet (strip s) :=
  measurableSet_Icc.prod MeasurableSet.univ

theorem ν_ac : H.ν ≪ volume.restrict (strip s) := by
  rw [← slab_restrict]
  exact (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous _ _)

theorem aemeasurable (hf : ContinuousOn f (strip s)) : AEMeasurable f H.ν :=
  (hf.aemeasurable (strip_measurable s)).mono_ac H.ν_ac

theorem mem_ae : ∀ᵐ z ∂H.μ, z ∈ strip s := by
  refine (withDensity_absolutelyContinuous (slab s) _).ae_le ?_
  rw [slab_restrict]
  exact ae_restrict_mem (strip_measurable s)

theorem ν_le : H.ν ≤ H.μ := by
  refine (withDensity_mono (g := 1) (H.mem_ae.mono fun z hz => ?_)).trans_eq withDensity_one
  exact ENNReal.ofReal_le_one.mpr (H.lapse z hz).2

theorem μ_le : H.μ ≤ (2:ℝ≥0∞) • H.ν := by
  rw [ν,densityMeasure,← withDensity_smul' _ _ ENNReal.ofNat_ne_top]
  refine withDensity_one.symm.trans_le (withDensity_mono (H.mem_ae.mono fun z hz => ?_))
  rw [Pi.one_apply,Pi.smul_apply,smul_eq_mul,← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul zero_le_two,← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith only [(H.lapse z hz).1])

theorem density_continuous : ContinuousOn H.J (strip s) :=
  (Sharp.Frame.density_smooth H.P H.metric).continuousOn

theorem area_integral (hf : ContinuousOn f (strip s)) (ht : t ∈ Icc 0 s) :
    ∫⁻ x, ENNReal.ofReal (f (t,x)) ∂H.area t =
      ∫⁻ x, ENNReal.ofReal (H.J (t,x)) * ENNReal.ofReal (f (t,x)) := by
  have hs {u : Base → ℝ} (hu : ContinuousOn u (strip s)) :
      Measurable fun x => ENNReal.ofReal (u (t,x)) :=
    (continuousOn_univ.mp (hu.comp (f := fun x : X => (t,x)) (by fun_prop)
      fun _ hx => ⟨ht,hx⟩)).measurable.ennreal_ofReal
  exact lintegral_withDensity_eq_lintegral_mul _ (hs H.density_continuous) (hs hf)

/-- Tonelli for the slab measure without the lapse. -/
theorem slab_integral (hf : ContinuousOn f (strip s)) :
    ∫⁻ z, ENNReal.ofReal (f z) ∂H.μ =
        ∫⁻ t in Icc 0 s, ∫⁻ x, ENNReal.ofReal (f (t,x)) ∂H.area t ∧
      AEMeasurable (fun t => ∫⁻ x, ENNReal.ofReal (f (t,x)) ∂H.area t)
        (volume.restrict (Icc 0 s)) := by
  have hs {u : Base → ℝ} (hu : ContinuousOn u (strip s)) :
      AEMeasurable (fun z => ENNReal.ofReal (u z)) (slab s) := by
    rw [slab_restrict]
    exact (hu.aemeasurable (strip_measurable s)).ennreal_ofReal
  have hj := hs H.density_continuous
  have hp : AEMeasurable (fun z : ℝ × X => ENNReal.ofReal (H.J z) * ENNReal.ofReal (f z))
    ((Sharp.time s).prod volume) := hj.mul (hs hf)
  have he : ∀ᵐ t ∂volume.restrict (Icc 0 s),
      ∫⁻ x, ENNReal.ofReal (H.J (t,x)) * ENNReal.ofReal (f (t,x)) =
        ∫⁻ x, ENNReal.ofReal (f (t,x)) ∂H.area t :=
    (ae_restrict_mem measurableSet_Icc).mono fun t ht => (H.area_integral hf ht).symm
  have hi : ∫⁻ z, ENNReal.ofReal (f z) ∂H.μ = ∫⁻ z, ENNReal.ofReal (H.J z) *
      ENNReal.ofReal (f z) ∂slab s := lintegral_withDensity_eq_lintegral_mul₀ hj (hs hf)
  refine ⟨hi.trans ?_,(hp.lintegral_prod_right').congr he⟩
  rw [slab,lintegral_prod _ hp,Sharp.time]
  exact lintegral_congr_ae he

end Curvature.Optical.PlaneEnergy
