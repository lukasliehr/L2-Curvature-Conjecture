import Curvature.Registration.Prefix.JetMeasure
import Curvature.Regional.Atoms.Multiplier
import Curvature.SpatialCap.Cut.Restriction
import Curvature.SpatialCap.MeasurableCuts

/-!
# Products in the unweighted face norm

For `jet:flux`, integrate on each closed section before integrating
in time. The terms supported on the sphere are retained, and the
bound applies uniformly even when a section is empty.
-/

open Filter MeasureTheory Metric Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Registration.Prefix.JetFlux
open ScalarRegion (projection)

open SpatialCap (Cylinder Face Region Parameters times)
open Bel (ChartPoint)
open Harmonic (X)

variable {p : Parameters} {C : Cylinder p} (R : Region C) (H : Face C)

theorem restrict_area {s : ℝ} (hs : s ∈ times) :
    (H.area s).restrict (H.cutSection R s) = (H.area s).restrict (R.cut s) := by
  have hm := (H.parameter_continuous s).measurable
  rw [Face.area,Measure.restrict_map hm (H.cut_measurable R s),
    Measure.restrict_map hm (R.cut_measurable s)]
  have he : H.parameter s ⁻¹' H.cutSection R s = H.parameter s ⁻¹' R.cut s := by
    ext x
    exact ⟨fun h => h.2,fun h => ⟨(H.image hs).le (mem_range_self x),h⟩⟩
  rw [he]

theorem face_square {f : ChartPoint → ℝ} (hf : ContinuousOn f R.Ω) :
    eLpNorm f 2 (H.measure.restrict R.Ω) ^ 2 =
      ∫⁻ s in times, eLpNorm (fun x => f (s,x)) 2 ((H.area s).restrict (H.cutSection R s)) ^ 2 := by
  have hm : Measurable (R.Ω.indicator (fun z => ‖f z‖ₑ ^ 2)) :=
    SpatialCap.measurable_mask R.compact.measurableSet (hf.restrict.measurable.enorm.pow_const 2)
  rw [Regional.two_square,← lintegral_indicator R.compact.measurableSet,H.measure_integral hm]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro s hs
  dsimp only
  rw [Regional.two_square,restrict_area R H hs,← lintegral_indicator (R.cut_measurable s)]
  apply lintegral_congr
  intro x
  by_cases hx : (s,x) ∈ R.Ω <;> simp [Region.cut,hx]

def OnSections (f : ChartPoint → ℝ) (A : ℝ≥0∞) :=
  ∀ s ∈ p.window,
    eLpNorm (fun x => f (s,x)) 4 ((H.area s).restrict (H.cutSection R s)) ≤ A

theorem section_product_window {f g : ChartPoint → ℝ} {a b : ℝ≥0∞}
    (hf : ContinuousOn f R.Ω) (hg : ContinuousOn g R.Ω)
    (ha : OnSections R H f a) (hb : OnSections R H g b) :
    eLpNorm (f * g) 2 (H.measure.restrict R.Ω) ^ 2 ≤ (a*b)^2 * ENNReal.ofReal p.ℓ := by
  haveI : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num,by norm_num,by norm_num⟩
  rw [face_square R H (hf.mul hg)]
  have he : (∫⁻ s in times, p.window.indicator (fun _ => (a*b)^2) s) =
      (a*b)^2 * ENNReal.ofReal p.ℓ := by
    rw [setLIntegral_indicator (show MeasurableSet p.window from measurableSet_Icc),
      inter_eq_self_of_subset_left p.window_subset,setLIntegral_const,Parameters.window,Real.volume_Icc]
    simp
  refine le_trans ?_ he.le
  refine setLIntegral_mono' measurableSet_Icc fun s _ => ?_
  by_cases hs : s ∈ p.window
  · rw [indicator_of_mem hs]
    refine pow_le_pow_left₀ zero_le ?_ 2
    have hm : MapsTo (fun x => (s,x)) (H.cutSection R s) R.Ω := fun _ h => h.2
    have hc : ContinuousOn (fun x : X => (s,x)) (H.cutSection R s) :=
      continuousOn_const.prodMk continuousOn_id
    exact (eLpNorm_smul_le_mul_eLpNorm
      ((hg.comp hc hm).aestronglyMeasurable (H.cut_measurable R s))
      ((hf.comp hc hm).aestronglyMeasurable (H.cut_measurable R s))).trans
      (mul_le_mul' (ha s hs) (hb s hs))
  · simp [Face.cutSection,R.cut_empty hs]

theorem section_product {f g : ChartPoint → ℝ} {a b : ℝ≥0∞}
    (hf : ContinuousOn f R.Ω) (hg : ContinuousOn g R.Ω)
    (ha : OnSections R H f a) (hb : OnSections R H g b) :
    eLpNorm (f * g) 2 (H.measure.restrict R.Ω) ≤ a * b :=
  Regional.le_of_square ((section_product_window R H hf hg ha hb).trans
    (mul_le_of_le_one_right zero_le (ENNReal.ofReal_le_one.mpr (by linarith [p.length.2]))))

end Curvature.Registration.Prefix.JetFlux
