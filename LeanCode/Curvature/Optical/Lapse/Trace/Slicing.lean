import Curvature.Optical.Lapse.Trace.Line
import Curvature.Optical.Lapse.Interpolation
import Curvature.Measure.ProductVolume

/-!
# Transverse lines and area comparison

For `st:first-optical:connection-lapse:trace`, first use volume
comparison to obtain a common conull set of lines. On each such line
the one-dimensional argument applies simultaneously at every height.
The section and volume constants enter separately.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.Optical.Lapse

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {Φ : ℝ × Y → X} {σ : ℝ → Measure X}
    {f D : X → ℝ} {a b L m q p : ℝ}

theorem finite_lines (hΦ : Measurable Φ) (hv : (volume.prod ν).map Φ ≤ ENNReal.ofReal a • μ)
    (hq : 0 < q) (hf : Measurable f) (hi : eLpNorm f (ENNReal.ofReal q) μ < ⊤) :
    ∀ᵐ y ∂ν, (∫⁻ t : ℝ, ‖f (Φ (t,y))‖ₑ ^ q) < ⊤ := by
  let G (x : X) := ‖f x‖ₑ ^ q
  have hm : Measurable G := hf.enorm.pow_const q
  have hh : (∫⁻ x, G x ∂μ) < ⊤ := by
    have H := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top hi
    rw [ENNReal.toReal_ofReal hq.le] at H
    exact H
  have h := lintegral_mono' hv (le_refl G)
  rw [lintegral_map hm hΦ,lintegral_smul_measure,smul_eq_mul,
    lintegral_prod_symm (fun z => G (Φ z)) (hm.comp hΦ).aemeasurable] at h
  exact ae_lt_top (hm.comp hΦ).lintegral_prod_left'
    (h.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh)).ne

theorem transverse_bound (hΦ : Measurable Φ)
    (hv : (volume.prod ν).map Φ ≤ ENNReal.ofReal a • μ)
    (hs : ∀ t, σ t ≤ ENNReal.ofReal b • ν.map (fun y => Φ (t,y)))
    (hq : 0 < q) (hm : 2 ≤ m) (hL : 0 ≤ L)
    (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (hi : eLpNorm f (ENNReal.ofReal q) μ < ⊤)
    (hD : AEMeasurable D μ)
    (hd : ∀ y, ∃ d : ℝ → ℝ, Continuous d ∧
      ∀ t, HasDerivAt (fun s => f (Φ (s,y))^2) (d t) t ∧
        |d t| ≤ 2 * L * f (Φ (t,y)) * ‖D (Φ (t,y))‖)
    (v : ℝ) :
    (∫⁻ x, ‖f x‖ₑ ^ m ∂σ v) ≤
      ENNReal.ofReal b * (ENNReal.ofReal (m*L) * (ENNReal.ofReal a *
        ∫⁻ x, ‖(‖f x‖^(m-1)) • D x‖ₑ ∂μ)) := by
  let G (x : X) := ‖(‖f x‖^(m-1)) • D x‖ₑ
  have hG : AEMeasurable G μ := ((hf.norm.pow_const _).aemeasurable.smul hD).enorm
  have hp := Measure.absolutelyContinuous_of_le_smul hv
  have ht := lintegral_mono' hv (le_refl G)
  rw [lintegral_map' (hG.mono_ac hp) hΦ.aemeasurable,lintegral_smul_measure,smul_eq_mul,
    lintegral_prod_symm (fun z => G (Φ z)) (hG.comp_quasiMeasurePreserving ⟨hΦ,hp⟩)] at ht
  have hP : Measurable (fun y => Φ (v,y)) := hΦ.comp (measurable_const.prodMk measurable_id)
  have he := lintegral_mono' (hs v) (le_refl fun x => ‖f x‖ₑ ^ m)
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_map (hf.enorm.pow_const _) hP] at he
  refine he.trans (mul_le_mul_right (le_trans ?_ (mul_le_mul_right ht _)) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [finite_lines hΦ hv hq hf hi] with y hy
  obtain ⟨d,hc,h⟩ := hd y
  let u := fun t => f (Φ (t,y))
  let w := fun t => powerRate m (u t) (d t)
  have hw : Continuous w := by
    have hu : Continuous (fun t => u t^2) :=
      continuous_iff_continuousAt.mpr fun t => (h t).1.continuousAt
    exact (hc.mul continuous_const).mul
      ((Real.continuous_rpow_const (by linarith : 0 ≤ m/2-1)).comp hu)
  have hm' : 0 < m := by linarith
  refine (line_bound hq hm' (f := u) (fun _ => hn _) hy hw
    (fun t => power_rate hm (fun _ => hn _) (h t).1) v).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro t
  change ‖powerRate m (f (Φ (t,y))) (d t)‖ₑ ≤ ENNReal.ofReal (m*L) * G (Φ (t,y))
  rw [Real.enorm_eq_ofReal_abs]
  refine (ENNReal.ofReal_le_ofReal (rate_bound hm (hn _) (h t).2)).trans_eq ?_
  unfold G
  rw [ENNReal.ofReal_mul (by positivity),← ofReal_norm,norm_smul,Real.norm_of_nonneg
    (Real.rpow_nonneg (norm_nonneg _) _),Real.norm_of_nonneg (hn _)]

end Curvature.Optical.Lapse
