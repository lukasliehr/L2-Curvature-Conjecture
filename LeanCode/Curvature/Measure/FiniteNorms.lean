import Curvature.Measure.RealHolder
import Curvature.Sequence.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Products, strict superlevels and interpolation in the class norms

For `st:xb-154:measure-bounds` and `st:fm013-1:interpolation`, keep
the given representatives in the a.e. inequalities and compare
extended norms before taking their real values. The strict superlevel
of an arbitrary representative need not be a Borel set.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real
noncomputable section

namespace Curvature.FiniteNorms

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] {p q r : ℝ≥0∞}
    {a b : X → ℝ} {w : X → E}

theorem dominated (he : p⁻¹ + q⁻¹ = r⁻¹) (ha : MemLp a p μ) (hb : MemLp b q μ)
    (hw : AEStronglyMeasurable w μ) (h : ∀ᵐ x ∂μ, ‖w x‖ ≤ |a x| * |b x|) :
    ∃ h' : MemLp w r μ, ‖h'.toLp w‖ ≤ ‖ha.toLp a‖ * ‖hb.toLp b‖ := by
  obtain ⟨h',_,_,hh⟩ := holder_of_ae_le_mul he ha hb hw zero_le_one
    (by simpa only [one_mul,Real.norm_eq_abs] using h)
  exact ⟨h',by simpa only [one_mul] using hh⟩

theorem product (he : p⁻¹ + q⁻¹ = r⁻¹) (ha : MemLp a p μ) (hb : MemLp b q μ) :
    ∃ h : MemLp (a*b) r μ, ‖h.toLp (a*b)‖ ≤ ‖ha.toLp a‖ * ‖hb.toLp b‖ :=
  dominated he ha hb (ha.1.mul hb.1) (.of_forall fun _ => by simp)

theorem integral (he : p⁻¹ + q⁻¹ = 1) (ha : MemLp a p μ) (hb : MemLp b q μ)
    (ha₀ : ∀ᵐ x ∂μ, 0 ≤ a x) (hb₀ : ∀ᵐ x ∂μ, 0 ≤ b x) :
    Integrable (a*b) μ ∧ (∫ x, a x * b x ∂μ) ≤ ‖ha.toLp a‖ * ‖hb.toLp b‖ := by
  obtain ⟨h,hh⟩ := product (r := 1) (he.trans inv_one.symm) ha hb
  refine ⟨memLp_one_iff_integrable.mp h,le_trans (le_of_eq ?_) hh⟩
  rw [Lp.norm_toLp,eLpNorm_one_eq_lintegral_enorm,← integral_norm_eq_lintegral_enorm h.1]
  apply integral_congr_ae
  filter_upwards [ha₀,hb₀] with x hx hy using (Real.norm_of_nonneg (mul_nonneg hx hy)).symm

theorem strict_superlevel (hp : 1 ≤ p) (hfin : p ≠ ⊤) (hw : MemLp w p μ)
    {t : ℝ} (ht : 0 < t) :
    μ {x | t < ‖w x‖} ≤ ENNReal.ofReal (t ^ (-p.toReal) * ‖hw.toLp w‖ ^ p.toReal) := by
  have he := meas_ge_le_mul_pow_eLpNorm_enorm μ (zero_lt_one.trans_le hp).ne' hfin hw.1
    (ENNReal.ofReal_pos.mpr ht).ne' (fun h => (ENNReal.ofReal_ne_top h).elim)
  refine (measure_mono (show {x | t < ‖w x‖} ⊆ {x | ENNReal.ofReal t ≤ ‖w x‖ₑ} from
    fun x hx => (ENNReal.ofReal_le_ofReal (le_of_lt hx)).trans_eq (ofReal_norm _))).trans
      (he.trans_eq ?_)
  rw [Real.rpow_neg ht.le,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos
    (Real.rpow_pos_of_pos ht _),← ENNReal.ofReal_rpow_of_nonneg ht.le ENNReal.toReal_nonneg,
    Lp.norm_toLp,← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hw.2.ne,ENNReal.inv_rpow]

theorem measurable_superlevel (hw : StronglyMeasurable w) (t : ℝ) :
    MeasurableSet {x | t < ‖w x‖} := measurableSet_lt measurable_const hw.norm.measurable

theorem interpolation {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1)
    (he : ENNReal.ofReal (1-θ) / p + ENNReal.ofReal θ / q = r⁻¹)
    (hp : MemLp w p μ) (hq : MemLp w q μ) :
    ∃ hr : MemLp w r μ,
      ‖hr.toLp w‖ ≤ ‖hp.toLp w‖ ^ (1-θ) * ‖hq.toLp w‖ ^ θ := by
  have h := Sequence.interpolation (μ := μ) (hp.1.stronglyMeasurable_mk.norm.measurable)
    (Ioo_subset_Icc_self hθ) he
  rw [← eLpNorm_congr_ae hp.1.ae_eq_mk,← eLpNorm_congr_ae hp.1.ae_eq_mk,
    ← eLpNorm_congr_ae hp.1.ae_eq_mk] at h
  have hh := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hθ.2.le) hp.2.ne)
    (ENNReal.rpow_ne_top_of_nonneg hθ.1.le hq.2.ne)
  refine ⟨⟨hp.1,h.trans_lt (lt_top_iff_ne_top.mpr hh)⟩,?_⟩
  simpa only [Lp.norm_toLp,ENNReal.toReal_mul,ENNReal.toReal_rpow] using ENNReal.toReal_mono hh h

end Curvature.FiniteNorms
