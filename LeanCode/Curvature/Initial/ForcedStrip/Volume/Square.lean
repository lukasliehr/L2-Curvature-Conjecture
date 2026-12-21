import Curvature.Initial.ForcedStrip.Volume.Classes

/-!
# Comparing product second norms with metric volume

Lemma `st:fm062-1:strip-volume`. The pointwise lapse bound of (L1)
is on the entire strip. The lower bound 1/2 is used only for the
norm comparison, after the volume identity has been established.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real ContDiff Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.Volume
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane)
open Continuity (times box dV)
open Norms (timeMeasure timeLp stripSup)

variable {T : Types} {CL ε : ℝ} {g k : Field} {F : Phase}
    (h : Datum T CL ε g k F) (w : Sphere)
    {E : Type*} [NormedAddCommGroup E] {u : Ambient → E} {s : ℝ}

def trace (F : Phase) (g : Field) (w : Sphere) (u : Ambient → E) (s : ℝ) :=
  eLpNorm (fun y => u (F.X w (s,y))) 2 (F.chartArea g w s)

private theorem square_eq {X Y : Type*} [MeasurableSpace X] [ENorm Y]
    (v : X → Y) (μ : Measure X) :
    eLpNorm v 2 μ ^ 2 = ∫⁻ x, ‖v x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (f := v) (μ := μ) (p := 2) two_ne_zero

include h

theorem lapse_bound (x : Ambient) (hx : x ∈ F.S w) : |F.a g w x - 1| ≤ CL * ε := by
  have he : ‖F.a g w x - 1‖ₑ ≤ stripSup F w (fun z => F.a g w z - 1) :=
    le_iSup₂_of_le x hx le_rfl
  have hh : stripSup F w (fun z => F.a g w z - 1) ≤ Low.lapseSize F g w := by
    unfold Low.lapseSize Low.spatialLapse
    exact le_self_add.trans <| le_self_add.trans <| le_self_add.trans <| le_self_add.trans <|
      le_self_add.trans <| le_self_add.trans <| le_self_add.trans le_self_add
  have hs := he.trans (hh.trans (h.low.lapse w))
  have hr := mul_nonneg (zero_le_one.trans h.ambient.constant) h.ambient.positive.le
  rwa [← ofReal_norm,Real.norm_eq_abs,ENNReal.ofReal_le_ofReal_iff hr] at hs

theorem half (hs : CL * ε ≤ 1/2) (x : Ambient) (hx : x ∈ F.S w) :
    1/2 ≤ F.a g w x := by
  linarith [(abs_le.mp (lapse_bound h w x hx)).1]

theorem trace_square (hs : s ∈ times 2) (hu : Measurable (fun x => ‖u x‖ₑ ^ 2)) :
    trace F g w u s ^ 2 = ∫⁻ y, ENNReal.ofReal (F.rho g w s y) * ‖u (F.X w (s,y))‖ₑ ^ 2 := by
  have hm := hu.comp (F.chart w hs).1.continuous.measurable
  have hr := (Norms.density_smooth h.ambient F w hs).1.continuous.measurable.ennreal_ofReal
  rw [trace,square_eq]
  exact lintegral_withDensity_eq_lintegral_mul _ hr hm

theorem trace_measurable (hu : Measurable (fun x => ‖u x‖ₑ ^ 2)) :
    Measurable (fun s : times 2 => trace F g w u s) := by
  have hi : Continuous (fun z : times 2 × Plane => ((z.1.val,z.2) : Label)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hr := (rho_continuous h w).comp_continuous hi (fun z => ⟨z.1.property,trivial⟩)
  have he : Measurable (fun s : times 2 => trace F g w u s ^ 2) := by
    simp_rw [fun s : times 2 => trace_square h w s.property hu]
    exact (hr.measurable.ennreal_ofReal.mul (pull_measurable F w hu)).lintegral_prod_right'
  have he' := he.pow_const ((2:ℝ)⁻¹)
  simpa only [← ENNReal.rpow_two,← ENNReal.rpow_mul,mul_inv_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0),
    ENNReal.rpow_one] using he'

theorem power_compare (hsmall : CL * ε ≤ 1/2) (hs : s ∈ times 2)
    (hu : Measurable (fun x => ‖u x‖ₑ ^ 2)) :
    trace F g w u s ^ 2 ≤ 2 * leafIntegral F g w (fun x => ‖u x‖ₑ ^ 2) s := by
  rw [trace_square h w hs hu,leaf_eq h w hs hu,← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono fun y => ?_
  have hi : (s,y) ∈ box 2 := ⟨hs,trivial⟩
  have hl := half h w hsmall _ (F.mem w hi)
  have hh : 1 ≤ (2:ℝ≥0∞) * ENNReal.ofReal (F.a g w (F.X w (s,y))) := by
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
    exact ENNReal.one_le_ofReal.mpr (by linarith)
  rw [jac,ENNReal.ofReal_mul (lapse_pos h w _ hi).le,mul_assoc (ENNReal.ofReal (F.a _ _ _)),
    ← mul_assoc (2:ℝ≥0∞)]
  exact le_mul_of_one_le_left' hh

theorem strong (hsmall : CL * ε ≤ 1/2) (hu : Measurable (fun x => ‖u x‖ₑ ^ 2)) :
    eLpNorm (trace F g w u) 2 timeMeasure ≤
      ENNReal.ofReal (√2) * eLpNorm u 2 ((dV g).restrict (F.S w)) := by
  apply (ENNReal.pow_le_pow_left_iff (by decide : (2:ℕ) ≠ 0)).mp
  rw [square_eq,mul_pow,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (by norm_num),
    ENNReal.ofReal_ofNat,square_eq,integrate h w hu,
    ← lintegral_const_mul' _ _ (by norm_num)]
  refine lintegral_mono_ae ?_
  filter_upwards [show ∀ᵐ s ∂timeMeasure, s ∈ times 2 from ae_restrict_mem measurableSet_Icc] with s hs
  rw [enorm_eq_self]
  exact power_compare h w hsmall hs hu

end Curvature.Initial.ForcedStrip.Volume
