import Curvature.Green.Capacity.Cube.Integral

/-!
# Poincaré inequality on a Euclidean cube

Lemma `st:harnack:poincare`. The simultaneous L² and L¹ estimates
use the Euclidean mean. Endpoint choices can differ from one
coordinate to the next.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology ContDiff Real
noncomputable section

namespace Curvature.Green.Capacity
open Harmonic (X)
open Sobolev (classicalGradient)

theorem compact_mem {Y E : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [T2Space Y] [NormedAddCommGroup E] [SecondCountableTopology E]
    {μ : Measure Y} [IsFiniteMeasureOnCompacts μ]
    {K : Set Y} (hk : IsCompact K) {f : Y → E} (hf : ContinuousOn f K) (p : ℝ≥0∞) :
    MemLp f p (μ.restrict K) := by
  letI : IsFiniteMeasure (μ.restrict K) := isFiniteMeasure_restrict.mpr hk.measure_lt_top.ne
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn hf
  exact MemLp.of_bound (hf.aestronglyMeasurable hk.measurableSet) C
    ((ae_restrict_mem hk.measurableSet).mono hC)

theorem norm_two_sq {Y E : Type*} [MeasurableSpace Y] [NormedAddCommGroup E]
    {μ : Measure Y} {f : Y → E} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by finiteness), ENNReal.toReal_ofNat]
  simp_rw [Real.rpow_two]
  rw [ENNReal.toReal_ofReal (by positivity)]
  simpa only [Nat.cast_ofNat] using
    Real.rpow_inv_natCast_pow (x := ∫ x, ‖f x‖ ^ 2 ∂μ) (n := 2) (by positivity) (by decide)

namespace Cube
variable (Q : Cube) {f : X → ℝ} {S U : Set X}

theorem continuous_gradient (ho : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    ContinuousOn (classicalGradient f) U :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
    (continuousOn_pi.mpr fun i => partial_cont ho hf i)

theorem poincare (ho : IsOpen U) (hu : Q.closed ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    eLpNorm (fun x => f x - Q.mean f) 2 Q.μ ≤
      ENNReal.ofReal (√3 * Q.side) * eLpNorm (classicalGradient f) 2 Q.μ := by
  have hm : MemLp (fun x => f x - Q.mean f) 2 Q.μ :=
    compact_mem Q.compact ((hf.continuousOn.mono hu).sub continuousOn_const) _
  have hd : MemLp (classicalGradient f) 2 Q.μ :=
    compact_mem Q.compact ((continuous_gradient ho hf).mono hu) _
  have hp := Q.pos
  rw [← ENNReal.toReal_le_toReal hm.2.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hd.2.ne),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_two_sq hm,mul_pow,mul_pow,Real.sq_sqrt (by norm_num),norm_two_sq hd]
  simp_rw [Real.norm_eq_abs,sq_abs]
  exact Q.variance ho hu hf

theorem oscillation (ho : IsOpen U) (hu : Q.closed ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    (Q.side^3)⁻¹ * (∫ x, |f x - Q.mean f| ∂Q.μ) ≤
      √3 * Q.side * √((Q.side^3)⁻¹ * ∫ x, ‖classicalGradient f x‖ ^ 2 ∂Q.μ) := by
  have hc := (hf.continuousOn.mono hu).sub (continuousOn_const (c := Q.mean f))
  have hi : Integrable (fun x => |f x-Q.mean f|) Q.μ := hc.abs.integrableOn_compact Q.compact
  have h₂ : Integrable (fun x => |f x-Q.mean f|^2) Q.μ :=
    (hc.abs.pow 2).integrableOn_compact Q.compact
  have hp : 0 < Q.side^3 := pow_pos Q.pos _
  have hh := integral_sq (by rw [Q.mass]; exact hp : 0 < Q.μ.real univ) hi h₂
  rw [Q.mass] at hh
  simp only [sq_abs] at hh
  have hg := integral_nonneg (μ := Q.μ) (f := fun x => ‖classicalGradient f x‖ ^ 2)
    (fun _ => sq_nonneg _)
  have he := hh.trans (mul_le_mul_of_nonneg_left (Q.variance ho hu hf) hp.le)
  have hs := Q.pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq (by field_simp)

theorem endpoint_choices (hl : Q.box ⊆ S) (hr : S ⊆ Q.closed)
    (ho : IsOpen U) (hu : closure S ⊆ U) (hf : ContDiffOn ℝ 1 f U) :
    let m := (Q.side^3)⁻¹ * ∫ x in S, f x
    volume S = ENNReal.ofReal (Q.side^3) ∧ m = Q.mean f ∧
    eLpNorm (fun x => f x - m) 2 (volume.restrict S) ≤
      ENNReal.ofReal (√3 * Q.side) * eLpNorm (classicalGradient f) 2 (volume.restrict S) ∧
    (Q.side^3)⁻¹ * (∫ x in S, |f x - m|) ≤
      √3 * Q.side * √((Q.side^3)⁻¹ * ∫ x in S, ‖classicalGradient f x‖ ^ 2) := by
  rw [Q.closure_of_between hl hr] at hu
  rw [Q.restrict hl hr]
  exact ⟨(measure_congr (Q.ae_closed hl hr)).trans Q.volume_closed,rfl,
    Q.poincare ho hu hf,Q.oscillation ho hu hf⟩

end Cube
end Curvature.Green.Capacity
