import Curvature.Optical.MassiveShear.AngularGradient.Half
import Curvature.Optical.MassiveShear.Transverse.Sections

/-!
# The norms of a solution on one cut

For `st:fd116-2:angular-gradient`. The shifted inverse bounds the solution in `L²` for the area by
its source. With a bound of the source of order `-1/2`, the sixth power of the norm in `L⁶` is at
most the fourth power of that bound times the square of the `L²` norm of the source.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology InnerProductSpace
noncomputable section

namespace Curvature.Optical.MassiveShear.AngularGradient

open CutTrace (Weak)
open Massive (Small Area)
open Massive.Graph (Models Conclusion graphCost graphCost_one)
open Sharp (X)
open Sobolev (Hs)

attribute [local instance] InnerProductSpace.complexToReal

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The area is at most twice the coordinate measure. -/
theorem area_double {C₀ h η : ℝ} (P : Small C₀ h η) :
    P.toPlane.area ≤ (2:ℝ≥0∞) • (volume : Measure X) := by
  refine Measure.le_iff.mpr fun s hs => ?_
  change (volume.withDensity fun x => ENNReal.ofReal (P.J x)) s ≤ _
  rw [withDensity_apply _ hs,Measure.smul_apply,smul_eq_mul]
  refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (P.J_range x).2).trans_eq ?_
  rw [setLIntegral_const,ENNReal.ofReal_ofNat]

omit [InnerProductSpace ℂ W] in
/-- The sixth power of the norm for the area. -/
theorem area_six {C₀ h η : ℝ} (P : Small C₀ h η) (f : X → W) :
    eLpNorm f 6 P.toPlane.area ^ 6 ≤ 2 * eLpNorm f 6 volume ^ 6 := by
  have h₀ : (6:ℝ≥0∞).toReal = 6 := by norm_num
  have h₁ (μ : Measure X) : eLpNorm f 6 μ ^ 6 = ∫⁻ y, ‖f y‖ₑ ^ (6:ℝ) ∂μ := by
    have h := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 6) (by norm_num)
    have e : (((6:NNReal) : ℝ≥0∞)) = 6 := by norm_num
    rw [e] at h
    have e' : (((6:NNReal) : ℝ)) = 6 := by norm_num
    rw [e'] at h
    rw [← h,← ENNReal.rpow_natCast]
    norm_num
  rw [h₁,h₁,← smul_eq_mul,← lintegral_smul_measure]
  exact lintegral_mono' (area_double P) le_rfl

variable [CompleteSpace W] [FiniteDimensional ℂ W] {C₀ h η C : ℝ} {D : Massive.Block W}
    {P : Small C₀ h η} {M : Models D P C} {hd : D.Clifford}

/-- The two norms of a smooth solution of the shifted equation on one cut. -/
theorem solution_norms (hM : Conclusion M hd) {Y l : X → W} (hY : ContDiff ℝ ∞ Y)
    {u z : Area P.toPlane W} (hu : ⇑u =ᵐ[P.toPlane.area] Y) (hz : ⇑z =ᵐ[P.toPlane.area] l)
    (hi : M.pivotInverse M.plus z = u)
    (he : ∀ y, D.expr P.toPlane Y y + Complex.I • Y y = l y) {ι : Type*} [Fintype ι]
    {r : ι → X → ℝ} {c : ι → W} {B : ι → ℝ} (hr : ∀ k, Weak (-(1/2)) (r k) (B k))
    (hl : ∀ y, l y = ∑ k, (r k y : ℂ) • c k) :
    eLpNorm Y 2 P.toPlane.area ≤ ENNReal.ofReal (graphCost C) * eLpNorm l 2 P.toPlane.area ∧
      eLpNorm Y 6 P.toPlane.area ^ 6 ≤ ENNReal.ofReal (2 * sixCost^6 * graphCost C^4 *
        (2 * ∑ k, ‖c k‖ * B k)^4) * eLpNorm l 2 P.toPlane.area ^ 2 := by
  have hG : 0 ≤ graphCost C := zero_le_one.trans graphCost_one
  have hz' : eLpNorm l 2 P.toPlane.area = ENNReal.ofReal ‖z‖ := by
    rw [← eLpNorm_congr_ae hz,ofReal_norm]
    exact (Lp.enorm_def _).symm
  have h₁ := (hM.inverse M.plus z).2
  have h₂ : ‖u‖ ≤ graphCost C * ‖z‖ := by
    rw [← hi]
    exact (WithLp.norm_fst_le _ _).trans h₁
  have h₃ : eLpNorm Y 2 P.toPlane.area = ENNReal.ofReal ‖u‖ := by
    rw [← eLpNorm_congr_ae hu,ofReal_norm]
    exact (Lp.enorm_def _).symm
  refine ⟨?_,?_⟩
  · rw [h₃,hz',← ENNReal.ofReal_mul hG]
    exact ENNReal.ofReal_le_ofReal h₂
  · have hu' : ⇑u =ᵐ[volume] Y := P.plane.ae_iff.mp hu
    let U := M.lift hd (M.inverse M.plus z)
    have hU : ⇑(Hs.physical zero_le_one U) =ᵐ[volume] Y := by
      rw [(hM.one (M.inverse M.plus z)).1]
      have h : D.include₁ P.toPlane (M.inverse M.plus z) = u := hi
      rw [h]
      exact (Massive.Graph.read_ae P u).trans hu'
    have hU' : ‖U‖ ≤ graphCost C * (graphCost C * ‖z‖) :=
      (hM.one (M.inverse M.plus z)).2.1.trans (mul_le_mul_of_nonneg_left h₁ hG)
    have hY₂ : MemLp Y 2 volume := (Lp.memLp (Hs.physical zero_le_one U)).ae_eq hU
    obtain ⟨w,hw,hw'⟩ := half_solution hM hr hY hY₂ fun y => (he y).trans (hl y)
    refine (area_six P Y).trans ((mul_le_mul' le_rfl (six_bound hw hU)).trans ?_)
    rw [hz',← ENNReal.ofReal_pow (norm_nonneg z)]
    set B₀ := 2 * ∑ k, ‖c k‖ * B k
    have hB₀ : 0 ≤ B₀ := (norm_nonneg w).trans hw'
    have hs := sixCost_pos.le
    have h₄ : ‖w‖^4 ≤ B₀^4 := pow_le_pow_left₀ (norm_nonneg w) hw' 4
    have h₅ : ‖U‖^2 ≤ (graphCost C * (graphCost C * ‖z‖))^2 :=
      pow_le_pow_left₀ (norm_nonneg U) hU' 2
    have h₆ : 2 * ENNReal.ofReal (sixCost^6 * (‖w‖^4 * ‖U‖^2)) =
        ENNReal.ofReal (2 * (sixCost^6 * (‖w‖^4 * ‖U‖^2))) := by
      rw [ENNReal.ofReal_mul zero_le_two,ENNReal.ofReal_ofNat]
    rw [h₆,← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc 2 * (sixCost^6 * (‖w‖^4 * ‖U‖^2)) ≤
        2 * (sixCost^6 * (B₀^4 * (graphCost C * (graphCost C * ‖z‖))^2)) := by gcongr
      _ = _ := by ring

end Curvature.Optical.MassiveShear.AngularGradient
