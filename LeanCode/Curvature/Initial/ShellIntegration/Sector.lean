import Curvature.Initial.ShellIntegration.Support
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Frequency volume of a fine angular piece

Lemma 60.3 (`st:initial-frequency:second-ibp-lemma`). Apply the
polar formula to the indicator of the intersection of the ball
and angular cone. The cap estimate also holds for radii at and
above the diameter.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real InnerProductSpace ContDiff Topology ComplexConjugate
noncomputable section

namespace Curvature.Initial.ShellIntegration
open Angular (Sphere Space)
open ScalarAssembly (AngleSupport BallSupport Phase A1 Width Fine Partitions extended pair)
open Inversion (Seed Sign Amplitude p)
open Bounds (D Bounded)
open Parabolic.Graph (Field)
open Differentiate (unit unit_apply normalization partialX)
open ScalarSigns (timesRadius timesRadius_ae)

set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false


open Angular (Sphere Space)
open Differentiate (unit_measurable)
open ScalarAssembly (Symbol normalization_pos)

def sector (R : ℝ) (E : Set Sphere) : Set Space := closedBall 0 R ∩ unit ⁻¹' E

theorem sector_measure {E : Set Sphere} (he : MeasurableSet E) {R : ℝ} (hr : 0 < R) :
    volume.real (sector R E) = Angular.σ.real E * (R^3 / 3) := by
  let f := (sector R E).indicator (fun _ => (1:ℝ))
  have hs : MeasurableSet (sector R E) := measurableSet_closedBall.inter (unit_measurable he)
  have hi : Integrable f volume :=
    (integrable_indicator_iff hs).mpr (integrableOn_const
      ((measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top).ne)
  have hh : (fun r : ℝ => r ^ 2 • ∫ w : Sphere, f (r • w.val) ∂Angular.σ)
      =ᵐ[volume.restrict (Ioi 0)] (Ioc 0 R).indicator (fun r => Angular.σ.real E * r^2) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hx
    have hp : 0 < r := hx
    have hn (w : Sphere) : ‖r • w.val‖ = r := by
      rw [norm_smul,Real.norm_of_nonneg hp.le,norm_eq_of_mem_sphere,mul_one]
    have hu (w : Sphere) : unit (r • w.val) = w := by
      apply Subtype.ext
      rw [unit_apply (norm_ne_zero_iff.mp ((hn w).trans_ne hp.ne')),hn,inv_smul_smul₀ hp.ne']
    by_cases h : r ≤ R
    · have hfun : (fun w : Sphere => f (r • w.val)) = E.indicator (fun _ => (1:ℝ)) := by
        funext w
        by_cases hw : w ∈ E
        · exact (indicator_of_mem
            (show r • w.val ∈ sector R E from ⟨mem_closedBall_zero_iff.mpr ((hn w).trans_le h),
              show unit (r • w.val) ∈ E from by rwa [hu]⟩) _).trans (indicator_of_mem hw (fun _ => (1:ℝ))).symm
        exact (indicator_of_notMem
          (show r • w.val ∉ sector R E from fun he => hw (by
            have hz : unit (r • w.val) ∈ E := he.2
            rwa [hu] at hz)) _).trans (indicator_of_notMem hw _).symm
      rw [hfun,integral_indicator he,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one,
        indicator_of_mem (show r ∈ Ioc 0 R from ⟨hp,h⟩),mul_comm]
    have hz (w : Sphere) : f (r • w.val) = 0 :=
      indicator_of_notMem (fun hy : r • w.val ∈ sector R E => h
        ((hn w).symm.trans_le (mem_closedBall_zero_iff.mp hy.1))) _
    simp [hz,indicator_of_notMem (show r ∉ Ioc 0 R from fun hz => h hz.2)]
  have heq : volume.real (sector R E) = ∫ ξ, f ξ := by
    unfold f
    rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one]
  rw [heq,integral_polar_three hi,integral_congr_ae hh,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self,integral_const_mul,
    ← intervalIntegral.integral_of_le hr.le,integral_pow]
  norm_num

theorem L1_sector {E : Set Sphere} (he : MeasurableSet E) {R : ℝ} (hr : 0 < R)
    {f : D} (hb : BallSupport f R) (ha : AngleSupport f E) :
    (∫ ξ, ‖f.val ξ‖) ≤ √(Angular.σ.real E * (R^3/3)) * ‖f.val‖ := by
  let χ := (sector R E).indicator (fun _ => (1:ℝ))
  have hs : MeasurableSet (sector R E) := measurableSet_closedBall.inter (unit_measurable he)
  have hm : MemLp χ 2 volume := memLp_indicator_const _ hs _
    (.inr ((measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top).ne)
  have hh : (fun ξ => χ ξ * ‖f.val ξ‖) =ᵐ[volume] fun ξ => ‖f.val ξ‖ := by
    filter_upwards [hb,ha] with ξ h₁ h₂
    by_cases hx : ξ ∈ sector R E
    · rw [show χ ξ = 1 from indicator_of_mem hx _,one_mul]
    have hz : f.val ξ = 0 := by
      by_cases hw : unit ξ ∈ E
      · exact h₁ (lt_of_not_ge fun h => hx ⟨mem_closedBall_zero_iff.mpr h,hw⟩)
      exact h₂ hw
    rw [hz,norm_zero,mul_zero]
  have hi : (∫ ξ, χ ξ ^ 2) = Angular.σ.real E * (R^3/3) := by
    have hsq (ξ : Space) : χ ξ ^ 2 = χ ξ := by
      by_cases hx : ξ ∈ sector R E <;> simp [χ,hx]
    simp_rw [hsq]
    unfold χ
    rw [integral_indicator hs,setIntegral_const,smul_eq_mul,mul_one,
      sector_measure he hr]
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) (f := χ) (g := fun ξ => ‖f.val ξ‖)
    Real.HolderConjugate.two_two (.of_forall fun ξ => indicator_nonneg (fun _ _ => zero_le_one) ξ)
    (.of_forall fun _ => norm_nonneg _) (by simpa using hm) (by simpa using (Lp.memLp f.val).norm)
  rw [← integral_congr_ae hh]
  simpa only [Real.rpow_two,← Real.sqrt_eq_rpow,hi,
    ← Sobolev.l2_norm_sq f.val,Real.sqrt_sq (norm_nonneg _)] using hc

def sectorCost (C : ℝ) := normalization * √(8*π) * C

theorem sectorCost_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ sectorCost C := by
  have hn := normalization_pos
  unfold sectorCost
  positivity

theorem scalar_sector {g : Field} {u : Seed} {R₀ : ℝ} (a : Phase g u R₀) (σ : Sign)
    {C Λ : ℝ} (hC : 0 ≤ C) (hΛ : 0 < Λ) {h : Width} (Q : Fine C h) (i : Q.Z)
    {f : D} (hf : Shell Λ f) (x : Space) :
    ‖a.M σ (Q.eta.cut i f) x‖ ≤
      sectorCost C * Λ^(3/2:ℝ) * h.val * ‖(Q.eta.cut i f).val‖ := by
  have hp := h.property.1
  have he := L1_sector measurableSet_closedBall (by positivity : 0 < 2*Λ)
    (hf.cut Q i).upper (cut_angle Q i f)
  have hm : ScalarAssembly.amplitudeSup Symbol.one.value = 1 := by
    letI : Nonempty (Space × Sphere) := ⟨(0,unit 0)⟩
    simp [ScalarAssembly.amplitudeSup,Symbol.one]
  have hb := a.T_bound σ Symbol.one.bounded (Q.eta.cut i f) x
  rw [hm,mul_one] at hb
  refine hb.trans ((mul_le_mul_of_nonneg_left he normalization_pos.le).trans ?_)
  rw [← mul_assoc,sectorCost]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [mul_assoc normalization,mul_assoc normalization,mul_assoc normalization]
  refine mul_le_mul_of_nonneg_left ?_ normalization_pos.le
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [(CapArea.real_caps _ (by positivity : 0 ≤ C*h.val)).2]
  have hs : (Λ^(3/2:ℝ))^2 = Λ^3 := by
    rw [← Real.rpow_mul_natCast hΛ.le,show (3:ℝ)/2 * ↑(2:ℕ) = 3 by norm_num,
      Real.rpow_ofNat]
  simp only [mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 8*π),hs]
  calc
    _ ≤ π * (C*h.val)^2 * (2^3*Λ^3 / 3) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (min_le_left _ _) 2) Real.pi_pos.le) (by positivity)
    _ ≤ _ := by nlinarith only [show 0 ≤ π * C^2 * h.val^2 * Λ^3 by positivity]

end Curvature.Initial.ShellIntegration
