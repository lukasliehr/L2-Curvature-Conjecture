import Curvature.Initial.LeafAmplitude.Slice
import Curvature.Initial.ScalarSigns.Input

/-!
# Angular support and the radial profile

For `st:fd085-1:leaf-amplitude`, a Borel representative enforces
the support on every positive ray. The radial Plancherel convention
is unchanged on the common set of good directions.
-/

open Filter MeasureTheory Set
open scoped ENNReal Real InnerProductSpace ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ScalarAssembly
open Angular (Sphere Space)
open Bounds (D Bounded)
open Inversion (Seed Sign p)
open Parabolic.Graph (Field)
open RadialPlancherel (profile)

set_option maxHeartbeats 550000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1536

variable {g : Field} {u : Seed} {R₀ : ℝ} (a : Phase g u R₀) (σ : Sign)
    {d : Space × Sphere → ℂ} {E : Set Sphere} {h : D} {R : ℝ}

namespace LeafAmplitude
open Differentiate (unit unit_apply unit_measurable normalization)
open ScalarSigns (timesRadius timesRadius_ae)

def input (h : D) (E : Set Sphere) : Space → ℂ :=
  (unit ⁻¹' E).indicator (⇑h.val)

theorem input_measurable (h : D) (hE : MeasurableSet E) : Measurable (input h E) :=
  (Lp.stronglyMeasurable h.val).measurable.indicator (unit_measurable hE)

theorem input_ae (hs : AngleSupport h E) : input h E =ᵐ[volume] h.val := by
  filter_upwards [hs] with ξ hξ
  by_cases hx : unit ξ ∈ E
  · exact indicator_of_mem (show ξ ∈ unit ⁻¹' E from hx) _
  exact (indicator_of_notMem (show ξ ∉ unit ⁻¹' E from hx) _).trans (hξ hx).symm

theorem data (hE : MeasurableSet E) (hs : AngleSupport h E) :
    RadialPlancherel.Data 1 (input h E) :=
  RadialPlancherel.of_ball h (input_measurable h hE) (input_ae hs)

theorem weighted (hs : AngleSupport h E) :
    RadialPlancherel.weighted 1 (input h E) =ᵐ[volume] ⇑(timesRadius h).val := by
  refine EventuallyEq.trans ?_ (timesRadius_ae h).symm
  filter_upwards [input_ae hs,Measure.ae_ne (volume : Measure Space) 0] with ξ he hn
  rw [RadialPlancherel.weighted,RadialPlancherel.input_one _ hn,he,Bounds.radial]

theorem mass (hE : MeasurableSet E) (hs : AngleSupport h E) :
    (∫⁻ w, ∫⁻ s, ‖profile 1 (input h E) w s‖ₑ ^ 2 ∂volume ∂Angular.σ) =
      ENNReal.ofReal (2*π) * ‖(timesRadius h).val‖ₑ ^ 2 := by
  rw [(data hE hs).identity,← square,eLpNorm_congr_ae (weighted hs),← Lp.enorm_def]

theorem profile_off (h : D) {w : Sphere} (hw : w ∉ E) (s : ℝ) :
    profile 1 (input h E) w s = 0 := by
  by_cases hz : w ∈ RadialPlancherel.Z 1 (input h E)
  · exact RadialPlancherel.profile_zero hz s
  rw [RadialPlancherel.profile_apply hz]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
  have hp : 0 < r := hr
  have hn : ‖r • w.val‖ = r := by
    rw [norm_smul,Real.norm_of_nonneg hp.le,norm_eq_of_mem_sphere,mul_one]
  have hu : unit (r • w.val) = w := by
    apply Subtype.ext
    rw [unit_apply (norm_pos_iff.mp (hn.symm ▸ hp)),hn,inv_smul_smul₀ hp.ne']
  have hi : input h E (r • w.val) = 0 :=
    indicator_of_notMem (show r • w.val ∉ unit ⁻¹' E from fun he => hw (hu ▸
      (show unit (r • w.val) ∈ E from he))) _
  simp [RadialPlancherel.φ,RadialPlancherel.input,hi]

def term (u : Seed) (σ : Sign) (d : Space × Sphere → ℂ) (h : D) (E : Set Sphere)
    (z : Space × Sphere) := profile 1 (input h E) z.2 (p u σ z) • d z

include a in
theorem term_measurable (hd : Bounded d) (hE : MeasurableSet E) (hs : AngleSupport h E) :
    Measurable (term u σ d h E) :=
  ((data hE hs).measurable.comp
    ((a.signed σ).smooth.continuous.measurable.prodMk measurable_snd)).smul hd.measurable

theorem operator (hd : Bounded d) (hE : MeasurableSet E) (hs : AngleSupport h E)
    (x : Space) :
    a.T σ hd h x = normalization • ∫ w in E, term u σ d h E (x,w) ∂Angular.σ := by
  have he := RadialPlancherel.operator h (input_measurable h hE) (input_ae hs)
    (a.signed σ).smooth.continuous.measurable hd x
  refine he.trans ?_
  rw [← integral_indicator hE]
  apply congrArg (normalization • ·)
  apply integral_congr_ae
  refine .of_forall fun w => ?_
  by_cases hw : w ∈ E
  · rw [indicator_of_mem hw]; rfl
  simp only [indicator_of_notMem hw,profile_off h hw,zero_smul]

theorem weighted_bound (hb : BallSupport h R) :
    ‖(timesRadius h).val‖ ≤ R * ‖h.val‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [timesRadius_ae h,hb] with ξ he hh
  rw [he,Bounds.radial,norm_smul,norm_norm]
  rcases le_or_gt ‖ξ‖ R with hx|hx
  · exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  rw [hh hx,norm_zero,mul_zero,mul_zero]

end LeafAmplitude
end Curvature.Initial.ScalarAssembly
