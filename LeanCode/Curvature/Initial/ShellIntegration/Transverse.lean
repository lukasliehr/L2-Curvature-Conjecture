import Curvature.Initial.ShellIntegration.Data
import Curvature.Initial.Transverse
import Curvature.Initial.FirstOrder.Metric.Array
import Curvature.Initial.LeafAmplitude.Radial

/-!
# Transverse estimate integrated over directions

Lemma 60.3 (`st:initial-frequency:second-ibp-lemma`). Apply the
one-dimensional primitive in the direction w. The product is
estimated on the full product of space and sphere using the
joint Borel radial representative. The exceptional set is the
one supplied by radial Plancherel.
-/

open Filter MeasureTheory Set Metric Manifold
open scoped ENNReal Real InnerProductSpace ContDiff Topology Manifold ComplexConjugate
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


open Sobolev (classicalGradient axis)
open ScalarAssembly.LeafAmplitude (input)
open RadialPlancherel (profile)

abbrev profileAt (f : D) (w : Sphere) := profile 1 (input f univ) w

theorem all_angles (f : D) : AngleSupport f univ := .of_forall fun _ h => (h trivial).elim

theorem profile_data (f : D) : RadialPlancherel.Data 1 (input f univ) :=
  ScalarAssembly.LeafAmplitude.data MeasurableSet.univ (all_angles f)

theorem direction_le (w : Sphere) (v : Space → ℂ) (x : Space) :
    ‖fderiv ℝ v x w.val‖ ≤ ‖classicalGradient v x‖ := by
  refine ((fderiv ℝ v x).le_opNorm _).trans ?_
  rw [norm_eq_of_mem_sphere,mul_one]
  exact FirstOrder.Metric.op_le_gradient v x

def tested (u : Seed) (σ : Sign) (f : D) (v : Space → ℂ) (z : Space × Sphere) :=
  profileAt f z.2 (p u σ z) * v z.1


theorem tested_measurable {g : Field} {u : Seed} {R₀ : ℝ} (a : Phase g u R₀) (σ : Sign)
    (f : D) {v : Space → ℂ} (hv : Measurable v) : Measurable (tested u σ f v) :=
  ((profile_data f).measurable.comp
    ((a.signed σ).smooth.continuous.measurable.prodMk measurable_snd)).mul (hv.comp measurable_fst)

namespace Data

variable {g : Field} {u : Seed} {R₀ : ℝ} {a : Phase g u R₀} {σ : Sign}
    {b : Amplitude} {A V Λ : ℝ} {h : Width} {C : ℝ} (H : Data a σ b A V Λ)

variable {v : Space → ℂ} (hv : ContDiff ℝ 1 v) (hm : MemLp v 2 volume)
    (hd : MemLp (classicalGradient v) 2 volume)
include H hv hm hd

theorem slice (f : D) (w : Sphere) :
    (∫⁻ x, ‖tested u σ f v (x,w)‖ₑ ^ 2) ≤
      4 * (∫⁻ s, ‖profileAt f w s‖ₑ ^ 2) * extended v * extended (classicalGradient v) := by
  obtain ⟨B,hB⟩ := phase_bound a σ H.affine w
  have hc : Continuous (fun x => fderiv ℝ v x w.val) :=
    (hv.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hw : MemLp (fun x => fderiv ℝ v x w.val) 2 volume :=
    hd.mono hc.aestronglyMeasurable (.of_forall (direction_le w v))
  have hs : ContDiff ℝ 1 (fun y => p u σ (y,w)) :=
    ((a.signed σ).spatial w).of_le (by simp)
  have he := Transverse.bound (Z := fun _ => w.val) hs hB contDiff_const
    (C := 1) (fun _ => (norm_eq_of_mem_sphere w).le)
    (fun x => by simp) (by norm_num : (0:ℝ) < 1/2) (H.transverse w)
    ((profile_data f).continuous w) (RadialPlancherel.profile_bound _ _ _) ((profile_data f).profile_mem w)
    hv hm hw
  change _ * eLpNorm (fun x => tested u σ f v (x,w)) 2 volume ^ 2 ≤
    2 * eLpNorm (profileAt f w) 2 volume ^ 2 * extended v *
      eLpNorm (fun x => fderiv ℝ v x w.val) 2 volume at he
  rw [RadialPlancherel.square,RadialPlancherel.square] at he
  have ha := mul_le_mul_right he (2:ℝ≥0∞)
  have hh : (2:ℝ≥0∞) * ENNReal.ofReal (1/2) = 1 := by
    rw [← ENNReal.ofReal_ofNat (n := 2),← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))]
    norm_num
  rw [← mul_assoc,hh,one_mul] at ha
  refine ha.trans ?_
  have hs' : eLpNorm (fun x => fderiv ℝ v x w.val) 2 volume ≤ extended (classicalGradient v) :=
    eLpNorm_mono (direction_le w v)
  exact (mul_le_mul_right (mul_le_mul_right hs' (2 * (∫⁻ s, ‖profileAt f w s‖ₑ ^ 2) *
    extended v)) 2).trans_eq (by ring)

theorem tested_square (f : D) :
    (∫⁻ z, ‖tested u σ f v z‖ₑ ^ 2 ∂(volume.prod Angular.σ)) ≤
      4 * ENNReal.ofReal (2*π) * ‖(timesRadius f).val‖ₑ ^ 2 *
        extended v * extended (classicalGradient v) := by
  rw [lintegral_prod_symm _ ((tested_measurable a σ f hv.continuous.measurable).enorm.pow_const
    (2:ℕ)).aemeasurable]
  refine (lintegral_mono (H.slice hv hm hd f)).trans_eq ?_
  have hmass := ScalarAssembly.LeafAmplitude.mass MeasurableSet.univ (all_angles f)
  unfold extended profileAt
  rw [lintegral_mul_const' _ _ hd.2.ne,lintegral_mul_const' _ _ hm.2.ne,
    lintegral_const_mul' _ _ (by norm_num),hmass]
  ac_rfl

end Data
end Curvature.Initial.ShellIntegration
