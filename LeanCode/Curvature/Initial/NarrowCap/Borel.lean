import Curvature.Initial.NarrowCap.Jacobian
import Curvature.Initial.NarrowCap.Amplitude
import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-!
# Borel amplitudes and the centre kernel

For `st:initial-coercivity:narrow-cap`, measurability of the
amplitude is required only on the stated product. Extend by zero
from this product for the rectangular estimate. No bounds or
derivatives of the extension outside the box are used.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal Real RealInnerProductSpace ContDiff Topology Manifold
noncomputable section

namespace Curvature.Initial.NarrowCap
open Angular (Sphere Space planeAt)
open CapArea (Frame Plane disk chart lift)
open Coercivity (velocity gradient size smallDisk)
open Inversion (Seed)
open Bounds (Φ)
open Sobolev (axis)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

open Rectangular (Point box)
open Differentiate (unit unit_apply unit_measurable normalization)
open PhaseExponential (e)
open FIO (Scalar)
abbrev Amplitude := Space → Point → ℂ

def Borel (B R : ℝ) (a : Amplitude) :=
  Measurable (fun z : Space × domain B R => a z.1 z.2)

private def inclusion (B R : ℝ) : Space × domain B R → Space × Point :=
  Prod.map id Subtype.val

private theorem embedding (B R : ℝ) : MeasurableEmbedding (inclusion B R) :=
  MeasurableEmbedding.id.prodMap (MeasurableEmbedding.subtype_coe (domain_compact B R).measurableSet)

def extend (B R : ℝ) (a : Amplitude) (x : Space) (u : Point) :=
  Function.extend (inclusion B R) (fun z => a z.1 z.2) (fun _ => 0) (x,u)

variable {ν : Sphere} (b : Frame ν) {B R Λ h J : ℝ} (s : Scales B R Λ h)
    {p : Seed} (hp : Smooth p) (hJ : Center p ν J) {a : Amplitude}

theorem extend_eq {u : Point} (hu : u ∈ domain B R) (x : Space) :
    extend B R a x u = a x u :=
  (embedding B R).injective.extend_apply (fun z => a z.1 z.2) (fun _ => 0) (x,⟨u,hu⟩)

theorem Borel.extend_measurable (ha : Borel B R a) :
    Measurable (Function.uncurry (extend B R a)) :=
  (embedding B R).measurable_extend ha measurable_const

theorem chart_measurable : Measurable (chart b) := by
  classical
  have hc : Continuous (CapArea.image b) := by
    unfold CapArea.image CapArea.scale
    fun_prop
  have hm : Measurable (fun u => (chart b u).val) := by
    have he (u) : (chart b u).val = if u ∈ disk then CapArea.image b u else ν.val := by
      by_cases hu : u ∈ disk
      · rw [if_pos hu,CapArea.chart_apply b hu]
      simp only [chart,dif_neg hu,if_neg hu]
    simp_rw [he]
    exact Measurable.ite measurableSet_ball hc.measurable measurable_const
  exact hm.subtype_mk

theorem exp_measurable : Measurable e :=
  (continuous_iff_continuousAt.mpr fun t =>
    (PhaseExponential.derivative t).continuousAt).measurable

include hJ

theorem kernel_measurable (f : Scalar) : Measurable (Function.uncurry (kernel p ν f)) := by
  have ht : Measurable (fun z : Space × Space => ⟪Φ p ν z.1,z.2⟫) :=
    ((hJ.smooth.continuous.comp continuous_fst).inner continuous_snd :
      Continuous (fun z : Space × Space => ⟪Φ p ν z.1,z.2⟫)).measurable
  exact (measurable_const.mul (exp_measurable.comp ht)).mul
    ((Lp.stronglyMeasurable f).measurable.comp measurable_snd)

include hp in
theorem phaseExp_measurable (Λ h : ℝ) :
    Measurable (Function.uncurry (phaseExp b p Λ h)) := by
  have hc : Continuous (CapArea.image b) := by
    unfold CapArea.image CapArea.scale
    fun_prop
  have hz : Measurable (fun z : Space × Point => h • z.2.2) :=
    ((continuous_snd.comp continuous_snd).const_smul h).measurable
  have ht := hp.continuous.measurable.comp
    (measurable_fst.prodMk ((chart_measurable b).comp hz))
  have hi : Measurable (fun z : Space × Point =>
      ⟪Φ p ν z.1,CapArea.image b (h • z.2.2)⟫) := by
    apply Continuous.measurable
    exact (hJ.smooth.continuous.comp continuous_fst).inner
      (hc.comp ((continuous_snd.comp continuous_snd).const_smul h))
  have he : Measurable (fun z : Space × Point => Λ * z.2.1 * residual b p z.1 (h • z.2.2)) :=
    (measurable_const.mul measurable_snd.fst).mul (ht.sub hi)
  change Measurable (fun z : Space × Point => phaseExp b p Λ h z.1 z.2)
  simp only [phaseExp,phase_eq]
  exact exp_measurable.comp he

include s in
theorem kernel_integrable (f : Scalar) (x : Space) :
    IntegrableOn (kernel p ν f x) (band b B Λ h R) := by
  have hc := band_compact b s
  have hf := (integrable_indicator_iff hc.measurableSet).mp
    (integrable_cut f hc.measurableSet hc.measure_lt_top)
  apply (hf.norm.const_mul ‖(normalization:ℂ)‖).mono'
    (kernel_measurable hJ f).of_uncurry_left.aestronglyMeasurable
  exact .of_forall fun ξ => by
    rw [kernel,norm_mul,norm_mul,e,Complex.norm_exp_ofReal_mul_I,mul_one]

end Curvature.Initial.NarrowCap
