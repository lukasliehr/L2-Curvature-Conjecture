import Curvature.Initial.NarrowCap.Borel

/-!
# The two cap integrals as rectangular multipliers

For `st:initial-coercivity:narrow-cap`, the centre kernel multiplied
by the phase exponential is the original oscillatory kernel at
every frequency of the band. With the constant amplitude, removing
one gives the error against the continuous inverse Fourier integral.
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
open Fourier.Normalization (representative)
open FIO (Scalar)

def transform {ν : Sphere} (b : Frame ν) (B Λ h R : ℝ) (p : Seed)
    (a : Amplitude) (f : Scalar) (x : Space) :=
  normalization • ∫ ξ in band b B Λ h R,
    e (‖ξ‖ * p (x,unit ξ)) * a x (coordinates b Λ h ξ) * f ξ

def supported (S : Set Space) (f : Scalar) : Prop :=
  ∀ᵐ ξ ∂volume, ξ ∉ S → f ξ = 0

def modifiedAmplitude {ν : Sphere} (b : Frame ν) (B Λ h R : ℝ) (p : Seed)
    (a : Amplitude) (x : Space) (u : Point) :=
  phaseExp b p Λ h x u * extend B R a x u

def errorAmplitude {ν : Sphere} (b : Frame ν) (Λ h : ℝ) (p : Seed)
    (x : Space) (u : Point) := phaseExp b p Λ h x u - 1

variable {ν : Sphere} (b : Frame ν) {B R Λ h J : ℝ} (s : Scales B R Λ h)
    {p : Seed} (hp : Smooth p) (hJ : Center p ν J) {a : Amplitude} {f : Scalar}

include hp hJ in
theorem modified_measurable (Λ h : ℝ) (ha : Borel B R a) :
    Measurable (Function.uncurry (modifiedAmplitude b B Λ h R p a)) :=
  (phaseExp_measurable b hp hJ Λ h).mul ha.extend_measurable

include hp hJ in
theorem error_measurable (Λ h : ℝ) :
    Measurable (Function.uncurry (errorAmplitude b Λ h p)) :=
  (phaseExp_measurable b hp hJ Λ h).sub measurable_const

include s

theorem oscillation (p : Seed) (x : Space) {ξ : Space} (hξ : ξ ∈ band b B Λ h R) :
    e (‖ξ‖ * p (x,unit ξ)) =
      e ⟪Φ p ν x,ξ⟫ * phaseExp b p Λ h x (coordinates b Λ h ξ) := by
  obtain ⟨u,hu,rfl⟩ := hξ
  rw [left b s hu,freq_norm b s hu,freq_unit b s hu,phaseExp,phase_eq,e,e,
    ← Complex.exp_add,← add_mul,← Complex.ofReal_add]
  have he : ⟪Φ p ν x,frequency b Λ h u⟫ =
      Λ*u.1 * ⟪Φ p ν x,CapArea.image b (h • u.2)⟫ := by
    rw [frequency,real_inner_smul_right,CapArea.chart_apply b (Coercivity.disk_subset (s.small hu))]
  rw [he,residual,mul_sub,add_sub_cancel]

theorem transform_eq (p : Seed) (a : Amplitude) (f : Scalar) (x : Space) :
    transform b B Λ h R p a f x =
      ∫ ξ in band b B Λ h R, kernel p ν f x ξ *
        modifiedAmplitude b B Λ h R p a x (coordinates b Λ h ξ) := by
  rw [transform,Complex.real_smul,← integral_const_mul]
  refine setIntegral_congr_fun (band_compact b s).measurableSet fun ξ hξ => ?_
  simp only [oscillation b s p x hξ,kernel,modifiedAmplitude,
    extend_eq (coordinates_mem b s hξ)]
  ring

theorem input_integrable (hf : supported (band b B Λ h R) f) : Integrable (⇑f) := by
  have hc := band_compact b s
  refine (integrable_cut f hc.measurableSet hc.measure_lt_top).congr ?_
  filter_upwards [hf] with ξ hξ
  by_cases hm : ξ ∈ band b B Λ h R
  · exact indicator_of_mem hm _
  exact (indicator_of_notMem hm _).trans (hξ hm).symm

theorem reference_eq (p : Seed) (hf : supported (band b B Λ h R) f) (x : Space) :
    (∫ ξ in band b B Λ h R, kernel p ν f x ξ) = representative 1 (⇑f) (Φ p ν x) := by
  rw [kernel_eq p ν f (band_compact b s).measurableSet,representative,representative]
  refine congrArg (_ • ·) (Sobolev.kernel_integral_congr ?_ _ _)
  filter_upwards [hf] with ξ hξ
  by_cases hm : ξ ∈ band b B Λ h R
  · exact indicator_of_mem hm _
  exact (indicator_of_notMem hm _).trans (hξ hm).symm

include hp hJ

theorem phase_kernel_integrable (f : Scalar) (x : Space) :
    IntegrableOn (fun ξ => kernel p ν f x ξ * phaseExp b p Λ h x (coordinates b Λ h ξ))
      (band b B Λ h R) := by
  have hm := (phaseExp_measurable b hp hJ Λ h).of_uncurry_left (x := x)
  exact Integrable.mono (kernel_integrable b s hJ f x)
    ((((kernel_measurable hJ f).of_uncurry_left (x := x)).mul
      (hm.comp (coordinates_measurable b Λ h))).aestronglyMeasurable)
    (.of_forall fun ξ => by rw [norm_mul,phase_norm,mul_one])

theorem comparison_eq (hf : supported (band b B Λ h R) f) (x : Space) :
    transform b B Λ h R p (fun _ _ => 1) f x - representative 1 (⇑f) (Φ p ν x) =
      ∫ ξ in band b B Λ h R, kernel p ν f x ξ *
        errorAmplitude b Λ h p x (coordinates b Λ h ξ) := by
  have he : transform b B Λ h R p (fun _ _ => 1) f x =
      ∫ ξ in band b B Λ h R, kernel p ν f x ξ * phaseExp b p Λ h x (coordinates b Λ h ξ) := by
    rw [transform_eq b s]
    refine setIntegral_congr_fun (band_compact b s).measurableSet fun ξ hξ => ?_
    simp only [modifiedAmplitude,extend_eq (coordinates_mem b s hξ),mul_one]
  rw [he,← reference_eq b s p hf x,
    ← integral_sub (phase_kernel_integrable b s hp hJ f x) (kernel_integrable b s hJ f x)]
  simp only [errorAmplitude,mul_sub,mul_one]

end Curvature.Initial.NarrowCap
