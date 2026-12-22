import Curvature.Initial.NarrowCap.Integral
import Curvature.Initial.Rectangular

/-!
# Rectangular estimate in the cap coordinates

The constant for `st:initial-coercivity:narrow-cap` depends only
on the frequency ratio, disk radius, affine remainder bound and
lower Jacobian bound. The two estimates share the same constant.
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
open Differentiate (unit normalization)
open PhaseExponential (e)
open Fourier.Normalization (representative)
open FIO (Scalar)

def constant (B R C J : ℝ) :=
  4 * (1+(B-1/B)) * (1+R)^2 * amplitudeCost B R C * (√J)⁻¹

theorem constant_pos {B R C J : ℝ} (hb : 2 ≤ B) (hr : 1 ≤ R) (hc : 0 ≤ C) (hj : 0 < J) :
    0 < constant B R C J := by
  have hh : 0 < B-1/B := by
    rw [sub_pos,div_lt_iff₀ (by linarith : 0 < B)]
    nlinarith
  have hR : 0 < R := by linarith
  have ha := amplitudeCost_pos hb hr hc
  unfold constant
  positivity

structure Admissible (B R C A : ℝ) (p : Seed) (a : Amplitude) : Prop where
  nonneg : 0 ≤ A
  borel : Borel B R a
  partials : ∀ x, Nonempty (Rectangular.Bounds (1/B) (B-1/B) R A (a x))
  active : ∀ x, (∃ u ∈ domain B R, a x u ≠ 0) → AffineBound p x C

variable {ν : Sphere} (b : Frame ν) {B R Λ h J A C δ : ℝ} (s : Scales B R Λ h)
    {p : Seed} (hp : Smooth p) (hJ : Center p ν J) (hj : 0 < J) (hc : 0 ≤ C)
    {a : Amplitude} {f : Scalar}

include s hp hc in
theorem modified_bounds (ha : Admissible B R C A p a) (x : Space) :
    Nonempty (Rectangular.Bounds (1/B) (B-1/B) R (amplitudeCost B R C * A)
      (modifiedAmplitude b B Λ h R p a x)) := by
  rw [← Good.iff_bounds]
  refine (Good.iff_bounds.mpr (modified b s hp ha.nonneg hc (ha.partials x) (ha.active x))).congr ?_
  intro u hu
  simp only [modifiedAmplitude,extend_eq hu]

include s hJ hj hc in
theorem rectangular (f : Scalar) (hA : 0 ≤ A)
    {v : Amplitude} (hm : Measurable (Function.uncurry v))
    (hv : ∀ x, Nonempty (Rectangular.Bounds (1/B) (B-1/B) R (amplitudeCost B R C * A) (v x))) :
    eLpNorm (fun x => ∫ ξ in band b B Λ h R, kernel p ν f x ξ * v x (coordinates b Λ h ξ))
      2 volume ≤ ENNReal.ofReal (constant B R C J * A * ‖f‖) := by
  have hS := band_compact b s
  have he := Rectangular.estimate s.interval s.positive.2.1
    (mul_nonneg (amplitudeCost_pos s.ratio s.radius hc).le hA)
    (show 0 ≤ (√J)⁻¹ * ‖f‖ by positivity) hS.measurableSet
    (coordinates_measurable b Λ h) (coordinates_mem b s) (kernel_measurable hJ f)
    (kernel_integrable b s hJ f) (fun _ hE hsub =>
      section_bound hJ hj f hE ((measure_mono hsub).trans_lt hS.measure_lt_top)) hm hv
  refine he.trans_eq ?_
  congr 1
  unfold constant
  ring

include s hp hJ hj hc

theorem estimate (ha : Admissible B R C A p a) (f : Scalar) :
    eLpNorm (transform b B Λ h R p a f) 2 volume ≤
      ENNReal.ofReal (constant B R C J * A * ‖f‖) := by
  rw [funext (transform_eq b s p a f)]
  exact rectangular b s hJ hj hc f ha.nonneg (modified_measurable b hp hJ Λ h ha.borel)
    (modified_bounds b s hp hc ha)

theorem comparison (hd : δ ∈ Icc 0 C) (ha : ∀ x, AffineBound p x δ)
    (hf : supported (band b B Λ h R) f) :
    eLpNorm (fun x => transform b B Λ h R p (fun _ _ => 1) f x -
      representative 1 (⇑f) (Φ p ν x)) 2 volume ≤
      ENNReal.ofReal (constant B R C J * δ * ‖f‖) := by
  simp_rw [comparison_eq b s hp hJ hf]
  exact rectangular b s hJ hj hc f hd.1 (error_measurable b hp hJ Λ h)
    (fun x => error b s hp hd (ha x))

end Curvature.Initial.NarrowCap
