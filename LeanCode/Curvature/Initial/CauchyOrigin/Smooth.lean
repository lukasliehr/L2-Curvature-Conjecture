import Curvature.Initial.CauchyOrigin.Bounded

/-!
# Smooth spatial representatives for coefficients meeting zero

For the position, the amplitude is constant. The first spatial
derivative gains a radius and hence already has a square-integrable
input, to which the bounded-frequency smoothness theorem applies.
The velocity has this radius from the outset.
-/

open Filter MeasureTheory Metric Set Manifold
open scoped ENNReal ContDiff Topology Manifold Real RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.CauchyOrigin
open Angular (Sphere Space)
open CauchyRows (X X₂ scale rep annular annular₂)
open FIO.Spectral (Energy)
open Inversion (Inputs Seed Sign Amplitude)
open Parabolic.Graph (Field)
open Optical.NormalData (plus minus)
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

open Differentiate (T integrand radial leading partialX normalization)
open Sobolev (axis)
local notation "JA" => ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2)

variable {v : Seed} {b : Amplitude} {h : Space → ℂ} {R : ℝ}

theorem integrable (hv : Measurable v) (hb : Continuous b)
    (hm : Measurable h) (hh : Integrable h volume) (x : Space) :
    Integrable (integrand v b h x) volume := by
  obtain ⟨B,_,he⟩ := Inversion.section_bound (v := v) (Inversion.admissible_of_continuous hb) x
  exact (hh.norm.const_mul B).mono'
    (Differentiate.integrand_measurable hv hb.measurable hm x).aestronglyMeasurable
    (.of_forall fun ξ => he h ξ)

def positionAmplitude : Amplitude := fun _ => 1

theorem position_smooth : ContMDiff JA 𝓘(ℝ,ℂ) ∞ positionAmplitude := contMDiff_const

def derivative (v : Seed) (h : Space → ℂ) (j : Fin 3) (x : Space) :=
  Complex.I * T v (leading v positionAmplitude j) (radial h) x

theorem differential (hv : ContMDiff JA 𝓘(ℝ,ℝ) ∞ v) (h : Space → ℂ)
    (j : Fin 3) (x ξ : Space) :
    Fourier.partialValue (integrand v positionAmplitude h) (axis j) x ξ =
      Complex.I * integrand v (leading v positionAmplitude j) (radial h) x ξ := by
  rw [Differentiate.pointwise hv position_smooth]
  have he : partialX j positionAmplitude = fun _ => 0 := by
    funext y
    simp [partialX,positionAmplitude]
  rw [he]
  simp [integrand]

variable (hv : ContMDiff JA 𝓘(ℝ,ℝ) ∞ v) (hm : Measurable h) (hh : Integrable h volume)
    (hr : MemLp (radial h) 2 volume) (hs : ∀ᵐ ξ ∂volume, R < ‖ξ‖ → h ξ = 0)

include hv hm hh hr hs

theorem position_derivative (j : Fin 3) (x : Space) :
    HasDerivAt (fun t : ℝ => T v positionAmplitude h (x + t • axis j)) (derivative v h j x) 0 := by
  have hb := Differentiate.leading_smooth hv position_smooth j
  have ht := Differentiate.radial_support hs
  obtain ⟨g,hg,hb'⟩ := Differentiate.majorant v hb.continuous hr ht x
  have hi := integrable hv.continuous.measurable position_smooth.continuous hm hh
  have hd := Fourier.parameter_integral (G := integrand v positionAmplitude h)
    (isOpen_ball (x := x) (ε := 1)) (axis j)
    (fun ξ => ((Differentiate.integrand_smooth hv position_smooth h ξ).of_le (by simp)).contDiffOn)
    (fun z _ => hi z) hg (.of_forall fun ξ z hz => by
      rw [differential hv,norm_mul,Complex.norm_I,one_mul]
      exact hb' ξ z hz)
  have he := (hd.2.1 x (mem_ball_self zero_lt_one)).const_smul normalization
  simp only [differential hv,integral_const_mul,← mul_smul_comm] at he
  exact he

theorem smooth (hR : 0 < R) : ContDiff ℝ ∞ (T v positionAmplitude h) := by
  have hd (j : Fin 3) : ContDiff ℝ ∞ (derivative v h j) :=
    contDiff_const.mul (Differentiate.smooth hv (Differentiate.leading_smooth hv position_smooth j)
      hR hr (Differentiate.radial_support hs))
  obtain ⟨hc,he⟩ := Optical.coordinate_partials (f := T v positionAmplitude h)
    (A := derivative v h) isOpen_univ (fun j => (hd j).continuous.continuousOn)
    (fun j x _ => position_derivative hv hm hh hr hs j x)
  refine contDiffOn_univ.mp (contDiffOn_infty.mpr fun n => ?_)
  cases n with
  | zero => exact hc.of_le (by simp)
  | succ n =>
    refine Fourier.higher_regularity isOpen_univ (hc.differentiableOn one_ne_zero) fun u => ?_
    exact (Fourier.finite_combinations Finset.univ u (H := derivative v h)
      (fun j _ => ((hd j).of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).contDiffOn)).congr
        fun x hx => he x hx u

end Curvature.Initial.CauchyOrigin
