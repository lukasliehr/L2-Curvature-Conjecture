import Curvature.Initial.CapDerivative.Symbol
import Curvature.Initial.CapDerivative.Integral
import Curvature.Initial.CapFactor.Kernel
import Curvature.Initial.CapAmplitude.Basic

/-!
# Differentiating the normalized output of a cap

For `st:initial-dd:global-factor`, the spatial differential is
formed first, then evaluated on the fixed-center field. The lapse
cancels from the oscillatory part and no derivative of the
tangent field appears. Both terms retain the unitary prefactor.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CapFactor
open Angular (Sphere Space)
open CapArea (Plane Frame frame)
open StructuredSymbol (Pair Symbol S1 S2 S3 weighted)
open DiagonalCaps (Geometry Caps Side)
open Differentiate (unit radial normalization)
open Inversion (Amplitude Seed)
open RicciCoordinates (Mat form)
open CapTests (Z q Transverse NormalHessian)
open CapIncrements (omega Y incrementCost)
open Sobolev (axis classicalGradient)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Space) (𝓡 2))

variable {P : Pair} {s t : Side P.caps} {b : Symbol P.G.R₀}
    {D E K Cco cT : ℝ} {A : Mat 3}

private theorem collect (v : Space) (p b : Fin 3 → ℂ) :
    (∑ j, v j • (Complex.I * p j + b j)) =
      (∑ j, (v j : ℂ) * b j) + Complex.I * ∑ j, (v j : ℂ) * p j := by
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [Complex.real_smul]; ring

namespace Data
variable (h : Data P s t b D E K Cco cT A) (f : s.inputs)
local notation "Z₀" => tangent P s A
local notation "B" => weighted P.G b 1

include h

theorem output_eq : output P s b f = Differentiate.T P.G.u B (s.rep f) :=
  to_cartesian s P.G (CapAmplitude.weighted_bounded h) f

theorem output_smooth : ContDiff ℝ ∞ (output P s b f) := by
  rw [h.output_eq]
  exact Differentiate.smooth P.phase_smooth (CapAmplitude.weighted_smooth h)
    (mul_pos P.caps.C₀_pos P.caps.Λ_pos) (rep_mem s f) (rep_support s f)

theorem output_C1 : ContDiff ℝ 1 (output P s b f) := (h.output_smooth f).of_le (by simp)

theorem amplitude_term (x : Space) :
    (∑ j, (Z₀ x j : ℂ) * Differentiate.T P.G.u (Differentiate.partialX j B) (s.rep f) x) =
      normalization • s.T P.G (amplitude P s b A) f x := by
  rw [← Pi.smul_apply,to_cartesian s P.G (CapAmplitude.bounded h)]
  exact (combination (a := fun j => Differentiate.partialX j B)
    P.phase_smooth.continuous.measurable
    (fun j => (Differentiate.partial_smooth (CapAmplitude.weighted_smooth h) j).continuous)
    (rep_mem s f) (rep_support s f) x _ (amplitude_sum P s b A x)).symm

theorem leading_term (x : Space) :
    (∑ j, (Z₀ x j : ℂ) * Differentiate.T P.G.u (Differentiate.leading P.G.u B j)
      (radial (s.rep f)) x) =
      (P.caps.scale : ℂ) * ∑ j, (coefficient P s A x j : ℂ) *
        Differentiate.T P.G.u (leading P s b j) (radial (s.rep f)) x :=
  combine_both (a := Differentiate.leading P.G.u B) (b := leading P s b)
    P.phase_smooth.continuous.measurable
    (fun j => (Differentiate.leading_smooth P.phase_smooth
      (CapAmplitude.weighted_smooth h) j).continuous) h.leading_continuous
    (Differentiate.radial_mem (rep_mem s f) (rep_support s f))
    (Differentiate.radial_support (rep_support s f)) x _ _ _ (h.leading_sum x)

theorem rate_eq (x : Space) :
    rate P s b A f x = normalization • s.T P.G (amplitude P s b A) f x +
      Complex.I * (P.caps.scale : ℂ) * ∑ j, (coefficient P s A x j : ℂ) *
        Differentiate.T P.G.u (leading P s b j) (radial (s.rep f)) x := by
  have he := (Differentiate.first P.phase_smooth (CapAmplitude.weighted_smooth h)
    (rep_mem s f) (rep_support s f)).2 x (mem_univ x) (Z₀ x)
  rw [rate,h.output_eq,he]
  simp only [Differentiate.rate]
  rw [collect,h.amplitude_term,h.leading_term,mul_assoc]

end Data
end Curvature.Initial.CapFactor
