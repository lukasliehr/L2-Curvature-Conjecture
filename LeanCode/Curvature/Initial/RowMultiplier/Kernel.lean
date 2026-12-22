import Curvature.Initial.RowMultiplier.Disk
import Curvature.Initial.RowRadial.Data

/-!
# Frequency kernels in the two orientations

The fixed ray and the integrated spectral pulse are paired in their
original order. Conjugation is taken before the multiplier is inserted.
All restricted integrals use the same representatives.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.RowMultiplier
open Angular (Sphere Space)
open StructuredSymbol (Pair)
open Inversion (Amplitude)
open DiagonalCaps (Side)
open RowRadial (ray pulse quotient profile)
open Differentiate (unit normalization)
open Bounds (Bounded)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 2304
set_option backward.isDefEq.respectTransparency false

def oriented (rev : Bool) (z y : ℂ) : ℂ :=
  if rev then z * star y else star z * y

theorem oriented_norm (rev : Bool) (z y : ℂ) :
    ‖oriented rev z y‖ = ‖z‖ * ‖y‖ := by
  cases rev <;> simp [oriented]

theorem oriented_integral (rev : Bool) (z : ℂ) (f : Space → ℂ) (μ : Measure Space) :
    (∫ ξ, oriented rev z (f ξ) ∂μ) = oriented rev z (∫ ξ, f ξ ∂μ) := by
  cases rev with
  | false => exact integral_const_mul _ _
  | true =>
    have he : (∫ ξ, star (f ξ) ∂μ) = star (∫ ξ, f ξ ∂μ) := integral_conj ..
    change (∫ ξ, z * star (f ξ) ∂μ) = _
    rw [integral_const_mul,he]
    rfl

variable (P : Pair) (s t : Side P.caps) (f : s.inputs) (g : t.inputs)
    (w : Sphere) (rev : Bool) (v : Amplitude)

def kernel (x ξ : Space) :=
  oriented rev (ray t g P.G.u x w) (pulse s f P.G.u x ξ * v (x,unit ξ))

theorem ray_measurable : Measurable (fun x => ray t g P.G.u x w) :=
  (RowRadial.profile_continuous t g w).measurable.comp
    (P.phase_smooth.continuous.measurable.comp (measurable_id.prodMk measurable_const))

theorem pulse_measurable : Measurable (Function.uncurry (pulse s f P.G.u)) :=
  ((RowRadial.quotient_measurable s f).comp measurable_snd).mul
    (CompactPair.measurable_wave P.phase_smooth.continuous.measurable
      measurable_fst measurable_snd)

theorem kernel_measurable (hv : Measurable v) :
    Measurable (Function.uncurry (kernel P s t f g w rev v)) := by
  have ha : Measurable (fun z : Space × Space => ray t g P.G.u z.1 w) :=
    (ray_measurable P t g w).comp measurable_fst
  have hb : Measurable (fun z : Space × Space => pulse s f P.G.u z.1 z.2 * v (z.1,unit z.2)) :=
    (pulse_measurable P s f).mul
    (hv.comp (measurable_fst.prodMk (Differentiate.unit_measurable.comp measurable_snd)))
  cases rev with
  | false => exact (Complex.conjCLE.continuous.measurable.comp ha).mul hb
  | true => exact ha.mul (Complex.conjCLE.continuous.measurable.comp hb)

theorem kernel_integral (J : Set Space) (x : Space) :
    (∫ ξ in J, kernel P s t f g w rev v x ξ) =
      oriented rev (ray t g P.G.u x w)
        (∫ ξ in J, pulse s f P.G.u x ξ * v (x,unit ξ)) :=
  oriented_integral ..

end Curvature.Initial.RowMultiplier
