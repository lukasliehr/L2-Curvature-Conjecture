import Curvature.Initial.CompactPair.Interchange

/-!
# Reduction to a difference of two compact spatial integrals

The pairing of the two actual cap operators uses the Cartesian
unitary prefactor once on each side. Its unnormalized double
frequency integral is now ready for the adjoint calculation.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.CompactPair
open Angular (Sphere Space)
open Parabolic.Graph (Ambient Field)
open DiagonalCaps (Geometry Caps Side pairing)
open Inversion (Seed Amplitude flat)
open Differentiate (unit normalization)
open StructuredSymbol (Pair Symbol S1)
open Sobolev (axis)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable (P : Pair)

def physicalTerm (q : Frequencies) :=
  integralAt P P.G.volumeG P.G.u P.b.value P.c.value q

def flatTerm (q : Frequencies) :=
  integralAt P volume flat (flatAmplitude P.b) (flatAmplitude P.c) q

variable (f : P.pair.left.inputs) (g : P.pair.right.inputs)

local notation "U" => output P.pair.left P.G P.b.value f
local notation "V" => output P.pair.right P.G P.c.value g

theorem reduced :
    pairing P.G U V =
      (normalization : ℂ)^2 * ∫ q, mass P f g q * (physicalTerm P q - flatTerm P q)
        ∂frequencies P := by
  have hd := zero_le_one.trans P.size
  have hp := P.G.smooth.continuous.measurable
  have hb := P.S1_b.bounded hd
  have hc := P.S1_c.bounded hd
  have hp' := Inversion.flat_smooth_phase.continuous.measurable
  have hb' := flat_bounded P.S1_b hd
  have hc' := flat_bounded P.S1_c hd
  have hi := integrated P f g P.G.volumeG hp hb hc
  have hj := integrated P f g volume hp' hb' hc'
  rw [subtract,output_eq _ P.S1_b hd,output_eq _ P.S1_c hd,flatOutput,flatOutput,
    interchange P f g P.G.volumeG hp hb hc,interchange P f g volume hp' hb' hc',
    ← mul_sub,← integral_sub hi hj]
  simp only [physicalTerm,flatTerm,mul_sub]

end Curvature.Initial.CompactPair
