import Curvature.Initial.CompactPair.Admissible
import Curvature.Initial.CompactPair.Cancellation
import Curvature.Initial.CompactPair.Restricted

/-!
# The compact adjoint pairing on two caps

Lemma `st:fd084-1:compact-pair`. Both sides of the actual
pairing have the unitary prefactor. The coefficient after the two
adjoints is compactly supported, and the product integral is
absolutely convergent without any uniform high derivative bound.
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

variable (f : P.pair.left.inputs) (g : P.pair.right.inputs)

theorem formula :
    pairing P.G (output P.pair.left P.G P.b.value f) (output P.pair.right P.G P.c.value g) =
      I P f g (adjoint P) := by
  rw [reduced,spatial_first P f g (admissible P)]
  apply congrArg ((normalization : ℂ)^2 * ·)
  apply integral_congr_ae
  filter_upwards [ae_spectral P] with q hq
  rw [spatial_identity P hq]
  ring

theorem compact_pair :
    MemLp (output P.pair.left P.G P.b.value f) 2 P.G.volumeG ∧
    MemLp (output P.pair.right P.G P.c.value g) 2 P.G.volumeG ∧
    Admissible P (adjoint P) ∧
    (∀ M : Coefficient, Admissible P M →
      Integrable (kernel P f g M) ((frequencies P).prod P.G.volumeG)) ∧
    pairing P.G (output P.pair.left P.G P.b.value f) (output P.pair.right P.G P.c.value g) =
      I P f g (adjoint P) :=
  ⟨mem_left P f,mem_right P g,admissible P,fun _ => absolute P f g,formula P f g⟩

end Curvature.Initial.CompactPair
