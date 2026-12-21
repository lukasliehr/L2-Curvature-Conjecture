import Curvature.Heat.Bands.Calculus
import Curvature.Heat.Bands.Half
import Curvature.Heat.Bands.Planar
import Curvature.Heat.FormInterpolation

/-!
# Spectral bands for the heat calculus

Part 5, `st:heat-b:bands` and `sc:heat:spectral-bands`. Use the same
cutoff for the form of sections and the form of one-forms. The order
and strong resolution statements are in `Bands.Calculus`. Products,
separation and finite sums are in `Bands.Symbols`. The two exact
half-order constants below use the original quadratic normalization.
-/

open Filter Set
open scoped ENNReal InnerProductSpace Real Topology
noncomputable section

namespace Curvature.Heat.Bands.Cutoff

attribute [local instance] InnerProductSpace.complexToReal

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (C : Cutoff) (F : ClosedForm H V)

theorem complex_half : HalfBounds C F.op F.pair :=
  C.exact_bands F.op F.pair F.norm_op_le F.interpolation_mem F.interpolation_norm

theorem real_half {F : ClosedForm H V} (A : ClosedForm.Conjugation F) :
    HalfBounds C A.op A.pair :=
  C.exact_bands A.op A.pair A.norm_op_le A.interpolation_mem A.interpolation_norm

end Curvature.Heat.Bands.Cutoff
