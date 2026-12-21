import Curvature.Fourier.TimeSlices.Slices
import Curvature.Fourier.TimeSlices.Trace.Average
import Curvature.Fourier.TimeSlices.Trace.Limit

/-!
# Time representatives, slab derivatives and the initial trace

The initial trace estimate (Lemma 4.48, `st:fourier:slab-initial`)
works for scalar complex functions on the plane and, with the
same proof and constants, for a complex Hilbert target in any
finite spatial dimension.
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions
noncomputable section

namespace Curvature.Fourier.TimeSlices
open Sobolev (L2Class Hs)
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : ℝ} {v w : ℝ → L2Class d E} {u : ℝ → Hs 1 d E}

theorem slab_initial (hT : 0 < T) (hv : ContinuousOn v (Icc 0 T))
    (hu : MemLp u 2 (length 0 T)) (hw : MemLp w 2 (length 0 T))
    (he : ∀ᵐ r ∂length 0 T, Hs.physical zero_le_one (u r) = v r)
    (hd : WeakTime 0 T v w) :
    ∃ z : Hs (1/2) d E, Hs.physical (by norm_num) z = v 0 ∧
      ‖z‖^2 ≤ T⁻¹ * (eLpNorm u 2 (length 0 T)).toReal^2 +
        2 * (eLpNorm u 2 (length 0 T)).toReal * (eLpNorm w 2 (length 0 T)).toReal :=
  Trace.member (v 0) (by positivity) (Trace.average hT hv hu hw he hd)

end Curvature.Fourier.TimeSlices
