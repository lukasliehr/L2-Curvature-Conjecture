import Curvature.Optical.Massive.Arrays.Real
import Curvature.Sharp.Sobolev.Real
import Curvature.Sobolev.Embedding

/-!
# List embeddings independent of the dimension of the output space

Use the real and complex Fourier realizations with their native
square-sum norms. The order-three-halves bound is stated on the
physical a.e. class, using the continuous representative to bound it.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal ContDiff Topology Distributions Real
noncomputable section

namespace Curvature.Optical.Massive.Arrays

open Sharp (X Cutoff)
open Sharp.ProductEnvelope (RealH)
open Sobolev (Hs L2Class)
open Sobolev.VectorDistribution (complexInjection realInjection L1Loc Test embedTest
  evaluate schwartz complexInjection_apply realInjection_apply)
open Initial.ForcedStrip (Norms.Represents)
open Optical.CutTrace (size)

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ] {a b d B C : ℝ}

set_option maxHeartbeats 600000

open Sharp.PlaneSobolev (half_range)
open Sobolev (embeddingConstant)

def supCost : ℝ := (embeddingConstant 2 (3/2)).toReal
def fourCost := Sharp.PlaneSobolev.C (1/2)

theorem Bound.four {f : X → E} (h : Bound (1/2) f B) :
    eLpNorm f 4 volume ≤ ENNReal.ofReal fourCost * ENNReal.ofReal B := by
  obtain ⟨_,u,hu,he⟩ := h
  rw [← eLpNorm_congr_ae he]
  exact (Sharp.PlaneSobolev.real_four u).trans
    (mul_le_mul_right ((ofReal_norm u).symm.trans_le (ENNReal.ofReal_le_ofReal hu)) _)

theorem Bound.sup {f : X → E} (h : Bound (3/2) f B) :
    eLpNorm f ⊤ volume ≤ ENNReal.ofReal supCost * ENNReal.ofReal B := by
  obtain ⟨ha,u,hu,he⟩ := h
  have hd : ((2:ℕ):ℝ)/2 < 3/2 := by norm_num
  rw [← eLpNorm_congr_ae he,← eLpNorm_congr_ae (Hs.realRepresentative_ae hd u ha),
    ← Sobolev.continuous_sup_eq_eLpNorm (Hs.realRepresentative_continuous hd u)]
  refine iSup_le fun x => ?_
  rw [← ofReal_norm,← ENNReal.ofReal_mul (show 0 ≤ supCost from ENNReal.toReal_nonneg)]
  exact ENNReal.ofReal_le_ofReal ((Hs.realRepresentative_bound hd u x).trans
    (mul_le_mul_of_nonneg_left hu ENNReal.toReal_nonneg))

section Complex

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [CompleteSpace Z]

theorem complex_four (v : Hs (1/2) 2 Z) :
    eLpNorm (Hs.physical half_range.1.le v) 4 volume ≤ ENNReal.ofReal fourCost * ‖v‖ₑ :=
  Sharp.PlaneSobolev.four v

theorem complex_sup (v : Hs (3/2) 2 Z) :
    eLpNorm (Hs.physical (by norm_num) v) ⊤ volume ≤ ENNReal.ofReal supCost * ‖v‖ₑ := by
  have hd : ((2:ℕ):ℝ)/2 < 3/2 := by norm_num
  rw [← eLpNorm_congr_ae (Hs.representative_ae hd v (by norm_num)),
    supCost,ENNReal.ofReal_toReal ((Sobolev.embeddingConstant_lt_top_iff 2 (3/2)).mpr hd).ne,
    ← ofReal_norm]
  exact (Hs.representative_sup hd v).2

end Complex
end Curvature.Optical.Massive.Arrays
