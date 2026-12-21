import Curvature.Sharp.Interpolation.Integral
import Curvature.Sharp.Interpolation.Real

/-!
# The finite interpolation domains

For `sc:sharp:interpolation`, the subspaces are the physical
ranges of the order-indexed Fourier spaces. The equalities use
the actual inherited norms and have no finiteness hypothesis.
-/

open Filter MeasureTheory FourierTransform Set
open scoped ENNReal NNReal Real Topology InnerProductSpace
noncomputable section

namespace Curvature.Sharp.Interpolation
open Sobolev (L2Class Domain Hs weight weight_pos continuous_weight)
open Curvature.Interpolation (Pair inclusion c c_pos)

variable {r s : ℝ} {d : ℕ} {E : Type*} [NormedAddCommGroup E]

open Sobolev (Complexified embedL2)

section Complex
variable [InnerProductSpace ℂ E] [CompleteSpace E]

theorem complex_finite_iff (hs : s ∈ Ioo (0:ℝ) 1) (f : L2Class 2 E) :
    (complexPair E).size s f < ⊤ ↔ f ∈ Set.range (Hs.physical hs.1.le) := by
  rw [complex_size hs,Hs.mem_range_physical_iff]
  constructor
  · intro h
    refine ⟨Sobolev.weighted_measurable s (Lp.aestronglyMeasurable _),?_⟩
    change hSize s (𝓕 f : L2Class 2 E) < ⊤
    by_contra hn
    rw [not_lt.mp hn |> top_unique,ENNReal.mul_top
      (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr (c_pos hs))).ne'] at h
    exact h.false
  · exact fun h => ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.2

theorem complex_range (hs : s ∈ Ioo (0:ℝ) 1) :
    (complexPair E).finite s = LinearMap.range (Hs.physical hs.1.le).toLinearMap := by
  ext f
  rw [Pair.mem_finite,and_iff_right (complex_total f),complex_finite_iff hs]
  rfl

theorem complex_eq (hs : s ∈ Ioo (0:ℝ) 1) (v : Hs s 2 E) :
    (complexPair E).size s (Hs.physical hs.1.le v) = ENNReal.ofReal (√(c s)) * ‖v‖ₑ := by
  rw [complex_size hs,hSize_congr s (Hs.fourier_physical _ v),hSize_frequency]

end Complex

section Real
variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem size_embed (s : ℝ) (f : L2Class 2 E) :
    (realPair E).size s f = (complexPair (Complexified E)).size s (embedL2 f) := by
  have he : (realPair E).weighted s f =
      (complexPair (Complexified E)).weighted s (embedL2 f) := by
    funext r
    rw [Pair.weighted,Pair.weighted,K_embed]
  rw [Pair.size,Pair.size,he]

theorem real_size_sq (hs : s ∈ Ioo (0:ℝ) 1) (f : L2Class 2 E) :
    (realPair E).size s f ^ 2 = ENNReal.ofReal (c s) *
      hSize s (𝓕 (embedL2 f) : L2Class 2 (Complexified E)) ^ 2 := by
  rw [size_embed,complex_size_sq hs]

theorem real_size (hs : s ∈ Ioo (0:ℝ) 1) (f : L2Class 2 E) :
    (realPair E).size s f = ENNReal.ofReal (√(c s)) *
      hSize s (𝓕 (embedL2 f) : L2Class 2 (Complexified E)) := by
  rw [size_embed,complex_size hs]

theorem real_finite_iff (hs : s ∈ Ioo (0:ℝ) 1) (f : L2Class 2 E) :
    (realPair E).size s f < ⊤ ↔ f ∈ Set.range (Hs.realPhysical hs.1.le) := by
  rw [size_embed,complex_finite_iff hs,mem_real_iff]

theorem real_range (hs : s ∈ Ioo (0:ℝ) 1) :
    (realPair E).finite s = LinearMap.range (Hs.realPhysical hs.1.le).toLinearMap := by
  ext f
  rw [Pair.mem_finite,and_iff_right (real_total f),real_finite_iff hs]
  rfl

theorem real_eq (hs : s ∈ Ioo (0:ℝ) 1) (v : Hs.realSpace s 2 E) :
    (realPair E).size s (Hs.realPhysical hs.1.le v) =
      ENNReal.ofReal (√(c s)) * ‖v‖ₑ := by
  rw [size_embed,Hs.embedL2_realPhysical,complex_eq hs]
  rfl

end Real
end Curvature.Sharp.Interpolation
