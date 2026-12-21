import Curvature.Sharp.Interpolation.Endpoints
import Curvature.Heat.Scale.Operators.Pair

/-!
# Sharp quadratic interpolation on the plane

Lemma `sc:sharp:interpolation`. Both fields use the same
quadratic functional and normalization. The Fourier sizes and
the functional take extended values on the entire pivot space.
The endpoint-map estimate is the algebraic-sum theorem
`Curvature.Interpolation.Pair.interpolation_map`.
-/

open Filter MeasureTheory FourierTransform Set
open scoped ENNReal NNReal Real Topology InnerProductSpace
noncomputable section

namespace Curvature.Sharp.Interpolation
open Sobolev (L2Class Hs Complexified embedL2 weight)
open Curvature.Interpolation (Pair c c_pos)

variable {r s : ℝ} {E : Type*} [NormedAddCommGroup E]

theorem normalization (hs : s ∈ Ioo (0:ℝ) 1) :
    0 < c s ∧ ENNReal.ofReal (c s) < ⊤ ∧
      1/10 ≤ c s ∧ c s ≤ 1/(2-2*s) + 1/(2*s) :=
  ⟨c_pos hs,ENNReal.ofReal_lt_top,Curvature.Interpolation.c_bounds hs⟩

theorem complex_outside [InnerProductSpace ℂ E] [CompleteSpace E]
    (hs : s ∈ Ioo (0:ℝ) 1) {f : L2Class 2 E} (hf : f ∉ Set.range (Hs.physical hs.1.le)) :
    (complexPair E).size s f = ⊤ ∧ hSize s (𝓕 f : L2Class 2 E) = ⊤ := by
  have he := top_unique (not_lt.mp (mt (complex_finite_iff hs f).mp hf))
  refine ⟨he,?_⟩
  apply top_unique
  apply not_lt.mp
  intro h
  exact hf ((Hs.mem_range_physical_iff hs.1.le f).mpr
    ⟨Sobolev.weighted_measurable s (Lp.aestronglyMeasurable _),h⟩)

theorem real_outside [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hs : s ∈ Ioo (0:ℝ) 1) {f : L2Class 2 E} (hf : f ∉ Set.range (Hs.realPhysical hs.1.le)) :
    (realPair E).size s f = ⊤ ∧
      hSize s (𝓕 (embedL2 f) : L2Class 2 (Complexified E)) = ⊤ := by
  rw [size_embed]
  exact complex_outside hs (mt (mem_real_iff hs.1.le f).mpr hf)

theorem real_K_extended [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hr : 0 < r) (f : L2Class 2 E) :
    ENNReal.ofReal ((realPair E).K r f) ^ 2 = ∫⁻ ξ, ENNReal.ofReal (fraction r (weight ξ)) *
      ‖(𝓕 (embedL2 f) : L2Class 2 (Complexified E)) ξ‖ₑ ^ 2 := by
  rw [K_embed,complex_K_extended hr]

end Curvature.Sharp.Interpolation
