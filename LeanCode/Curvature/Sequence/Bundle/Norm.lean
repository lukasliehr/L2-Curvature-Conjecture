import Curvature.Sequence.Bundle.Norm.Field
import Curvature.Measure.ChartDensity.Euclidean
import Curvature.Hilbert.Conventions

/-!
# The extended L² norm of a bundle field

Definition `st:sequence:bundle-setting` (3). Use the Borel volume
of the given metric. The squared norm is the nonnegative integral
of the squared fibre length, with no finiteness assumption.
-/

open Module MeasureTheory Set Bundle
open scoped ENNReal Manifold ContDiff Topology RealInnerProductSpace
noncomputable section

namespace Curvature.Sequence.Bundle

open Observer (OrthoFrame)
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [FiniteDimensional ℝ E] {g : BilinearField 𝓘(ℝ,E) M} (hg : IsRiemannian 𝓘(ℝ,E) g)
    {V : M → Type*} [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℝ (V p)]
    {p : M} {i : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : Basis ι ℝ (TangentSpace 𝓘(ℝ,E) p)}

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M]

def norm₂ (U : Field E V i) : ℝ≥0∞ :=
  eLpNorm (length hg U) 2 (hg.toSmoothMetric.volumeMeasure (stdOrthonormalBasis ℝ E))

theorem norm₂_basis (U : Field E V i) (e : OrthonormalBasis ι ℝ E) :
    norm₂ hg U = eLpNorm (length hg U) 2 (hg.toSmoothMetric.volumeMeasure e) := by
  rw [norm₂,hg.toSmoothMetric.volumeMeasure_basis (stdOrthonormalBasis ℝ E) e]

theorem norm₂_integral (U : Field E V i) (e : OrthonormalBasis ι ℝ E) :
    norm₂ hg U =
      (∫⁻ p, ENNReal.ofReal (length hg U p ^ 2) ∂hg.toSmoothMetric.volumeMeasure e) ^
        (1 / 2 : ℝ) := by
  rw [norm₂_basis hg U e,Hilbert.finite_norm_formula _ (by norm_num) (by simp)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs]

theorem norm₂_sq (U : Field E V i) (e : OrthonormalBasis ι ℝ E) :
    norm₂ hg U ^ 2 = ∫⁻ p, ENNReal.ofReal (length hg U p ^ 2) ∂hg.toSmoothMetric.volumeMeasure e := by
  rw [norm₂_integral hg U e,← ENNReal.rpow_mul_natCast]
  norm_num

theorem norm₂_finite {U : Field E V i} (e : OrthonormalBasis ι ℝ E)
    (hu : Measurable (length hg U)) :
    norm₂ hg U < ⊤ ↔ MemLp (length hg U) 2 (hg.toSmoothMetric.volumeMeasure e) := by
  rw [norm₂_basis hg U e,Hilbert.measurable_finite hu]

end Curvature.Sequence.Bundle
