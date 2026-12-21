import Curvature.Green.Conventions.Volume
import Curvature.Green.Conventions.Sections
import Curvature.Green.Conventions.Distance
import Curvature.Green.Weak.Basic

/-!
# Green conventions for volume, tests, sections and distance

Items (1) and (2) of `st:green:conventions`. Use `Harmonic.volumeMeasure`
and `Measure.restrict` for scalar and fibre-length norms, `LocalLp`
for integrability on compact subsets, `covectorLength` for the
inverse metric and `IsRiemannian.tensorNorm` for the product metric.
The length, distance and open balls are those of
`IsRiemannian.Admissible`, `IsRiemannian.dist` and
`IsRiemannian.spatialBall`. Closed balls use `Harmonic.closedBall`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green

open Harmonic (X volumeMeasure)
local notation "I" => 𝓘(ℝ,X)
local notation "R" => 𝓘(ℝ,ℝ)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]

variable [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField I M} (hg : IsRiemannian I g) {A : Set M}

theorem scalar_norms (p : ℝ≥0∞) (hp : 1 ≤ p) (f : M → ℝ) :
    (p < ⊤ → eLpNorm f p ((volumeMeasure hg).restrict A) =
      (∫⁻ x in A, ENNReal.ofReal (|f x| ^ p.toReal) ∂volumeMeasure hg) ^ (1 / p.toReal)) ∧
    eLpNorm f ⊤ ((volumeMeasure hg).restrict A) =
      essSup (fun x => ENNReal.ofReal |f x|) ((volumeMeasure hg).restrict A) := by
  refine ⟨fun h => ?_,Spatial.extendedNorm_top⟩
  rw [Hilbert.finite_norm_formula f hp h]
  simp only [Real.norm_eq_abs]

theorem scalar_completion (p : ℝ≥0∞) {f : M → ℝ} (hf : Measurable f) (hA : MeasurableSet A) :
    hg.scalarLp (EuclideanSpace.basisFun (Fin 3) ℝ) p A f =
      eLpNorm f p ((volumeMeasure hg).restrict A) :=
  eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
    (restriction_from_completion hA (volumeMeasure hg))

theorem tensor_completion {r s : ℕ} (p : ℝ≥0∞) {F : ∀ x : M, Tensor (TangentSpace I x) r s}
    (hF : Measurable (fun x => hg.tensorNorm (F x))) (hA : MeasurableSet A) :
    hg.tensorLp (EuclideanSpace.basisFun (Fin 3) ℝ) p A F =
      eLpNorm (fun x => hg.tensorNorm (F x)) p ((volumeMeasure hg).restrict A) :=
  scalar_completion hg p hF hA

theorem scalar_representative {u : M → ℝ} (hu : NullMeasurable u (volumeMeasure hg)) :
    ∃ f : M → ℝ, Measurable f ∧ u =ᵐ[volumeMeasure hg] f :=
  exists_measurable_representative hu

end Curvature.Green
