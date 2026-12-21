import Curvature.Sequence.ControlledCover.Lengths
import Curvature.Sequence.ControlledCover.Frame
import Curvature.Sequence.Bundle.Derivative
import Curvature.Sequence.DistanceCutoffs.Exhaustion
import Curvature.Measure.Mollifier

/-!
# Controlled covers

Definition `st:higher-transfer:cover` (part18.tex, lines 8250–8291).
The completed norm of a smooth section's first derivative agrees
with the norm of the ordered one-slot derivative. Completeness is
equivalent to completeness of every connected component.
-/

open Filter MeasureTheory Set Bundle FiberBundle Manifold IsManifold Module
open scoped ENNReal ContDiff Topology Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Sequence
open Harmonic (X)

local notation "I" => 𝓘(ℝ, X)
local notation "T" => TangentSpace I
local notation "R" => 𝓘(ℝ, ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {V : M → Type*} [TopologicalSpace (TotalSpace B V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
    [FiberBundle B V] [VectorBundle ℝ B V]
    {D : CovariantDerivative I B V} {Z : ∀ x, V x} {U : Set M} {p : M}

local notation "b₀" => EuclideanSpace.basisFun (Fin 3) ℝ
variable {g : BilinearField I M} (hg : IsRiemannian I g)

theorem complete_iff_components [T2Space M] : hg.LengthComplete ↔
    ∀ x : M, letI := hg.componentMetric x; CompleteSpace (connectedComponent x) := by
  refine ⟨fun hc x => ?_,DistanceCutoffs.complete_of_components hg⟩
  letI : EMetricSpace M := hg.emetric
  letI : CompleteSpace M := hg.length_complete hc
  letI : IsClosed (connectedComponent x) := isClosed_connectedComponent
  have hh : CompleteSpace (connectedComponent x) := IsClosed.completeSpace_coe
  exact hh

namespace COne

variable [SecondCountableTopology M]

theorem derivative_length_eq (D : CovariantDerivative I B V) (ho : IsOpen U)
    (hp : p ∈ U) (hZ : ContMDiffOn I ((I).prod 𝓘(ℝ,B)) ∞ (T% Z) U) :
    Bundle.length hg (Bundle.derivative hg.toSmoothMetric D
      ((Bundle.regular_scalar ho).mpr hZ) ho) p = Green.derivativeLength hg D Z p := by
  refine length_one hg D Z _ p (fun v => ?_)
  rw [show (fun _ : Fin 1 => v) = ![v] by ext i; fin_cases i; rfl]
  exact Bundle.derivative_scalar hg.toSmoothMetric D ho hp hZ v

variable [MeasurableSpace M] [BorelSpace M]

theorem scalar_norm₂ (hZ : ContMDiff I ((I).prod 𝓘(ℝ,B)) 1 (T% Z))
    [IsContMDiffRiemannianBundle I ∞ B V] :
    hg.scalarLp b₀ 2 univ (fun x => ‖Z x‖) = Bundle.norm₂ hg (Bundle.scalar X Z) := by
  have hh : Bundle.length hg (Bundle.scalar X Z) = fun x => ‖Z x‖ :=
    funext (Bundle.length_scalar hg Z)
  rw [hg.scalarLp_univ,Bundle.norm₂_basis hg _ b₀,hh]
  exact eLpNorm_completion_eq (section_length_continuous hZ).aestronglyMeasurable _

theorem derivative_norm₂ [FiniteDimensional ℝ B] [ContMDiffVectorBundle ∞ B V I]
    [IsContMDiffRiemannianBundle I ∞ B V] (hd : Current.SmoothConnection D)
    (hZ : ContMDiff I ((I).prod 𝓘(ℝ,B)) ∞ (T% Z)) :
    hg.scalarLp b₀ 2 univ (Green.derivativeLength hg D Z) =
      Bundle.norm₂ hg (Bundle.derivative hg.toSmoothMetric D
        ((Bundle.regular_scalar isOpen_univ).mpr hZ.contMDiffOn) isOpen_univ) := by
  have hh : Bundle.length hg (Bundle.derivative hg.toSmoothMetric D
      ((Bundle.regular_scalar isOpen_univ).mpr hZ.contMDiffOn) isOpen_univ) =
      Green.derivativeLength hg D Z :=
    funext fun _ => derivative_length_eq hg D isOpen_univ (mem_univ _) hZ.contMDiffOn
  rw [hg.scalarLp_univ,Bundle.norm₂_basis hg _ b₀,hh]
  exact eLpNorm_completion_eq
    (length_continuous (hZ.of_le (by simp)) hg hd).aestronglyMeasurable _

end COne
end Curvature.Sequence
