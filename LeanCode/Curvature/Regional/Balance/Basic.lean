import Curvature.Regional.Norms
import Curvature.Bel.Comparison

/-!
# An original reference chart for a comparison region

The chart may be open in the interior or relative to the upper
time face. The metric, lapse and observer in the coordinates of the
comparison lemma are those of the given development. At a face the
parameter differential is taken within the chart source.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold Real
noncomputable section

namespace Curvature.Regional.Balance
open Registration
open Bel (ChartPoint ChartSpace Region)
open Angular (Sphere)
open Extension.Classical (Choices Setup ReferenceData)
local notation "L" => 𝓡∂ 4
local notation "D₄" => 𝓘(ℝ,ChartPoint)
local notation "S" => 𝓘(ℝ,ChartSpace)
local notation "E₄" => EuclideanSpace ℝ (Fin 4)

variable {terminal : Bool}

structure Chart (R : UnitSlab terminal) (B : Region) where
  e : PartialEquiv ChartPoint R.M
  source : e.source = B.O
  target_open : IsOpen e.target
  smooth : ContMDiffOn D₄ L ∞ e.toFun B.O
  inverse : ContMDiffOn L D₄ ∞ e.invFun e.target
  germs : ∀ z ∈ B.O, ∀ a : R.M, e.toFun z ∈ (extChartAt L a).source →
    Coarea.ExtendsAt ∞ B.O z (extChartAt L a ∘ e.toFun)
  clock : ∀ z ∈ B.O, R.τ (e.toFun z) = z.1
  metric : ∀ z ∈ B.O, ∀ u v : ChartPoint,
    R.g (e.toFun z) (mfderivWithin D₄ L e.toFun B.O z u)
      (mfderivWithin D₄ L e.toFun B.O z v) = B.g z u v
  lapse : ∀ z ∈ B.O, R.n (e.toFun z) = B.n z
  observer : ∀ z ∈ B.O, mfderivWithin D₄ L e.toFun B.O z (B.T z) = R.T (e.toFun z)

namespace Chart
variable {R : UnitSlab terminal} {B : Region} (A : Chart R B) {z : ChartPoint}

abbrev Y := A.e.toFun
abbrev dY (z : ChartPoint) : ChartPoint →L[ℝ] TangentSpace L (A.Y z) :=
  mfderivWithin D₄ L A.Y B.O z
def D := A.Y '' B.omega

theorem mem_source (hz : z ∈ B.O) : z ∈ A.e.source := A.source.symm ▸ hz

theorem mem_target (hz : z ∈ B.O) : A.Y z ∈ A.e.target := A.e.map_source' (A.mem_source hz)

theorem compact : IsCompact A.D :=
  B.compact.image_of_continuousOn (A.smooth.continuousOn.mono B.omega_subset)

theorem invertible (hz : z ∈ B.O) : (A.dY z).IsInvertible := by
  have hi : Function.Injective (A.dY z) := by
    intro u v he
    apply (B.invertible hz).injective
    apply ContinuousLinearMap.ext
    intro w
    rw [← A.metric _ hz,← A.metric _ hz]
    exact congrArg (fun x => R.g (A.Y z) x (A.dY z w)) he
  letI := tangent_finite L (A.Y z)
  have he : finrank ℝ ChartPoint = finrank ℝ (TangentSpace L (A.Y z)) := by
    rw [tangent_finrank]
    exact Einstein.spacetime.toLinearEquiv.finrank_eq
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (A.dY z).toLinearMap) he).mp hi
  letI : T2Space (TangentSpace L (A.Y z)) := inferInstanceAs (T2Space E₄)
  exact ⟨(LinearEquiv.ofBijective (A.dY z).toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

end Chart
end Curvature.Regional.Balance
