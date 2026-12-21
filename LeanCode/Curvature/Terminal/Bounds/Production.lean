import Curvature.Terminal.Bounds.Majorant
import Curvature.Terminal.Setting

/-!
# The harmonic datum that produces a joined pair

Definition `terminal:bounds`, part (1). The uniform estimate tests
every harmonic datum producing the same pair by the prescribed
extension on the unit ball. The ambient model can have boundary.
-/

open Filter MeasureTheory Metric Module Set IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Terminal
open Harmonic (X)
open Registration (NormalizedInput joined)
open Extension.Classical (Choices Setup ReferenceData matrixField)
open DivCurl (TimeOrientation MaximalVacuum)

local notation "S" => 𝓘(ℝ,X)
variable {c : Choices} {s : Setup c} {cStar Cext M η : ℝ}

section Data

variable {F K Y N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace N]
    [ChartedSpace X Y] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    [IsManifold S ∞ Y] [IsManifold J ∞ N]
    {g : BilinearField J N} {j : Y → N} {T : ∀ p : Y, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := X) g j T o)
    (χ : OpenPartialHomeomorph Y X)

def Produces (z : Domain s cStar η) : Prop :=
  ∃ D : ReferenceData s, joined D = z.val ∧
    EqOn (matrixField D.input.g) (metric (g := g) (j := j) χ) (ball 0 1) ∧
    EqOn (matrixField D.input.k) (second h χ) (ball 0 1)

end Data

/-- All indices, including repetitions and zero indices, count in
the length and contribute to the product. -/
def ProductBound (D : ℕ → ℝ≥0∞) (L η : ℝ) (p : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ i : Fin k → ℕ, (∑ a, i a) ≤ p →
    (∏ a, D (i a)) ≤ ENNReal.ofReal L * ENNReal.ofReal η ^ (k-1) * D (∑ a, i a)

/-- Uniformity over both spacetime and slice carriers. The four final
universe parameters are for the slice, spacetime, normed model and
chart model respectively. -/
def CapBounds.{u,v,m,n,f,l} (A : NormalizedInput.{u,v} s cStar Cext M η)
    (b L : ℕ → ℝ) : Prop :=
  ∀ {Y : Type m} {N : Type n} {F : Type f} {K : Type l}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace Y] [TopologicalSpace N]
    [ChartedSpace X Y] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    [IsManifold S ∞ Y] [IsManifold J ∞ N]
    [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {g : BilinearField J N} {j : Y → N} {T : ∀ p : Y, TangentSpace J (j p)}
    {o : TimeOrientation J g} (h : MaximalVacuum (E := X) g j T o)
    (χ : OpenPartialHomeomorph Y X) {p : ℕ}, Setting h χ p η →
    ∀ z : Domain s cStar η, Produces h χ z →
      majorant A z p ≤ ENNReal.ofReal (b p) * (jetSize h χ p + ENNReal.ofReal η) ∧
      ProductBound (majorant A z) (L p) η p

end Curvature.Terminal
