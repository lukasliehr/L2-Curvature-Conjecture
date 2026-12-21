import Curvature.Geometry.Temporal.Regularity.Frame
import Curvature.Geometry.NormalEvolution.Basic

/-!
# Components in normal parameters

Definition 10.47 and Lemma 10.49. All time derivatives are taken on the
given interval. Labels and the ambient coordinate map are independent
choices. The two open chart domains in a representation are explicit.

See `st:fd010-1:normal-data`.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Temporal
open Harmonic (X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M} {J : Time.Domain}
    {t : M → ℝ} {F : ℝ × N → M}

local notation "S" => 𝓘(ℝ, X)

open Sobolev (axis)
open RicciCoordinates (Mat)

namespace Parametrization

abbrev G (_P : Parametrization I g J t F) (χ : OpenPartialHomeomorph N X) (z : Model) : Mat 3 :=
  Harmonic.metricMatrix χ (_P.metric z.1) z.2

abbrev n (_P : Parametrization I g J t F) (χ : OpenPartialHomeomorph N X) (z : Model) :=
  lapse I g t (inLabels F χ z)

abbrev T (_P : Parametrization I g J t F) (χ : OpenPartialHomeomorph N X) (a : M) (z : Model) :=
  chartD I a (inLabels F χ z) (normal I g t (inLabels F χ z))

abbrev e (_P : Parametrization I g J t F) (χ : OpenPartialHomeomorph N X)
    (a : M) (i : Fin 3) (z : Model) := labelD I F χ a z (axis i)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [∀ s : J, ChartedSpace X (Leaf J t s)]

abbrev K (P : Parametrization I g J t F) (h : Space I g J t)
    (χ : OpenPartialHomeomorph N X) (z : Model) : Mat 3 :=
  Harmonic.metricMatrix χ (P.second h z.1) z.2

abbrev electricMatrix (P : Parametrization I g J t F) (h : Space I g J t)
    (χ : OpenPartialHomeomorph N X) (z : Model) : Mat 3 :=
  Matrix.of fun i j => P.electric h z.1 (χ.symm z.2)
    (mfderiv S S χ.symm z.2 (axis i)) (mfderiv S S χ.symm z.2 (axis j))

abbrev normalRicci (_P : Parametrization I g J t F) (h : Space I g J t)
    (χ : OpenPartialHomeomorph N X) (z : Model) : ℝ :=
  h.slab.metric.ricciValue (inLabels F χ z)
    (normal I g t (inLabels F χ z)) (normal I g t (inLabels F χ z))

end Parametrization
end Curvature.Temporal
