import Curvature.Geometry.AtlasConnection
import Curvature.Geometry.MetricDefinitions.Core
import Curvature.Measure.ChartDensity.Embedding

/-!
# The second form on actual tangent spaces

Definition 10.34 (`st:geometry:hypersurface-def`). The normal and other
fields along the embedding take values in the ambient tangent fibres.
The derivative first differentiates the ambient components as functions
of the point of the source and then adds the ambient Christoffel term.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.Hypersurface

open Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    [FiniteDimensional ℝ F] [IsManifold J 1 N]
    {g : BilinearField J N}

/-- The ambient connection pulled back along the inclusion. -/
def derivativeAlong (hg : SmoothMetric J g) (j : M → N)
    (Y : ∀ p : M, TangentSpace J (j p)) (p : M) :
    TangentSpace I p →L[ℝ] TangentSpace J (j p) :=
  let L := chartD J (j p) (j p)
  let A (x : M) : F := chartD J (j p) (j x) (Y x)
  let D : TangentSpace I p →L[ℝ] F := mfderiv I 𝓘(ℝ, F) A p
  let Γ := christoffel (hg.representative (j p)) (extChartAt J (j p) (j p))
  L.inverse.comp (D + (Γ.flip (A p)).comp (L.comp (mfderiv I J j p)))

/-- The factor `ε` is the squared normal length, either $-1$ or $1$. -/
def signedForm (hg : SmoothMetric J g) (j : M → N)
    (Y : ∀ p : M, TangentSpace J (j p)) (ε : ℝ) : BilinearField I M := fun p =>
  ε • ((mfderiv I J j p).precomp ℝ).comp
    ((g (j p)).comp (derivativeAlong I J hg j Y p))

def secondForm (hg : SmoothMetric J g) (j : M → N)
    (T : ∀ p : M, TangentSpace J (j p)) : BilinearField I M :=
  signedForm I J hg j T (-1)

theorem signedForm_apply (hg : SmoothMetric J g) (j : M → N)
    (Y : ∀ p : M, TangentSpace J (j p)) (ε : ℝ) (p : M) (u v : TangentSpace I p) :
    signedForm I J hg j Y ε p u v =
      ε * g (j p) (derivativeAlong I J hg j Y p u) (mfderiv I J j p v) := rfl

theorem secondForm_apply (hg : SmoothMetric J g) (j : M → N)
    (T : ∀ p : M, TangentSpace J (j p)) (p : M) (u v : TangentSpace I p) :
    secondForm I J hg j T p u v =
      -g (j p) (derivativeAlong I J hg j T p u) (mfderiv I J j p v) := by
  rw [secondForm, signedForm_apply, neg_one_mul]

/-- Timelike normal projection, acting on an ambient vector. -/
def projection (g : BilinearField J N) (j : M → N) (T : ∀ p : M, TangentSpace J (j p))
    (p : M) (v : TangentSpace J (j p)) : TangentSpace J (j p) :=
  v + g (j p) v (T p) • T p

def FutureAlong (g : BilinearField J N) (j : M → N) (T : ∀ p : M, TangentSpace J (j p))
    (S : ∀ q : N, TangentSpace J q) : Prop :=
  ∀ p, g (j p) (T p) (S (j p)) < 0

end Curvature.Hypersurface
