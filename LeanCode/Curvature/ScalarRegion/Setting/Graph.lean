import Curvature.Cartan.Slab

/-!
# Graph and observer data for regional scalar norms

Definition 124.1 (`st:scalar-region:setting`), G2 and G4. The
tangential gradient differentiates the restriction. The normal
derivative still uses the ambient first differential.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion
open Cartan
open Harmonic (X)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {C : Connection.Setting I g t}
    {K : Type*}

/-- Smoothness on a relative open neighbourhood, including all
time faces of that neighbourhood. -/
def SmoothNear (I : ModelWithCorners ℝ E H) (D : Set M) (z : K → M → ℝ) : Prop :=
  ∃ V : Set M, IsOpen V ∧ D ⊆ V ∧ ∀ i p, p ∈ V →
    ∀ a, p ∈ (extChartAt I a).source → ∃ τ U, ScalarRepresentative I (z i) a p τ U

variable {H' U : Type*} [TopologicalSpace H'] [TopologicalSpace U] [ChartedSpace H' U]
    {S : ModelWithCorners ℝ X H'} [IsManifold S ∞ U] {j : U → M}

/-- The norm uses just the induced geometry of the graph. The same
definition also applies to a spacelike embedded hypersurface. -/
structure SpacelikeGraph (C : Connection.Setting I g t) (S : ModelWithCorners ℝ X H')
    [IsManifold S ∞ U] (j : U → M) where
  embedding : Topology.IsEmbedding j
  smooth : ContMDiff S I ∞ j
  extension : HasChartExtensions S I j
  immersion : ∀ p : U, Function.Injective (mfderiv S I j p)
  induced : IsRiemannian S (inducedField S I j g)
  T₀ : ∀ p : U, TangentSpace I (j p)
  unit : ∀ p, g (j p) (T₀ p) (T₀ p) = -1
  future : ∀ p, g (j p) (T₀ p) (normal I g t (j p)) < 0
  perpendicular : ∀ p v, g (j p) (T₀ p) (mfderiv S I j p v) = 0

def arrayLength [Fintype K] (z : K → ℝ) := Real.sqrt (∑ i, z i ^ 2)

namespace SpacelikeGraph

variable (A : SpacelikeGraph C S j)

def derivative (z : M → ℝ) (p : U) := mvfderiv I z (j p) (A.T₀ p)

def tangent (S : ModelWithCorners ℝ X H') (g : BilinearField I M)
    (j : U → M) (z : M → ℝ) := gradient S (inducedField S I j g) (z ∘ j)

def tangentLength [Fintype K] (S : ModelWithCorners ℝ X H') (g : BilinearField I M)
    (j : U → M) (z : K → M → ℝ) (p : U) :=
  Real.sqrt (∑ i, inducedField S I j g p (tangent S g j (z i) p) (tangent S g j (z i) p))

def observer {r s : ℕ} (p : U) (Z : Tensor (TangentSpace I (j p)) r s) : ℝ :=
  C.metric.observerNorm (A.unit p) Z

variable [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]

def μ : Measure U :=
  A.induced.toSmoothMetric.volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ)

def input [Fintype K] (z : K → M → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun p => arrayLength (fun i => z i (j p))) 2 A.μ +
    eLpNorm (tangentLength S g j z) 2 A.μ +
    eLpNorm (fun p => arrayLength (fun i => A.derivative (z i) p)) 2 A.μ

end SpacelikeGraph

def observer (C : Connection.Setting I g t) {r s : ℕ} (p : M)
    (Z : Tensor (TangentSpace I p) r s) : ℝ :=
  C.metric.observerNorm (normal_unit (C.timelike p)) Z

/-- Components of the actual mixed covariant derivative, with the
newest direction first among the lower slots. -/
def Dcomponents {ι : Type*} [Fintype ι] [DecidableEq ι] (C : Connection.Setting I g t)
    (b : Basis ι ℝ E) {r s : ℕ} (Z : Cap.Ambient I M r s) (p : M) :=
  letI := tangent_finite I p
  Tensor.components (C.frame p) r (s+1) (Cap.localDerivative C.atlas g b Z p)

end Curvature.ScalarRegion
