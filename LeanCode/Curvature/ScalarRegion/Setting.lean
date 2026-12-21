import Curvature.ScalarRegion.Setting.Projection
import Curvature.Cartan.MixedNorms

/-!
# Reference cuts and scalar norms

Definition 124.1 (`st:scalar-region:setting`). Both outer suprema
are pointwise suprema in the extended nonnegative reals. Only the
mixed norms take an essential supremum in time. The graph input in
`SpacelikeGraph.input` uses the full supplied graph.
-/

open Filter MeasureTheory Module Set
open scoped ENNReal NNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.ScalarRegion
open Cartan
open Harmonic (X)
open Temporal (Leaf)
open Connection (Setting)

local notation "S" => 𝓘(ℝ,X)

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} {C : Setting I g t} {J : Time.Domain} {a : J} {b : ℝ}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    {Φ : ℝ × Leaf J t a → M} {Γ : Type*} [MeasurableSpace Γ] [MeasurableSpace M]
    {ν : Measure Γ} {C₀ η : ℝ} {K : Type*} [Fintype K]

structure Configuration (h : ReferenceSlab C J a b Φ) (ν : Measure Γ) (C₀ η : ℝ)
    (Ω : Set M) (z : K → M → ℝ) where
  small : η ∈ Ioc (0:ℝ) 1
  borel : MeasurableSet Ω
  phase : PhaseFamily h C₀ ν
  smooth : SmoothNear I Ω z

variable [BorelSpace M] [SecondCountableTopology M] (h : ReferenceSlab C J a b Φ)
    (Ω : Set M) (z : K → M → ℝ)

def spatialCut (Ω : Set M) (s : J) : Set (Leaf J t s) := Subtype.val ⁻¹' Ω

def energy : ℝ≥0∞ :=
  ⨆ s : J, eLpNorm (fun q : Leaf J t s => partialLength C z q.val) 2
    ((h.μ s).restrict (spatialCut Ω s))

variable {h} (P : PhaseFamily h C₀ ν)

def faceNorm (γ : Γ) (w : Angular.Sphere) (v : ℝ) :=
  eLpNorm (fun q : P.faceSet γ w v => derivativeLength (cutDerivative P z γ w q.val)) 2
    ((P.faceMeasure γ w v).restrict (Subtype.val ⁻¹' Ω))

def flux : ℝ≥0∞ := ⨆ γ, ⨆ w, ⨆ v, faceNorm Ω z P γ w v

def total : ℝ≥0∞ := energy h Ω z + flux Ω z P

theorem faceNorm_zero (γ : Γ) (w : Angular.Sphere) (v : ℝ)
    (hn : ¬ (interior (P.cut γ)).Nonempty) : faceNorm Ω z P γ w v = 0 := by
  rw [faceNorm,P.face_empty γ w hn,Measure.restrict_zero,eLpNorm_measure_zero]

theorem flux_empty [IsEmpty Γ] : flux Ω z P = 0 := by simp [flux]

variable [MeasurableSpace E] [BorelSpace E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℝ E) {m : M → ℝ≥0}

attribute [local instance] Cartan.ReferenceSlab.leafCountable

def mixed (p q : ℝ≥0∞) (A : Mixed.Version (h.spacetime e) Ω m) :=
  h.slab.mixedSize e (EuclideanSpace.basisFun (Fin 3) ℝ) (.lp p) q A

theorem mixed_eq (p q : ℝ≥0∞) (A B : Mixed.Version (h.spacetime e) Ω m) :
    mixed Ω e p q A = mixed Ω e p q B :=
  h.slab.mixedSize_eq e (EuclideanSpace.basisFun (Fin 3) ℝ) A B (.lp p) q

def spacetimeNorm (h : ReferenceSlab C J a b Φ) (p : ℝ≥0∞) :=
  eLpNorm (fun q => arrayLength (fun i => z i q)) p ((h.spacetime e).restrict Ω)

end Curvature.ScalarRegion
