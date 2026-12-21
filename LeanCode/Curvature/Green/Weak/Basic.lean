import Curvature.Green.Comparison.Basic
import Curvature.Hilbert.ManifoldEnergy

/-!
# Local weak differentials on a Riemannian three-manifold

Definition `st:green:conventions` (3). Scalar representatives and
covectors are total functions. Only their restrictions to the given
open set are tested. Integrability of the covector uses its metric
length, while coordinate weak tests use Euclidean Lebesgue measure.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Green

open Harmonic (X volumeMeasure)
open Sobolev (HasWeakDeriv axis)

local notation "I" => 𝓘(ℝ,X)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M]

abbrev Covector (M : Type*) [TopologicalSpace M] [ChartedSpace X M] :=
  ∀ x : M, TangentSpace I x →L[ℝ] ℝ

def sharp (g : BilinearField I M) (q : Covector M) (x : M) : TangentSpace I x :=
  (g x).inverse (q x)

def pair (g : BilinearField I M) (q b : Covector M) (x : M) : ℝ :=
  q x ((g x).inverse (b x))

variable [IsManifold I ∞ M] {g : BilinearField I M} (hg : IsRiemannian I g)

include hg in
theorem lower_sharp (q : Covector M) (x : M) : g x (sharp g q x) = q x :=
  (hg.toSmoothMetric.invertible x).self_apply_inverse _

include hg in
theorem pair_eq (q b : Covector M) (x : M) :
    pair g q b x = g x (sharp g q x) (sharp g b x) := by
  rw [lower_sharp hg]
  rfl

include hg in
theorem pair_symm (q b : Covector M) (x : M) : pair g q b x = pair g b q x := by
  rw [pair_eq hg,pair_eq hg,hg.symm]

include hg in
theorem covectorLength_eq (q : Covector M) (x : M) :
    covectorLength g q x = Real.sqrt (g x (sharp g q x) (sharp g q x)) := by
  rw [lower_sharp hg]
  rfl

include hg in
theorem covectorLength_sq (q : Covector M) (x : M) :
    covectorLength g q x ^ 2 = pair g q q x := by
  rw [covectorLength_eq hg,pair_eq hg,Real.sq_sqrt]
  by_cases hx : sharp g q x = 0
  · rw [hx,map_zero]
  · exact (hg.positive x _ hx).le

variable [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] [T2Space M]

/-- Compact-subset convention for all Lebesgue exponents. -/
def LocalLp {N : Type*} [TopologicalSpace N] [MeasurableSpace N]
    {E : Type*} [NormedAddCommGroup E] (μ : Measure N) (O : Set N) (p : ℝ≥0∞) (f : N → E) : Prop :=
  ∀ K ⊆ O, IsCompact K → MemLp f p (μ.restrict K)

/-- Measurability in the coordinate frames on patches of the open set,
and local integrability measured in the metric dual. -/
structure CovectorLocalLp (hg : IsRiemannian I g) (O : Set M) (p : ℝ≥0∞)
    (q : Covector M) : Prop where
  length : LocalLp (volumeMeasure hg) O p (covectorLength g q)
  measurable : ∀ χ ∈ maximalAtlas I ∞ M, χ.source ⊆ O → ∀ i : Fin 3,
    AEStronglyMeasurable (fun y => entries χ q y i) (volume.restrict χ.target)

structure WeakDifferential (hg : IsRiemannian I g) (O : Set M) (f : M → ℝ)
    (q : Covector M) : Prop where
  isOpen : IsOpen O
  value : LocalLp (volumeMeasure hg) O 1 f
  differential : CovectorLocalLp hg O 1 q
  chart : ∀ χ ∈ maximalAtlas I ∞ M, χ.source ⊆ O → ∀ i : Fin 3,
    HasWeakDeriv volume ⟨χ.target,χ.open_target⟩ [axis i] (f ∘ χ.symm)
      (fun y => entries χ q y i)

/-- Local H¹ with a specified weak derivative. -/
structure HasH1Loc (hg : IsRiemannian I g) (O : Set M) (f : M → ℝ)
    (q : Covector M) : Prop extends WeakDifferential hg O f q where
  value_two : LocalLp (volumeMeasure hg) O 2 f
  differential_two : CovectorLocalLp hg O 2 q

def H1Loc (hg : IsRiemannian I g) (O : Set M) (f : M → ℝ) : Prop :=
  ∃ q, HasH1Loc hg O f q

end Curvature.Green
