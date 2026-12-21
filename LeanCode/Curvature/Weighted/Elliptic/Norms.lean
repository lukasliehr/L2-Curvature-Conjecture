import Curvature.Weighted.Elliptic.Basic
import Curvature.Introduction.Maximal.Constraints
import Curvature.Tensor.Derivative.Charts
import Curvature.Weighted.EllipticNorms.Arrays

/-!
# Partition norms

For `st:weighted-elliptic-b:AE-class`, real arrays have their Euclidean
length in all tensor slots. End norms count each multi-index once. Core
norms use the integer Fourier coefficients, with the Hilbert space
interpretation proved in `Elliptic.Fourier`. All sizes are extended so
that order zero applies to measurable fields of infinite size as well.
-/

open Filter MeasureTheory Set IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Weighted.Elliptic

local notation "I" => 𝓘(ℝ, X)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [ConnectedSpace M] [T2Space M] [SecondCountableTopology M]
    {g : BilinearField I M} {hg : IsRiemannian I g}
variable {a b s : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At integer order, the Fourier square is the multinomial-weighted sum. -/
def coreSq (s : ℕ) (f : X → E) : ℝ≥0∞ :=
  ∑ α : JetIndex s, (Sobolev.coefficient s α.val : ℝ≥0∞) *
    eLpNorm (derivative ⊤ α.val f) 2 volume ^ 2

theorem coreSq_zero (f : X → E) : coreSq 0 f = eLpNorm f 2 volume ^ 2 := by
  rw [coreSq,Finset.sum_eq_single (zeroIndex 0)]
  · rw [Sobolev.coefficient_factorial (zeroIndex 0).property,zeroIndex_val,derivative_zero]
    simp
  · exact fun a _ ha => (ha (jetIndex_zero a)).elim
  · simp

abbrev Components (a b : ℕ) := EuclideanSpace ℝ (Tensor.Index (Fin 3) a b)

def components (c : OpenPartialHomeomorph M X) (T : Tensor.Field X M a b)
    (x : X) : Components a b :=
  WithLp.toLp 2 fun i => Tensor.chartArray Initial.basis c T x i.1 i.2

def target (c : OpenPartialHomeomorph M X) : Region := ⟨c.target,c.open_target⟩

def LocalScalar (s : ℕ) (u : M → ℝ) : Prop :=
  ∀ c ∈ maximalAtlas I ∞ M, LocalSobolev (target c) s (u ∘ c.symm)

/-- Local Borel classes for all coordinate arrays of a measurable tensor. -/
def MeasTensor (T : Tensor.Field X M a b) : Prop :=
  ∀ c ∈ maximalAtlas I ∞ M, AEStronglyMeasurable (components c T) (volume.restrict c.target)

def LocalTensor (s : ℕ) (T : Tensor.Field X M a b) : Prop :=
  ∀ c ∈ maximalAtlas I ∞ M, LocalSobolev (target c) s (components c T)

namespace CoreAtlas

variable (A : CoreAtlas M)

/-- The chart is always restricted before the inverse is evaluated. -/
def piece (q : A.Index) (v : X → E) : X → E :=
  (A.chart q).target.indicator fun y => A.ζ q ((A.chart q).symm y) • v y

def scalarPiece (u : M → ℝ) (q : A.Index) : X → ℝ :=
  A.piece q (u ∘ (A.chart q).symm)

def tensorPiece (T : Tensor.Field X M a b) (q : A.Index) : X → Components a b :=
  A.piece q (components (A.chart q) T)

def pieceSq (s : ℕ) (δ : ℝ) : A.Index → (X → E) → ℝ≥0∞ :=
  Sum.elim (fun _ => normSq ⊤ s δ) (fun _ => coreSq s)

def partitionSq (s : ℕ) (δ : ℝ) (z : A.Index → X → E) : ℝ≥0∞ :=
  ∑ q, A.pieceSq s δ q (z q)

def partitionNorm (s : ℕ) (δ : ℝ) (z : A.Index → X → E) : ℝ≥0∞ :=
  A.partitionSq s δ z ^ (1 / 2 : ℝ)

def scalarNorm (s : ℕ) (δ : ℝ) (u : M → ℝ) := A.partitionNorm s δ (A.scalarPiece u)

def tensorNorm (s : ℕ) (δ : ℝ) (T : Tensor.Field X M a b) :=
  A.partitionNorm s δ (A.tensorPiece T)

def MemScalar (s : ℕ) (δ : ℝ) (u : M → ℝ) : Prop :=
  LocalScalar s u ∧ A.scalarNorm s δ u < ⊤

def MemTensor (s : ℕ) (δ : ℝ) (T : Tensor.Field X M a b) : Prop :=
  LocalTensor s T ∧ A.tensorNorm s δ T < ⊤

theorem partitionNorm_sq (s : ℕ) (δ : ℝ) (z : A.Index → X → E) :
    A.partitionNorm s δ z ^ 2 = A.partitionSq s δ z := by
  rw [partitionNorm,one_div,← ENNReal.rpow_two,ENNReal.rpow_inv_rpow two_ne_zero]

theorem partitionSq_eq (s : ℕ) (δ : ℝ) (z : A.Index → X → E) :
    A.partitionSq s δ z =
      (∑ i, normSq ⊤ s δ (z (.inl i))) + ∑ j, coreSq s (z (.inr j)) := by
  rw [partitionSq,Fintype.sum_sum_type]
  rfl

theorem pieceSq_zero (δ : ℝ) (q : A.Index) (v : X → E) :
    A.pieceSq 0 δ q v =
      (eLpNorm (fun x => (Sum.elim (fun _ => factor δ 0 x) (fun _ => (1:ℝ)) q) • v x)
        2 volume) ^ 2 := by
  cases q with
  | inl i =>
    change normSq ⊤ 0 δ v = _
    rw [← weightedNorm_sq,weightedNorm_zero,vol,Opens.coe_top,Measure.restrict_univ]
    rfl
  | inr j =>
    change coreSq 0 v = _
    simp [coreSq_zero]

def fourth (u : M → ℝ) := ∑ q, eLpNorm (hessian ⊤ (A.scalarPiece u q)) 4 volume

def xNorm (δ : ℝ) (u : M → ℝ) := A.scalarNorm 2 δ u + A.fourth u

def MemX (δ : ℝ) (u : M → ℝ) := A.MemScalar 2 δ u ∧ A.fourth u < ⊤

end CoreAtlas

namespace AtlasData
variable [MeasurableSpace M] [BorelSpace M] (A : AtlasData hg)

def yNorm (δ : ℝ) (u : M → ℝ) := A.scalarNorm 0 (δ-2) u + eLpNorm u 4 A.μ

def MemY (δ : ℝ) (u : M → ℝ) := A.MemScalar 0 (δ-2) u ∧ MemLp u 4 A.μ

def centralYNorm (u : M → ℝ) := eLpNorm (fun p => A.w p * u p) 2 A.μ + eLpNorm u 4 A.μ

def CentralY (u : M → ℝ) := MemLp (fun p => A.w p * u p) 2 A.μ ∧ MemLp u 4 A.μ

end AtlasData

def euclideanXNorm (v : X → ℝ) :=
  weightedNorm ⊤ 2 (-1/2) v + eLpNorm (hessian ⊤ v) 4 volume

def EuclideanX (v : X → ℝ) := MemWeighted ⊤ 2 (-1/2) v ∧ MemLp (hessian ⊤ v) 4 volume

def euclideanYNorm (f : X → ℝ) :=
  eLpNorm (fun x => weight x * f x) 2 volume + eLpNorm f 4 volume

def EuclideanY (f : X → ℝ) := MemLp (fun x => weight x * f x) 2 volume ∧ MemLp f 4 volume

end Curvature.Weighted.Elliptic
