import Curvature.Atoms.Setting.Fields
import Curvature.Atoms.WeakRegular.Lengths

/-!
# Entrywise differentiation and square-sum lengths

Definition 105.2 (`st:bobo6:setting`), parts (F), (N). Scalar arrays
use the entire index set. A connection matrix instead uses the pairs
above its diagonal. The explicit frame sum is over derivative directions
and never differentiates the internal indices.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms
open Connection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t) {ι : Type*}

/-- Include real and complex scalar arrays with their Euclidean lengths. -/
def entriesSq {V : Type*} [Norm V] [Fintype ι] (f : ι → V) := ∑ b, ‖f b‖ ^ 2

theorem entriesSq_real [Fintype ι] (f : ι → ℝ) : entriesSq f = arraySq f := by
  simp only [entriesSq, arraySq, Real.norm_eq_abs, sq_abs]

def derivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : M → ι → V) (p : M) (i : Fin 4) (b : ι) :=
  mvfderiv I (fun q => u q b) p (C.e i p)

theorem derivative_real (u : M → ι → ℝ) (p : M) (i : Fin 4) :
    derivative C u p i = entries (D I (C.e i)) u p := rfl

def spatialDerivativeSq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype ι] (u : M → ι → V) (p : M) :=
  ∑ i : Fin 3, entriesSq (derivative C u p i.succ)

def fullDerivativeSq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype ι] (u : M → ι → V) (p : M) :=
  ∑ i, entriesSq (derivative C u p i)

def spatialMatrixDerivativeSq (u : M → Mat) (p : M) :=
  ∑ i : Fin 3, upperSquares (matrix (D I (C.e i.succ)) u p)

def fullMatrixDerivativeSq (u : M → Mat) (p : M) :=
  ∑ i : Fin 4, upperSquares (matrix (D I (C.e i)) u p)

namespace NullFace
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
    [IsManifold (𝓡∂ 3) ∞ N] {j : N → M} {a b : ℝ} (h : NullFace I g t a b j)

/-- Both derivatives on the face are applied to the restricted entries. -/
def generatorArray (u : M → ι → ℝ) (p : N) (i : ι) :=
  h.Lf (fun q => u (j q) i) p

def screenArraySq [Fintype ι] (u : M → ι → ℝ) (p : N) :=
  ∑ i, h.sectionGradient (fun q => u (j q) i) p ^ 2

omit [IsManifold (𝓡∂ 3) ∞ N] in
theorem generatorArray_apply {u : M → ι → ℝ} (hu : ∀ i, SmoothScalar I (fun q => u q i))
    (p : N) (i : ι) :
    h.generatorArray u p i = mvfderiv I (fun q => u q i) (j p) (h.L p) := by
  have he := mfderiv_comp_apply p ((hu i).mdifferentiable (j p))
    (h.smooth.mdifferentiable (by simp) p) (h.generator p)
  rw [h.d_generator] at he
  exact he

end NullFace
end Curvature.Atoms
