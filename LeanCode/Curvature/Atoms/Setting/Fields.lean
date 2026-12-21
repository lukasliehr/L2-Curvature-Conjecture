import Curvature.Connection.Entries.Algebra

/-!
# Framed scalar derivatives, stress and deformation

Definition 105.2 (`st:bobo6:setting`), parts (F) and (Q). The connection
matrix here has its first index lowered. Its length counts each skew
pair once. Stress and deformation are actual symmetric bilinear fields.
-/

open Filter MeasureTheory Set Module
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms
open Connection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

def full (f : M → ℝ) (p : M) (i : Fin 4) := D I (C.e i) f p

def arraySq {ι : Type*} [Fintype ι] (u : ι → ℝ) := ∑ i, u i ^ 2

def connection (μ : Fin 4) (p : M) := lower (C.A μ p)

theorem connection_entry (μ α γ : Fin 4) (p : M) :
    connection C μ p α γ = g p (C.metric.vectorDerivative (C.e γ) p (C.e μ p)) (C.e α p) :=
  C.lower_Aform p (C.e μ p) α γ

def spatialConnectionSq (p : M) := ∑ i : Fin 3, upperSquares (connection C i.succ p)

def fullConnectionSq (p : M) := upperSquares (connection C 0 p) + spatialConnectionSq C p

def connectionDerivativeSq (p : M) (μ ν : Fin 4) :=
  upperSquares (matrix (D I (C.e μ)) (connection C ν) p)

def stress (f : M → ℝ) : BilinearField I M :=
  fun p => (mvfderiv I f p).smulRight (mvfderiv I f p) -
    ((1/2 : ℝ) * g p (gradient I g f p) (gradient I g f p)) • g p

def deformation : BilinearField I M := fun p =>
  let B : E →L[ℝ] E →L[ℝ] ℝ := (g p).comp (C.metric.vectorDerivative (normal I g t) p)
  B + B.flip

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem stress_apply (f : M → ℝ) (p : M) (u v : TangentSpace I p) :
    stress (g := g) f p u v =
      mvfderiv I f p u * mvfderiv I f p v -
        (1/2) * g p (gradient I g f p) (gradient I g f p) * g p u v := rfl

theorem deformation_apply (p : M) (u v : TangentSpace I p) :
    deformation C p u v =
      g p (C.metric.vectorDerivative (normal I g t) p u) v +
      g p (C.metric.vectorDerivative (normal I g t) p v) u := rfl

theorem deformation_symm (p : M) (u v : TangentSpace I p) :
    deformation C p u v = deformation C p v u := add_comm _ _

include C

theorem stress_symm (f : M → ℝ) (p : M) (u v : TangentSpace I p) :
    stress (g := g) f p u v = stress (g := g) f p v u := by
  rw [stress_apply, stress_apply, C.metric.symm p u v, mul_comm (mvfderiv I f p u)]

theorem stress_entry (f : M → ℝ) (p : M) (i k : Fin 4) :
    stress (g := g) f p (C.e i p) (C.e k p) =
      full C f p i * full C f p k - (1/2) * g p (C.e i p) (C.e k p) *
        ∑ μ, sign μ * (full C f p μ) ^ 2 := by
  have he : g p (gradient I g f p) (gradient I g f p) =
      ∑ μ, sign μ * (full C f p μ) ^ 2 := by
    conv_lhs => rhs; rw [C.decompose p (gradient I g f p)]
    simp only [map_sum, map_smul, smul_eq_mul, C.metric.gradient_pairing, full, D, sq, mul_assoc]
  rw [stress_apply, he, mul_right_comm (1/2 : ℝ)]
  rfl

theorem stress_time (f : M → ℝ) (p : M) :
    stress (g := g) f p (C.e 0 p) (C.e 0 p) =
      (1/2) * (C.T f p ^ 2 + arraySq (C.d f p)) := by
  rw [stress_entry, C.gram, if_pos rfl, Fin.sum_univ_succ]
  simp only [full, sign_zero, sign_succ, one_mul, Setting.T, Setting.d, arraySq]
  ring

/-- Both tensor indices are raised with the inverse spacetime metric. -/
def contraction (f : M → ℝ) (p : M) :=
  ∑ i, ∑ k, sign i * sign k * stress (g := g) f p (C.e i p) (C.e k p) *
    deformation C p (C.e i p) (C.e k p)

def bulk (f : M → ℝ) (p : M) := C.box f p * C.T f p + (1/2) * contraction C f p

end Curvature.Atoms
