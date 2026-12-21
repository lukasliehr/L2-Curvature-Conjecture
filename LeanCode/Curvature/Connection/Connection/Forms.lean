import Curvature.Connection.Setting.Operators

/-!
# Connection and curvature in the moving frame

Definition 37.2 (`st:connection:connection`). The one-form and two-form
are linear maps of actual tangent fibres. The value in the frame and
the action on the basis determine each other.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

namespace Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

def Aform (p : M) : TangentSpace I p →ₗ[ℝ] Mat where
  toFun v := Matrix.of fun i j =>
    (C.frame p).repr (C.metric.vectorDerivative (C.e j) p v) i
  map_add' u v := by ext i j; simp
  map_smul' c u := by ext i j; simp

def A (μ : Fin 4) (p : M) := C.Aform p (C.e μ p)
def raisedA (μ : Fin 4) (p : M) := sign μ • C.A μ p
def squareA (p : M) := ∑ μ, C.raisedA μ p * C.A μ p
def spatialA (i : Fin 3) := C.A i.succ
def temporalA := C.A 0
def fullA := (C.spatialA, C.temporalA)
def r (i : Fin 3) (p : M) := rot (C.spatialA i p)
def q (p : M) := rot (C.temporalA p)

theorem squareA_eq (p : M) :
    C.squareA p = -(C.A 0 p ^ 2) + ∑ i : Fin 3, C.A i.succ p ^ 2 := by
  simp [squareA, Fin.sum_univ_succ, raisedA, sq]

theorem Aform_entry (p : M) (X : TangentSpace I p) (i j : Fin 4) :
    C.Aform p X i j = sign i * g p (C.metric.vectorDerivative (C.e j) p X) (C.e i p) :=
  C.coord p _ i

theorem lower_Aform (p : M) (X : TangentSpace I p) (i j : Fin 4) :
    lower (C.Aform p X) i j = g p (C.metric.vectorDerivative (C.e j) p X) (C.e i p) := by
  rw [lower, Matrix.of_apply, C.Aform_entry, ← mul_assoc, sign_mul, one_mul]

theorem derivative_frame (p : M) (v : TangentSpace I p) (j : Fin 4) :
    C.metric.vectorDerivative (C.e j) p v = ∑ i, C.Aform p v i j • C.e i p :=
  ((C.frame p).sum_repr _).symm

theorem smooth_Aform {X : ∀ p : M, TangentSpace I p} (hX : SmoothField I X)
    (i j : Fin 4) : SmoothScalar I (fun p => C.Aform p (X p) i j) := by
  simp_rw [C.Aform_entry]
  exact (SmoothScalar.constant _).mul (C.metric.smooth_pair
    (C.metric.smooth_vectorDerivative C.atlas hX (C.smooth j)) (C.smooth i))

theorem smooth_A (μ i j : Fin 4) : SmoothScalar I (fun p => C.A μ p i j) :=
  C.smooth_Aform (C.smooth μ) i j

def structureCoeff (μ ν κ : Fin 4) (p : M) :=
  (C.frame p).repr (bracket C.metric.toSmoothMetric (C.e μ) (C.e ν) p) κ

theorem bracket_frame (μ ν : Fin 4) (p : M) :
    bracket C.metric.toSmoothMetric (C.e μ) (C.e ν) p =
      ∑ i, C.structureCoeff μ ν i p • C.e i p :=
  ((C.frame p).sum_repr _).symm

theorem smooth_structureCoeff (μ ν i : Fin 4) :
    SmoothScalar I (C.structureCoeff μ ν i) := by
  have he : C.structureCoeff μ ν i = fun p => C.A μ p i ν - C.A ν p i μ := by
    funext p
    rw [structureCoeff, bracket, map_sub, Finsupp.sub_apply]
    rfl
  rw [he]
  exact (C.smooth_A μ i ν).sub (C.smooth_A ν i μ)

def Fform (p : M) : TangentSpace I p →ₗ[ℝ] TangentSpace I p →ₗ[ℝ] Mat where
  toFun u :=
    { toFun := fun v => Matrix.of fun i j =>
        (C.frame p).repr (C.metric.mixed p u v (C.e j p)) i
      map_add' := by intro v w; ext i j; simp [SmoothMetric.mixed]
      map_smul' := by intro a v; ext i j; simp [SmoothMetric.mixed] }
  map_add' u v := by ext w i j; simp [SmoothMetric.mixed]
  map_smul' c u := by ext v i j; simp [SmoothMetric.mixed]

def F (μ ν : Fin 4) (p : M) := C.Fform p (C.e μ p) (C.e ν p)
def electric (i j : Fin 3) (p : M) :=
  g p (C.e i.succ p) (C.metric.mixed p (C.e j.succ p) (C.e 0 p) (C.e 0 p))

theorem Fform_entry (p : M) (X Y : TangentSpace I p) (i j : Fin 4) :
    C.Fform p X Y i j = sign i * C.metric.four p X Y (C.e i p) (C.e j p) := by
  rw [C.metric.lower_mixed]
  exact C.coord p _ i

theorem Fform_alt (p : M) (X Y : TangentSpace I p) :
    C.Fform p X Y = -C.Fform p Y X := by
  ext i j
  rw [Matrix.neg_apply, C.Fform_entry, C.Fform_entry, C.metric.four_swap_first, mul_neg]

theorem Fform_diag (p : M) (X : TangentSpace I p) : C.Fform p X X = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  have h := congrArg (fun U : Mat => U i j) (C.Fform_alt p X X)
  change C.Fform p X X i j = -(C.Fform p X X i j) at h
  linarith

theorem curvature_frame (p : M) (X Y : TangentSpace I p) (j : Fin 4) :
    C.metric.mixed p X Y (C.e j p) = ∑ i, C.Fform p X Y i j • C.e i p :=
  ((C.frame p).sum_repr _).symm

theorem four_eq_F (μ ν i j : Fin 4) (p : M) :
    C.metric.four p (C.e μ p) (C.e ν p) (C.e i p) (C.e j p) =
      lower (C.F μ ν p) i j := by
  rw [lower, Matrix.of_apply, F, C.Fform_entry, ← mul_assoc, sign_mul, one_mul]

end Setting
end Curvature.Connection
