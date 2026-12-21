import Curvature.Geometry.EmbeddedClock
import Curvature.Harmonic.Chart

/-!
# An adapted frame on a maximal foliation

Definition 37.1 (`st:connection:setting`). Both manifolds can have faces.
An embedding of a full level has injective differential on the full
three-dimensional tangent space. Points outside the range of the clock
require no chart data. No interval of time, flow, completeness or
Einstein equation is part of this definition.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

abbrev Mat := Matrix (Fin 4) (Fin 4) ℝ
abbrev Rotation := Matrix (Fin 3) (Fin 3) ℝ

def sign (i : Fin 4) : ℝ := if i = 0 then -1 else 1

@[simp] theorem sign_zero : sign 0 = -1 := rfl
@[simp] theorem sign_succ (i : Fin 3) : sign i.succ = 1 := by simp [sign]
@[simp] theorem sign_mul (i : Fin 4) : sign i * sign i = 1 := by
  induction i using Fin.cases <;> simp

def rot (A : Mat) : Rotation := A.submatrix Fin.succ Fin.succ
def boostRow (A : Mat) (i : Fin 3) := A 0 i.succ
def boostColumn (A : Mat) (i : Fin 3) := A i.succ 0
def comm (A B : Mat) := A * B - B * A
def lower (A : Mat) : Mat := Matrix.of fun i j => sign i * A i j

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

/-- The embedding and its open representatives, for any parametrization
of the full level. The clock kernel condition follows from the rank. -/
structure Level (I : ModelWithCorners ℝ E H)
    {K : Type*} [TopologicalSpace K] (J : ModelWithCorners ℝ Harmonic.X K)
    {N : Type*} [TopologicalSpace N] [ChartedSpace K N]
    (t : M → ℝ) (s : ℝ) (j : N → M) : Prop where
  atlas : HasChartExtensions J J (id : N → N)
  embedding : Topology.IsEmbedding j
  smooth : ContMDiff J I ∞ j
  extension : HasChartExtensions J I j
  injective : ∀ p : N, Function.Injective (mfderiv J I j p)
  full : range j = {p | t p = s}

abbrev Fibre (t : M → ℝ) (s : ℝ) := {p // t p = s}

/-- Literal fibres may carry a different chart model on each attained
level. In particular identity and half-space models are both allowed. -/
def HasLevels (I : ModelWithCorners ℝ E H) (t : M → ℝ) : Prop :=
  ∀ s ∈ range t, ∃ (K : Type) (_ : TopologicalSpace K) (J : ModelWithCorners ℝ Harmonic.X K)
    (_ : ChartedSpace K (Fibre t s)), IsManifold J ∞ (Fibre t s) ∧
      Level I J t s (Subtype.val : Fibre t s → M)

variable [FiniteDimensional ℝ E]

/-- The given orthonormal frame computes the trace of the restricted
second form. Its spatial vectors are pulled back to a leaf below. -/
structure Setting (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M]
    (g : BilinearField I M) (t : M → ℝ) where
  dim : finrank ℝ E = 4
  atlas : HasChartExtensions I I (id : M → M)
  metric : IsLorentzian I g
  orientation : DivCurl.TimeOrientation I g
  clock : SmoothScalar I t
  timelike : ∀ p, clockSquare I g t p < 0
  past : ∀ p, orientation.future p (-gradient I g t p)
  levels : HasLevels I t
  frame : ∀ p : M, Basis (Fin 4) ℝ (TangentSpace I p)
  orthonormal : ∀ p, Observer.LorentzFrame (g p).toBilinForm (frame p) 0
  first : ∀ p, frame p 0 = normal I g t p
  smooth : ∀ i, SmoothField I (fun p => frame p i)
  maximal : ∀ p, ∑ i : Fin 3, metric.secondForm t p (frame p i.succ) (frame p i.succ) = 0

namespace Setting
variable {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

def e (i : Fin 4) (p : M) := C.frame p i

theorem e_zero : C.e 0 = normal I g t := funext C.first

theorem gram (p : M) (i j : Fin 4) :
    g p (C.e i p) (C.e j p) = if i = j then sign i else 0 :=
  C.orthonormal p i j

theorem coord (p : M) (v : TangentSpace I p) (i : Fin 4) :
    (C.frame p).repr v i = sign i * g p v (C.e i p) := by
  have he : g p v (C.e i p) = (C.frame p).repr v i * sign i := by
    have hg (j : Fin 4) : g p (C.frame p j) (C.e i p) = if j = i then sign j else 0 :=
      C.gram p j i
    conv_lhs => rw [← (C.frame p).sum_repr v]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, hg,
      mul_ite, mul_zero, Fintype.sum_ite_eq']
  rw [he, mul_left_comm, sign_mul, mul_one]

theorem decompose (p : M) (v : TangentSpace I p) :
    v = ∑ i : Fin 4, (sign i * g p v (C.e i p)) • C.e i p := by
  simp_rw [← C.coord]
  exact ((C.frame p).sum_repr v).symm

theorem e_clock (i : Fin 3) (p : M) : mvfderiv I t p (C.e i.succ p) = 0 := by
  have h : g p (C.e 0 p) (C.e i.succ p) = 0 := by
    rw [C.gram, if_neg (Ne.symm (Fin.succ_ne_zero i))]
  rw [C.e_zero, normal, map_smul, smul_apply, smul_eq_mul, C.metric.gradient_pairing] at h
  exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr (lapse_pos (C.timelike p)).ne')

theorem future (p : M) : C.orientation.future p (C.e 0 p) := by
  rw [C.e_zero]
  exact normal_future_oriented C.orientation C.timelike C.past p

def acceleration (p : M) := C.metric.vectorDerivative (normal I g t) p (normal I g t p)

def a (i : Fin 3) (p : M) := g p (C.acceleration p) (C.e i.succ p)

/-- The unrestricted form. In particular the first normal slot need not vanish. -/
def second (p : M) (u v : TangentSpace I p) := C.metric.secondForm t p u v

/-- Extension of the leaf second form by zero in each normal slot. -/
def perpendicular (p : M) (u v : TangentSpace I p) :=
  C.second p u v - g p (C.e 0 p) u * g p (C.acceleration p) v

def k (i j : Fin 3) (p : M) := C.second p (C.e i.succ p) (C.e j.succ p)
def kSq (i j : Fin 3) (p : M) := ∑ l, C.k i l p * C.k l j p
def normSqK (p : M) := ∑ i, ∑ j, C.k i j p ^ 2
def traceCubeK (p : M) := ∑ i, ∑ j, ∑ l, C.k i j p * C.k j l p * C.k l i p
def normSqA (p : M) := ∑ i, C.a i p ^ 2

theorem trace_zero (p : M) : ∑ i, C.k i i p = 0 := C.maximal p

end Setting
end Curvature.Connection
