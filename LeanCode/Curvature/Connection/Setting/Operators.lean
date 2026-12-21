import Curvature.Connection.Setting.Scalar
import Curvature.Connection.Setting.Level
import Curvature.Geometry.RicciFrames

/-!
# Scalar Hessians, traces and brackets

Definition 37.1 (`st:connection:setting`). Both the leaf Laplacian and the
spacetime wave operator trace the derivative of the appropriate gradient.
We prove the directional formula with a derivative on the inserted field.
The operation on arrays fixes all the value coordinates.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {X Y : ∀ p : M, TangentSpace I p} {f : M → ℝ}

/-- Entrywise extension of any scalar operator. -/
def entries {ι : Type*} (P : (M → ℝ) → M → ℝ) (u : M → ι → ℝ) (p : M) (i : ι) :=
  P (fun z => u z i) p

def matrix (P : (M → ℝ) → M → ℝ) (u : M → Mat) (p : M) : Mat :=
  Matrix.of fun i j => P (fun z => u z i j) p

def operatorComm (P Q : (M → ℝ) → M → ℝ) (u : M → ℝ) (p : M) := P (Q u) p - Q (P u) p

def D (I : ModelWithCorners ℝ E H) (X : ∀ p : M, TangentSpace I p) (u : M → ℝ) (p : M) :=
  mvfderiv I u p (X p)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- Covariant Hessian represented by the metric dual of the gradient derivative. -/
def hessian (hg : SmoothMetric I g) (f : M → ℝ) : BilinearField I M :=
  fun p => (g p).comp (hg.vectorDerivative (gradient I g f) p)

theorem hessian_apply (hg : SmoothMetric I g) (hf : SmoothScalar I f)
    (hY : SmoothField I Y) (p : M) (v : TangentSpace I p) :
    hessian hg f p v (Y p) =
      mvfderiv I (D I Y f) p v - mvfderiv I f p (hg.vectorDerivative Y p v) := by
  have he : D I Y f = fun q => g q (gradient I g f q) (Y q) :=
    funext fun q => (hg.gradient_pairing f q (Y q)).symm
  rw [he, hg.pair_deriv (Coarea.smooth_gradient hg hf) hY, hg.gradient_pairing,
    add_sub_cancel_right]
  rfl

theorem hessian_symm (hg : SmoothMetric I g) (hf : SmoothScalar I f)
    (p : M) (u v : TangentSpace I p) : hessian hg f p u v = hessian hg f p v u :=
  Coarea.symmetric_gradient hg hf p u v

/-- The torsion-free formula is valid in arbitrary full tangent directions. -/
def bracket (hg : SmoothMetric I g) (X Y : ∀ p : M, TangentSpace I p) (p : M) :=
  hg.vectorDerivative Y p (X p) - hg.vectorDerivative X p (Y p)

theorem bracket_action (hg : SmoothMetric I g) (hX : SmoothField I X) (hY : SmoothField I Y)
    (hf : SmoothScalar I f) (p : M) :
    D I (bracket hg X Y) f p = operatorComm (D I X) (D I Y) f p := by
  have h := hessian_symm hg hf p (X p) (Y p)
  rw [hessian_apply hg hf hY, hessian_apply hg hf hX] at h
  change mvfderiv I f p (_ - _) = mvfderiv I (D I Y f) p (X p) -
    mvfderiv I (D I X f) p (Y p)
  rw [map_sub]
  linarith only [h]

namespace Setting

variable {t : M → ℝ} (C : Setting I g t)

def T (f : M → ℝ) := D I (C.e 0) f
def d (f : M → ℝ) (p : M) (i : Fin 3) := D I (C.e i.succ) f p
def dotA (f : M → ℝ) (p : M) := ∑ i, C.a i p * C.d f p i

def box (f : M → ℝ) (p : M) :=
  ∑ i : Fin 4, sign i * hessian C.metric.toSmoothMetric f p (C.e i p) (C.e i p)

theorem box_apply (hf : SmoothScalar I f) (p : M) :
    C.box f p = ∑ i : Fin 4, sign i * (D I (C.e i) (D I (C.e i) f) p -
      mvfderiv I f p (C.metric.vectorDerivative (C.e i) p (C.e i p))) := by
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (sign i * ·) (hessian_apply _ hf (C.smooth i) p (C.e i p))

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Level I J t s j)

def laplacian (f : N → ℝ) (p : N) :=
  ∑ i : Fin 3, hessian (C.spatial L).toSmoothMetric f p (C.leafE J j i p) (C.leafE J j i p)

def restrictedLaplacian (f : M → ℝ) := C.laplacian L (f ∘ j)

def leafRicci (p : N) := (C.spatial L).ricciValue p

end Setting
end Curvature.Connection
