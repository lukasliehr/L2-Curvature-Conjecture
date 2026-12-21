import Curvature.Connection.Entries.Splitting
import Curvature.Connection.Entries.Boosts
import Curvature.Connection.Setting.Projection

/-!
# The rotational block of the connection

Lemma 37.3 (`st:connection:entries`), part (c). The ambient projection
formula holds on the whole spacetime when evaluating the frame, and
its value on each leaf agrees with the actual intrinsic derivative.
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

/-- Ambient representative of the spatial connection on a frame vector.
Restrict the direction to the clock kernel for the leaf connection. -/
def spatialDerivative (p : M) (X : TangentSpace I p) (j : Fin 3) : TangentSpace I p :=
  C.metric.vectorDerivative (C.e j.succ) p X +
    g p (C.metric.vectorDerivative (C.e j.succ) p X) (normal I g t p) • normal I g t p

theorem spatialDerivative_eq (p : M) (X : TangentSpace I p) (j : Fin 3) :
    C.spatialDerivative p X j = ∑ i : Fin 3, C.Aform p X i.succ j.succ • C.e i.succ p := by
  have he := (C.boost p X j).1.trans (C.boost p X j).2.1
  have hl := (C.boost p X j).2.2
  rw [C.lower_Aform] at hl
  rw [spatialDerivative, ← C.e_zero, hl, C.derivative_frame, Fin.sum_univ_succ, he, neg_smul]
  abel

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Level I J t s j)

theorem push_leafDerivative (p : N) (u : TangentSpace J p) (i : Fin 3) :
    mfderiv J I j p ((C.spatial L).vectorDerivative (C.leafE J j i) p u) =
      C.spatialDerivative (j p) (mfderiv J I j p u) i := by
  have h := C.split_tangent L (C.smooth_leafE L i) p u
  have he : (fun q => mfderiv J I j q (C.leafE J j i q)) = fun q => C.e i.succ (j q) :=
    funext (C.push_leafE L i)
  rw [Level.tangentDerivative, he, C.metric.derivativeAlong_restrict (X := C.e i.succ)
    (L.smooth.mdifferentiable (by simp) p) (C.smooth i.succ), C.leafK_apply L, C.push_leafE L] at h
  have hl := (C.boost (j p) (mfderiv J I j p u) i).2.2
  rw [C.lower_Aform, C.e_zero] at hl
  rw [spatialDerivative, hl]
  exact ((eq_sub_iff_add_eq).mp h).symm

theorem leafDerivative (p : N) (u : TangentSpace J p) (i : Fin 3) :
    (C.spatial L).vectorDerivative (C.leafE J j i) p u =
      ∑ l : Fin 3, rot (C.Aform (j p) (mfderiv J I j p u)) l i • C.leafE J j l p := by
  apply L.injective p
  rw [C.push_leafDerivative L, C.spatialDerivative_eq]
  simp only [map_sum, map_smul, C.push_leafE L]
  rfl

theorem leafDerivative_frame (p : N) (i k : Fin 3) :
    (C.spatial L).vectorDerivative (C.leafE J j k) p (C.leafE J j i p) =
      ∑ l : Fin 3, C.r i (j p) l k • C.leafE J j l p := by
  rw [C.leafDerivative L, C.push_leafE L]
  rfl

end Setting
end Curvature.Connection
