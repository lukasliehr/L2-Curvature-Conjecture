import Curvature.Connection.Connection.Traces

/-!
# Connection, curvature and Coulomb condition

Definition 37.2 (`st:connection:connection`). All the matrix entries are
smooth on spacetime. The triple defining the last leaf one-form is
identified with insertion of the raised second-form covector.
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

def R (i l : Fin 3) (p : M) := C.k i l p + C.q p l i

def beta (l : Fin 3) (p : M) := ∑ i, C.r i p l i

def nablaTk (i j : Fin 3) (p : M) :=
  C.T (C.k i j) p - (∑ l, C.q p l i * C.k l j p) - ∑ l, C.q p l j * C.k i l p

def Mentry (i : Fin 3) (p : M) : Mat := ∑ l, C.k i l p • C.A l.succ p

theorem smooth_raisedA (μ i j : Slot) : SmoothScalar I (fun p => C.raisedA μ p i j) :=
  (SmoothScalar.constant (sign μ)).mul (C.smooth_A μ i j)

theorem smooth_squareA (i j : Slot) : SmoothScalar I (fun p => C.squareA p i j) := by
  simp only [squareA, Matrix.sum_apply, Matrix.mul_apply]
  exact SmoothScalar.sum _ fun μ => SmoothScalar.sum _ fun k =>
    (C.smooth_raisedA μ i k).mul (C.smooth_A μ k j)

theorem smooth_r (i j l : Spatial) : SmoothScalar I (fun p => C.r i p j l) :=
  C.smooth_A i.succ j.succ l.succ

theorem smooth_q (j l : Spatial) : SmoothScalar I (fun p => C.q p j l) :=
  C.smooth_A 0 j.succ l.succ

theorem smooth_S (u v : Fin 4) : SmoothScalar I (fun p => C.S p u v) := by
  simp only [S, matrix, Matrix.sum_apply, Matrix.sub_apply, Matrix.of_apply,
    Matrix.smul_apply, smul_eq_mul]
  refine SmoothScalar.sum _ fun i => SmoothScalar.sub ?_ ?_
  · exact (C.smooth_A i.succ u v).directional (C.smooth i.succ)
  · exact SmoothScalar.sum _ fun l =>
      (C.smooth_A i.succ l.succ i.succ).mul (C.smooth_A l.succ u v)

theorem smooth_Pi (u v : Fin 4) : SmoothScalar I (fun p => C.Pi p u v) := by
  simp only [Pi, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact (SmoothScalar.sum _ fun i => (C.smooth_a i).mul
    (C.smooth_A i.succ u v)).add (C.smooth_S u v)

theorem smooth_Q (u v : Fin 4) : SmoothScalar I (fun p => C.Q p u v) := by
  simp_rw [C.Q_entry]
  exact SmoothScalar.sum _ fun μ => (SmoothScalar.constant (sign μ)).mul
    (((C.smooth_A μ u v).directional (C.smooth μ)).sub
      (C.smooth_Aform (C.metric.smooth_vectorDerivative C.atlas (C.smooth μ) (C.smooth μ)) u v))

theorem smooth_R (i l : Fin 3) : SmoothScalar I (C.R i l) :=
  (C.smooth_k i l).add (C.smooth_A 0 l.succ i.succ)

theorem smooth_beta (l : Fin 3) : SmoothScalar I (C.beta l) := by
  unfold beta
  exact SmoothScalar.sum _ fun i => C.smooth_A i.succ l.succ i.succ

theorem smooth_nablaTk (i j : Fin 3) : SmoothScalar I (C.nablaTk i j) := by
  unfold nablaTk
  refine SmoothScalar.sub (SmoothScalar.sub ?_ ?_) ?_
  · exact (C.smooth_k i j).directional (C.smooth 0)
  · exact SmoothScalar.sum _ fun l => (C.smooth_A 0 l.succ i.succ).mul (C.smooth_k l j)
  · exact SmoothScalar.sum _ fun l => (C.smooth_A 0 l.succ j.succ).mul (C.smooth_k i l)

theorem smooth_Mentry (i : Fin 3) (u v : Fin 4) :
    SmoothScalar I (fun p => C.Mentry i p u v) := by
  simp only [Mentry, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact SmoothScalar.sum _ fun l => (C.smooth_k i l).mul (C.smooth_A l.succ u v)

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Level I J t s j)

def Mform (J : ModelWithCorners ℝ Harmonic.X K) (j : N → M) (p : N) :
    TangentSpace J p →ₗ[ℝ] Mat :=
  C.triple J j (fun i q => C.Mentry i (j q)) p

include L in
theorem Mform_entry (i : Fin 3) (p : N) :
    C.Mform J j p (C.leafE J j i p) = C.Mentry i (j p) :=
  C.triple_apply L _ p i

include L in
theorem regular_Mform (u v : Fin 4) :
    Coarea.RegularTensor J (finBasis ℝ Harmonic.X) ∞
      (External.one J (fun q => (Matrix.entryLinearMap ℝ ℝ u v).comp (C.Mform J j q))) := by
  refine External.regular_one (C.spatial L).toSmoothMetric (C.leafE J j) (fun _ => 1)
    (C.smooth_leafE L) (C.leaf_decompose L) _ _ fun i => ?_
  change SmoothScalar J (fun q => C.Mform J j q (C.leafE J j i q) u v)
  simp_rw [C.Mform_entry L]
  exact (C.smooth_Mentry i u v).comp L.extension

/-- Raise the second slot using the induced metric on the same leaf. -/
def shape (J : ModelWithCorners ℝ Harmonic.X K) (j : N → M) (p : N) :
    TangentSpace J p →L[ℝ] TangentSpace J p :=
  (inducedField J I j g p).inverse.comp (C.leafK J j p)

include L in
theorem shape_lower (p : N) (u v : TangentSpace J p) :
    inducedField J I j g p (C.shape J j p u) v = C.leafK J j p u v := by
  rw [shape, ContinuousLinearMap.comp_apply, ((C.spatial L).invertible p).self_apply_inverse]

include L in
theorem Mform_shape (p : N) (u : TangentSpace J p) :
    C.Mform J j p u = C.Aform (j p) (mfderiv J I j p (C.shape J j p u)) := by
  have he (i : Fin 3) :
      C.Mform J j p (C.leafE J j i p) =
        C.Aform (j p) (mfderiv J I j p (C.shape J j p (C.leafE J j i p))) := by
    rw [C.Mform_entry L, Mentry, C.leaf_decompose L p (C.shape J j p (C.leafE J j i p))]
    simp only [one_mul, C.shape_lower L, C.leafK_apply L, C.push_leafE L, map_sum, map_smul]
    rfl
  rw [C.leaf_decompose L p u]
  simp only [map_sum, map_smul, he]

end Setting
end Curvature.Connection
