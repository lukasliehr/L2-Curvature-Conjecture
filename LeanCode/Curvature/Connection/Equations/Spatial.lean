import Curvature.Connection.KEvolution
import Curvature.Connection.Identities

/-!
# Spatial operators as functions on spacetime

The leaf operators of Definition `st:connection:setting` used in Section 37.
The frame is defined on the whole spacetime. Hence the divergence of a
triple and the leaf Laplacian of a restricted function have formulas on the
spacetime, which agree with the intrinsic operators on every leaf.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Connection.Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- The spatial divergence of a triple of functions on spacetime. -/
def divSpace (V : Fin 3 → M → ℝ) (p : M) : ℝ :=
  ∑ i, C.d (V i) p i - ∑ l, C.beta l p * V l p

/-- The leaf Laplacian of the restrictions of a function on spacetime. -/
def lap (f : M → ℝ) (p : M) : ℝ := ∑ i, C.spatialHessian f i i p

/-- Entrywise divergence of a triple of matrices. -/
def divMat (V : Fin 3 → M → Mat) (p : M) : Mat :=
  Matrix.of fun u v => C.divSpace (fun i q => V i q u v) p

theorem lap_eq_div (f : M → ℝ) (p : M) :
    C.lap f p = C.divSpace (fun i q => C.d f q i) p := by
  simp only [lap, spatialHessian, divSpace, beta, Finset.sum_sub_distrib, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i l => C.r i p l i * C.d f p l)]

variable {K N : Type*} [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N]
    {J : ModelWithCorners ℝ Harmonic.X K} [IsManifold J ∞ N] {s : ℝ} {j : N → M}
    (L : Level I J t s j)

/-- The divergence of a leaf one-form in the frame. -/
theorem leafDiv_frame (η : ∀ p : N, Dual ℝ (TangentSpace J p)) (p : N) :
    C.leafDiv L η p = ∑ i, D J (C.leafE J j i) (fun q => η q (C.leafE J j i q)) p -
      ∑ l, C.beta l (j p) * η p (C.leafE J j l p) := by
  simp only [leafDiv, C.leafDerivative_frame L, map_sum, map_smul, smul_eq_mul,
    Finset.sum_sub_distrib, beta, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun i l => C.r i (j p) l i * η p (C.leafE J j l p))]

/-- On a leaf the spacetime formula is the divergence of the one-form with
the restricted components. -/
theorem divSpace_leaf {V : Fin 3 → M → ℝ} (hV : ∀ i, SmoothScalar I (V i)) (p : N) :
    C.divSpace V (j p) = C.divTriple L (fun i q => V i (j q)) p := by
  rw [divTriple, C.leafDiv_frame L, divSpace]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun l _ => by rw [C.triple_apply L])
  have he : (fun q => C.triple J j (fun i q => V i (j q)) q (C.leafE J j i q)) = V i ∘ j :=
    funext fun q => C.triple_apply L _ q i
  rw [he]
  exact (C.leaf_directional L (hV i) i p).symm

theorem lap_leaf {f : M → ℝ} (hf : SmoothScalar I f) (p : N) :
    C.lap f (j p) = C.restrictedLaplacian L f p :=
  Finset.sum_congr rfl fun i _ => C.spatialHessian_eq L hf i i p

/-- The divergence of the leaf one-form obtained by contracting the
second form with the connection. -/
theorem divM_leaf (p : N) (u v : Fin 4) :
    C.divMat C.Mentry (j p) u v =
      C.leafDiv L (fun q => (Matrix.entryLinearMap ℝ ℝ u v).comp (C.Mform J j q)) p := by
  have he (i : Fin 3) (q : N) : (Matrix.entryLinearMap ℝ ℝ u v).comp (C.Mform J j q)
      (C.leafE J j i q) = C.Mentry i (j q) u v :=
    congrArg (fun U : Mat => U u v) (C.Mform_entry L i q)
  have hd (i : Fin 3) : D J (C.leafE J j i) (fun q => C.Mentry i (j q) u v) p =
      C.d (fun q => C.Mentry i q u v) (j p) i :=
    C.leaf_directional L (C.smooth_Mentry i u v) i p
  rw [C.leafDiv_frame L]
  simp only [he, hd]
  rfl

end Curvature.Connection.Setting
