import Curvature.DivCurl.Recovery.Current.Contraction
import Curvature.DivCurl.Current.Field

/-!
# The recovery current as a smooth vector field

Step 3 of `st:a21-intrinsic-recovery:bounds`. Differentiate the two
contractions on the original tensor field. In the divergence calculation
the orthonormal basis is chosen only at the given point.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Curvature.DivCurl.Recovery.Current

open Tensor

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] [Fintype ι] [DecidableEq ι]
    {g : BilinearField 𝓘(ℝ, E) M} {p : M} {n : ℕ}

local notation "I₀" => 𝓘(ℝ, E)

attribute [local instance] tangentFinite

variable (hg : IsRiemannian 𝓘(ℝ, E) g) (b : Basis ι ℝ E) (s : Fin (n+1))
    (F : Field E M 0 (n+1))


local notation "dF" => covariantDerivative b hg.toSmoothMetric F
def vectorTensor : Field E M 1 0 :=
  fun p => combine (hg.flat p) s (product (F p) (dF p))

def vector : TangentField E M := vectorFieldEquiv E M (vectorTensor hg b s F)

theorem vector_component_eq (e : Frame hg p) (i : Spatial) :
    e.val.repr (vector hg b s F p) i =
      ∑ j, ∑ I, (entry s e.val (F p) j I * P s e.val (dF p) j i I -
        entry s e.val (F p) i I * P s e.val (dF p) j j I) :=
  (vector_component e.val (vectorTensor hg b s F p) i).trans
    (combine_components (hg.flat p) (hg.symm p) e.val (fun a l => e.property a l) s
      (F p) (dF p) i)

variable {b F}

theorem vector_regular (hF : RegularOn b ∞ F univ) :
    RegularOn b ∞ (vectorTensor hg b s F) univ :=
  regular_combine hg.toSmoothMetric s
    (hF.product (smooth_covariantDerivative hg.toSmoothMetric isOpen_univ hF))

theorem vector_smooth (hF : RegularOn b ∞ F univ) : SmoothOn (vector hg b s F) univ :=
  smooth_vectorFieldEquiv b isOpen_univ (vector_regular hg s hF)

private theorem covAt_vectorTensor (hF : RegularOn b ∞ F univ) (v : TangentSpace I₀ p) :
    covAt b hg.toSmoothMetric (vectorTensor hg b s F) p v =
      combine (hg.flat p) s (product (Tensor.insert 0 v (dF p)) (dF p)) +
      combine (hg.flat p) s (product (F p) (Tensor.insert 0 v (covariantDerivative b hg.toSmoothMetric dF p))) := by
  classical
  let X : TangentField E M := Function.update (0 : TangentField E M) p v
  have hZ := smooth_covariantDerivative hg.toSmoothMetric isOpen_univ hF
  have h := covAlong_combine hg.toSmoothMetric X s isOpen_univ (mem_univ p) (hF.product hZ)
  rw [covAlong_product hg.toSmoothMetric X isOpen_univ (mem_univ p) hF hZ,combine_add] at h
  simp only [covAlong,show X p = v from Function.update_self ..] at h
  rw [covariantDerivative_insert,covariantDerivative_insert]
  exact h

def Q {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Fin (n+1)) (e : Basis Spatial ℝ V) (W : Tensor V 0 (n+3))
    (i j k : Spatial) (I : Fin n → Spatial) : ℝ :=
  P s e (Tensor.insert 0 (e i) W) j k I

theorem divergence_expansion (hF : RegularOn b ∞ F univ) (e : Frame hg p) :
    let f := entry s e.val (F p)
    let z := P s e.val (dF p)
    let w := Q s e.val (covariantDerivative b hg.toSmoothMetric dF p)
    hg.divergence (vector hg b s F) p =
      ∑ i, ((∑ j, ∑ I, (z i j I * z j i I - z i i I * z j j I)) +
        ∑ j, ∑ I, (f j I * w i j i I - f i I * w i j j I)) := by
  dsimp only
  rw [SmoothMetric.divergence,LinearMap.trace_eq_matrix_trace ℝ e.val]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  change e.val.repr (hg.vectorDerivative (vector hg b s F) p (e.val i)) i = _
  unfold vector
  rw [← vectorFieldEquiv_covAt b hg.toSmoothMetric isOpen_univ (mem_univ p)
    (vector_regular hg s hF), vector_component, covAt_vectorTensor hg s hF,
    map_add,Pi.add_apply,combine_components _ (hg.symm p) _ (fun a l => e.property a l),
    combine_components _ (hg.symm p) _ (fun a l => e.property a l)]
  simp only [entry,insert_basis,P,Q]

end Curvature.DivCurl.Recovery.Current
