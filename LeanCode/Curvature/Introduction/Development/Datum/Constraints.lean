import Curvature.DivCurl.Components.Manifold
import Curvature.DivCurl.Recovery.Commute.Basis
import Curvature.Introduction.Maximal

/-!
# Maximal hypersurface constraints in the initial-data convention

For `st:fd208-3:datum`, the spacetime calculation contracts the
derivative direction against the first old slot. The initial data
contract it against the last slot. The derivative of the second
form is symmetric in those two slots, even on an ambient face.
-/

open Module Set Manifold
open scoped ContDiff Manifold
noncomputable section

namespace Curvature.DivCurl.MaximalVacuum
open Harmonic (X)

local notation "S" => 𝓘(ℝ,X)
variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace H N] [FiniteDimensional ℝ E]
    {I : ModelWithCorners ℝ E H} [IsManifold S ∞ M] [IsManifold I ∞ N]
    {g : BilinearField I N} {j : M → N} {T : ∀ p : M, TangentSpace I (j p)}
    {o : TimeOrientation I g} (h : MaximalVacuum (E := X) g j T o)

theorem second_symmetric (p : M) (u v : TangentSpace S p) : h.k p u v = h.k p v u := by
  obtain ⟨b⟩ := frame_nonempty h.spatial h.spatial_dim p
  have he : (h.k p).toBilinForm.flip = (h.k p).toBilinForm := by
    refine b.val.ext fun i => b.val.ext fun l => ?_
    change h.k p (b.val l) (b.val i) = h.k p (b.val i) (b.val l)
    rw [← h.kBlock_apply b, ← h.kBlock_apply b]
    exact (h.components b).2.apply i l
  exact DFunLike.congr_fun (DFunLike.congr_fun he v) u

theorem dkArray_symmetric {p : M} (b : Frame h.spatial p) (a i l : Spatial) :
    h.dkArray b a i l = h.dkArray b a l i := by
  obtain ⟨s,hx,_,hm,hb,_⟩ := h.local_slice b
  have hd : h.dkArray b =
      Local.derivative s (chartAt X p p) (b.val.map (Tensor.modelDirection X p).toLinearEquiv) :=
    Local.derivative_ofFormField b.val h.spatial.toSmoothMetric hx hm hb
  rw [hd]
  exact s.db_symm hx _ _ _

theorem initial_divergence (p : M) : Initial.divergence h.spatial h.k p = 0 := by
  obtain ⟨b⟩ := frame_nonempty h.spatial h.spatial_dim p
  have he : (Matrix.of fun i l => h.spatial.flat p (b.val i) (b.val l)) = 1 := by
    ext i l
    rw [Matrix.one_apply]
    exact b.property i l
  apply b.val.ext
  intro l
  rw [Initial.divergence_components _ _ b.val,
    ← Tensor.covariantDerivative_changeBasis h.spatial.toSmoothMetric
      (h.k_smooth Initial.basis) (finBasis ℝ X)]
  simp only [Initial.inverseGram,he,inv_one,Matrix.one_apply,ite_mul,one_mul,zero_mul,
    Fintype.sum_ite_eq,LinearMap.zero_apply]
  change ∑ a, h.dkArray b a l a = 0
  exact (Finset.sum_congr rfl fun a _ => h.dkArray_symmetric b a l a).trans
    (h.divergence_zero b l)

end Curvature.DivCurl.MaximalVacuum
