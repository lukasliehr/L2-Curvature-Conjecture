import Curvature.Geometry.InclusionScaling.Basic
import Curvature.DivCurl.LeafRecovery.Low

/-!
# Maximal spacelike graphs in a vacuum development

In the globally vacuum setting the spacelike graph data already
contain every hypothesis of the div-curl geometry except maximality.
Insert the given initial-data trace in an orthonormal basis. This
also keeps the existing construction of the induced datum available.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Hypersurface.Spacelike
open Harmonic (X)

local notation "I" => 𝓘(ℝ,X)
variable {F H M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace X M] [ChartedSpace H N] {J : ModelWithCorners ℝ F H}
    [IsManifold I ∞ M] [IsManifold J ∞ N]
    {j : M → N} {g : BilinearField J N}
    {T : ∀ p : M, TangentSpace J (j p)} {o : DivCurl.TimeOrientation J g}
    (h : Spacelike (E := X) g j T o)

theorem maximal_vacuum (hv : h.ambient.Vacuum) (hm : ∀ p, Initial.trace h.spatial h.k p = 0) :
    DivCurl.MaximalVacuum (E := X) g j T o := by
  refine ⟨h.spatial_dim,h.ambient_dim,h.atlas,h.ambient,hv,h.embedding,h.smooth,h.positive,
    h.normal_smooth,h.unit,h.normal,h.future,?_⟩
  intro p b hb
  have ht := hm p
  have he : Matrix.of (fun i j => h.spatial.flat p (b i) (b j)) = 1 := by
    ext i j
    rw [Matrix.one_apply]
    exact hb i j
  rw [Initial.trace_components _ _ b,Initial.inverseGram,he,inv_one] at ht
  simpa only [Matrix.one_apply,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq] using! ht

theorem initial_constraints (hv : h.ambient.Vacuum)
    (hm : ∀ p, Initial.trace h.spatial h.k p = 0) : Initial.Constraints h.spatial h.k := by
  have v := h.maximal_vacuum hv hm
  exact fun p => ⟨hm p,v.initial_divergence p,v.scalar_eq_kLength_sq p⟩

end Curvature.Hypersurface.Spacelike
