import Curvature.Hypersurface

/-!
# Vacuum constraints of a maximal hypersurface

Part 2, `st:geometry:constraints`. Here the ambient Ricci tensor
only has to vanish on the image of the embedding. The contraction
uses all ambient tangent directions, whereas the derivative of
the mean curvature is taken on the hypersurface.
-/

open Filter Module Set IsManifold Manifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature

theorem SmoothMetric.scalar_zero_of_vacuum_at
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
    {g : BilinearField I M} (h : SmoothMetric I g) {p : M}
    (hv : h.ricciJet 0 p = 0) : h.scalar p = 0 := by
  obtain ⟨_,hg⟩ := h.representative_spec p
  have hd := chartD_invertible I hg.source
  have hr (v w : E) : Chart.ricci (h.representative p) (extChartAt I p p) v w = 0 := by
    have hh := h.ricciValue_eq ((chartD I p p).inverse v) ((chartD I p p).inverse w)
    rw [hd.self_apply_inverse,hd.self_apply_inverse,ricciValue,hv] at hh
    exact hh.symm
  rw [scalar,hg.metric.scalar_eq_sum hg.mem (finBasis ℝ E)]
  simp only [hr,mul_zero,Finset.sum_const_zero]

namespace Hypersurface.Embedded

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace F N]
    [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
    {j : M → N} {g : BilinearField 𝓘(ℝ,F) N}
    {T : ∀ p : M, TangentSpace 𝓘(ℝ,F) (j p)}
    (h : Embedded (E := E) g j T (-1))

theorem constraints (hv : ∀ p, h.ambient.ricciJet 0 (j p) = 0)
    (hm : ∀ p, h.mean p = 0) (p : M) :
    h.induced.toSmoothMetric.scalar p = h.normSq p ∧
    ∀ v : TangentSpace 𝓘(ℝ,E) p, h.divergence p v = 0 := by
  constructor
  · have hs := h.hamiltonian p
    rw [h.ambient.scalar_zero_of_vacuum_at (hv p),SmoothMetric.ricciValue,hv p,hm p] at hs
    simpa [sub_eq_zero] using hs
  · intro v
    have hs := h.spacelike_momentum p v
    rw [show h.mean = fun _ => 0 from funext hm,mvfderiv_const,SmoothMetric.ricciValue,hv p] at hs
    simpa using hs

theorem constraints_on (hv : h.ambient.VacuumOn (range j)) (hm : ∀ p, h.mean p = 0) (p : M) :
    h.induced.toSmoothMetric.scalar p = h.normSq p ∧
    ∀ v : TangentSpace 𝓘(ℝ,E) p, h.divergence p v = 0 :=
  h.constraints (fun x => hv _ (mem_range_self x)) hm p

end Hypersurface.Embedded
end Curvature
