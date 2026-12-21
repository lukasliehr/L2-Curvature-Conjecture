import Curvature.Geometry.MetricTransport.Geodesic
import Curvature.Geometry.MetricTransport.Wave
import Curvature.Geometry.Bochner.Manifold

/-!
# Transport by a metric diffeomorphism

`st:fd029-1:transport`. A pullback by a diffeomorphism supplies the
open-set results of `MetricTransport`. For the connection we identify
the pushed field as the manifold pullback along the inverse. The wave
operator also agrees with the contraction of the project's tensor Hessian.
-/

open Filter Module Set Manifold Bundle VectorField
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature

namespace MetricTransport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {g : BilinearField I M} {h : BilinearField J N}
    (Φ : Diffeomorph I J M N ∞)

theorem pushed_field (X : ∀ q : M, TangentSpace I q) (p : M) :
    mfderiv I J Φ p (X p) = mpullback J I Φ.symm X (Φ p) := by
  have hi : (mfderiv J I Φ.symm (Φ p)).IsInvertible :=
    ⟨Φ.symm.mfderivToContinuousLinearEquiv (by simp) (Φ p),rfl⟩
  apply hi.injective
  rw [mpullback_apply,hi.self_apply_inverse,
    ← mfderiv_comp_apply _ (Φ.symm.contMDiff.mdifferentiable (by simp) _)
      (Φ.contMDiff.mdifferentiable (by simp) p)]
  change mfderiv I I (Φ.symm ∘ Φ) p (X p) = X ((Φ.symm ∘ Φ) p)
  rw [show Φ.symm ∘ Φ = id from funext Φ.symm_apply_apply,mfderiv_id]
  rfl

variable [FiniteDimensional ℝ E]

theorem of_diffeomorph (hd : finrank ℝ E = finrank ℝ F)
    (hi : inducedField I J Φ h = g) : MetricTransport I J g h Φ univ :=
  ⟨isOpen_univ,Φ.contMDiff.contMDiffOn,hd,fun z _ u v => by rw [← hi,inducedField_apply]⟩

variable [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N]
    (hg : SmoothMetric I g) (hh : SmoothMetric J h)
    (hd : finrank ℝ E = finrank ℝ F) (hi : inducedField I J Φ h = g)

include hd hi

theorem push_connection {X : ∀ q : M, TangentSpace I q} {p : M} (hp : I.IsInteriorPoint p)
    (hX : ContMDiffAt I I.tangent ∞ (T% X) p) (v : TangentSpace I p) :
    mfderiv I J Φ p (hg.vectorDerivative X p v) =
      hh.vectorDerivative (mpullback J I Φ.symm X) (Φ p) (mfderiv I J Φ p v) := by
  letI := FiniteDimensional.complete ℝ F
  have hX' : ContMDiffAt I I.tangent ∞ (T% X) (Φ.symm (Φ p)) := by rwa [Φ.symm_apply_apply]
  have hL : (mfderiv J I Φ.symm (Φ p)).IsInvertible :=
    ⟨Φ.symm.mfderivToContinuousLinearEquiv (by simp) (Φ p),rfl⟩
  have hY := hX'.mpullback_vectorField_preimage (Φ.symm.contMDiff (Φ p)) hL
    (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
  exact (of_diffeomorph Φ hd hi).connection hg hh (mem_univ _) hp
    (hX.mdifferentiableAt (by simp)) (hY.mdifferentiableAt (by simp))
    (.of_forall (pushed_field Φ X)) v

theorem wave_comp [BoundarylessManifold I M] {u : N → ℝ} (hu : ContMDiff J 𝓘(ℝ,ℝ) ∞ u) :
    hg.wave (u ∘ Φ) = hh.wave u ∘ Φ :=
  funext fun p => (of_diffeomorph Φ hd hi).wave hg hh (mem_univ p)
    BoundarylessManifold.isInteriorPoint isOpen_univ (mem_univ _) hu.contMDiffOn

end MetricTransport

theorem SmoothMetric.wave_trace_hessian {E M ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [Fintype ι] [DecidableEq ι] {g : BilinearField 𝓘(ℝ,E) M}
    (hg : SmoothMetric 𝓘(ℝ,E) g) {χ : OpenPartialHomeomorph M E} {p : M}
    (hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ M) (hp : p ∈ χ.source) {u : M → ℝ}
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ u) (b : Basis ι ℝ E) :
    hg.wave u p = ∑ i, ∑ j, (Chart.gram (Atlas.coefficients χ g (χ p)) b)⁻¹ i j *
      Tensor.inChart b χ (Tensor.hessian b hg u) Fin.elim0 ![i,j] (χ p) :=
  Bochner.trace_hessian hg hχ hp hu b

end Curvature
