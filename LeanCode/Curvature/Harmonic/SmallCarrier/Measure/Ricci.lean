import Curvature.Harmonic.TensorNorm
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The Ricci length under a change of carrier

For Step 1 of `sc:harmonic:radius-theorem`, use the differential of
the diffeomorphism to transport a single orthonormal frame. The Ricci
components in the two frames agree term by term.
-/

open Filter MeasureTheory Metric Set Manifold IsManifold TopologicalSpace Module
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Harmonic.SmallCarrier

local notation "I" => 𝓘(ℝ, X)

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace X M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace X N] [IsManifold I ∞ N]
    (e : Diffeomorph I I N M ∞) {g : BilinearField I M} (hg : IsRiemannian I g)

theorem ricci_norm_map {h : BilinearField I N} (hh : IsRiemannian I h)
    (hi : ∀ x u v, h x u v = g (e x) (mfderiv I I e x u) (mfderiv I I e x v)) (x : N) :
    hh.tensorNorm (ricci hh x) = hg.tensorNorm (ricci hg (e x)) := by
  obtain ⟨b,hb⟩ := hh.exists_ortho x
  let L := e.mfderivToContinuousLinearEquiv (by simp) x
  let c := b.map L.toLinearEquiv
  have hb' (i j) : hh.flat x (b i) (b j) = if i = j then 1 else 0 := hb i j
  have hc (i j) : hg.flat (e x) (c i) (c j) = if i = j then 1 else 0 :=
    (hi x (b i) (b j)).symm.trans (hb' i j)
  rw [IsRiemannian.tensorNorm, IsRiemannian.tensorNorm, Tensor.metricNorm_ortho hb',
    Tensor.metricNorm_ortho hc]
  have he : Tensor.components b 0 2 (ricci hh x) =
      Tensor.components c 0 2 (ricci hg (e x)) := by
    funext P
    rw [Tensor.components_eq_evaluate, Tensor.components_eq_evaluate,
      ricci_apply,ricci_apply]
    have hmap := hh.ricciJet_map hg.toSmoothMetric (e.contMDiff.mdifferentiable (by simp))
      (chartExtensions_of_smooth e.contMDiff) rfl hi 0 x (b ∘ P.2)
    have hleft : ![(b ∘ P.2) 0,(b ∘ P.2) 1] = b ∘ P.2 := by funext i; fin_cases i <;> rfl
    have hright : ![(c ∘ P.2) 0,(c ∘ P.2) 1] = c ∘ P.2 := by funext i; fin_cases i <;> rfl
    rw [SmoothMetric.ricciValue,SmoothMetric.ricciValue,hleft,hright]
    exact hmap
  rw [he]

end Curvature.Harmonic.SmallCarrier
