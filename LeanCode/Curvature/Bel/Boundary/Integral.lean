import Curvature.Bel.Boundary.Leaf
import Curvature.Bel.BoundaryIntegral

/-!
# Disintegration of the null boundary measure

Part (c) of `st:bel:boundary`. First use the chart integration rule
for the actual glued measure. The Euclidean coordinate splitting
preserves volume, so the two iterated integrals use ordinary Lebesgue
time and the previously identified spatial area.
-/

open Filter MeasureTheory Set Module IsManifold Manifold
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Bel.Boundary

variable {F H K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {j : M → N} {g : BilinearField J N}
    [FiniteDimensional ℝ F] [IsManifold J 1 N] {W T V : Along J j}
    {t n : M → ℝ} {p : M}

theorem Adapted.image (C : Adapted I p t) : C.e.symm '' C.domain = C.e.source := by
  rw [C.domain_eq]
  exact C.e.symm.image_source_eq_target

theorem Adapted.continuous (C : Adapted I p t) : ContinuousOn C.e.symm C.domain :=
  C.e.symm.continuousOn.mono C.domain_eq.le

namespace Slicing

variable [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    (σ : Slicing I g W T t n) (h : Surface I J g j W)
    (C : Adapted I p t) (hv : Normalized g W V)

include σ h hv

theorem param_integral (f : M → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q in C.e.symm '' C.domain, f q ∂(h.measure hv)) =
      ∫⁻ z in C.domain, f (C.e.symm z) * ENNReal.ofReal (n (C.e.symm z) * area g j C z)
        ∂(MeasureTheory.volume.prod MeasureTheory.volume) := by
  have he : C.e.symm '' C.domain = C.coordinates.target := C.image.trans (Adapted.target C).symm
  rw [he,h.lintegral_patch hv C.coordinates hf,C.source]
  let L := prependTime 2
  have hm := (measurePreserving_prependTime 2).restrict_image_emb
    L.toHomeomorph.measurableEmbedding C.domain
  have hemb : MeasurableEmbedding (prependTime 2) := L.toHomeomorph.measurableEmbedding
  rw [← hm.map_eq,hemb.lintegral_map]
  apply setLIntegral_congr_fun C.open_domain.measurableSet
  intro z hz
  change f (C.coordinates.toFun (prependTime 2 z)) *
    ENNReal.ofReal (h.density C.coordinates V (prependTime 2 z)) = _
  rw [σ.density_factor h C hv (C.source_mem hz),C.param_eq]
  rfl

theorem disintegrate {f : M → ℝ≥0∞} (hf : Measurable f) :
    let F (q : M) := f q * ENNReal.ofReal (n q)
    let G (u : ℝ) := ∫⁻ q, F q ∂sliceArea C.e.symm C.Y (area g j C) u
    (∫⁻ q in C.e.source, f q ∂(h.measure hv)) =
      (∫⁻ u in Ioo C.a C.b, ∫⁻ y in C.Y, F (C.e.symm (u,y)) * ENNReal.ofReal (area g j C (u,y))) ∧
    (∫⁻ q in C.e.source, f q ∂(h.measure hv)) = (∫⁻ u in Ioo C.a C.b, G u) ∧
    Measurable ((Ioo C.a C.b).restrict G) := by
  rw [← C.image]
  exact chartIntegral C.openY C.continuous (σ.area_continuous h C hv) σ.continuous
    (fun z _ => (σ.positive _).le) (σ.param_integral h C hv) hf

end Slicing
end Curvature.Bel.Boundary
