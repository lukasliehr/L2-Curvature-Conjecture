import Curvature.Geometry.MetricTransport.Basic
import Curvature.Geometry.Clock
import Curvature.Geometry.Bochner.Scalar

/-!
# Transport of local vector fields and the gradient

The open set on which two fields are related may be shrunk independently
at each point. Only their differentiability at the point is needed.

See `st:fd029-1:transport`.
-/

open Filter Module Set Manifold Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature

open Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace H M] [ChartedSpace K N]

namespace MetricTransport

variable {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
    {g : BilinearField I M} {h : BilinearField J N} {Φ : M → N} {U : Set M} {p : M}
    (P : MetricTransport I J g h Φ U)

include P in
theorem mono {W : Set M} (ho : IsOpen W) (hw : W ⊆ U) : MetricTransport I J g h Φ W :=
  ⟨ho,P.smooth.mono hw,P.dim,fun z hz => P.metric z (hw hz)⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold I ∞ M] [IsManifold J ∞ N]
    (hg : SmoothMetric I g) (hh : SmoothMetric J h)

include P hg

theorem gradient_map (hp : p ∈ U) {f : N → ℝ}
    (hf : MDifferentiableAt J 𝓘(ℝ,ℝ) f (Φ p)) (hh : SmoothMetric J h) :
    mfderiv I J Φ p (gradient I g (f ∘ Φ) p) = gradient J h f (Φ p) := by
  apply hh.nondegenerate
  ext w
  obtain ⟨v,rfl⟩ := (P.bijective hg hp).2 w
  rw [← P.metric _ hp,hg.gradient_pairing,hh.gradient_pairing]
  exact mfderiv_comp_apply p hf (P.mdiff hp) _

variable {X : ∀ q : M, TangentSpace I q} {Y : ∀ q : N, TangentSpace J q}
include hh

theorem connection_entries (hp : p ∈ U) (hi : I.IsInteriorPoint p)
    (hX : DifferentiableAt ℝ (vectorEntry I p X) (extChartAt I p p))
    (hY : DifferentiableAt ℝ (vectorEntry J (Φ p) Y) (extChartAt J (Φ p) (Φ p)))
    (he : ∀ᶠ z in 𝓝 p, mfderiv I J Φ z (X z) = Y (Φ z)) (v : TangentSpace I p) :
    mfderiv I J Φ p (hg.vectorDerivative X p v) =
      hh.vectorDerivative Y (Φ p) (mfderiv I J Φ p v) := by
  obtain ⟨D,hD,ho,hpD⟩ := mem_nhds_iff.mp he
  let R := P.mono (P.isOpen.inter ho) inter_subset_left
  obtain ⟨W,V,A,hW,hU,Q⟩ := R.chart hg hh (show p ∈ U ∩ D from ⟨hp,hpD⟩) hi
  let f := writtenInExtChartAt I J p Φ
  have ha := mem_extChartAt_source (I := I) p
  have hb := mem_extChartAt_source (I := J) (Φ p)
  have he' (y) (hy : y ∈ W) :
      fderiv ℝ f y (vectorEntry I p X y) = vectorEntry J (Φ p) Y (f y) := by
    obtain ⟨z,hz,rfl⟩ := (extChartAt I p).surjOn (hW hy)
    have hu := hU hy
    rw [(extChartAt I p).left_inv hz] at hu
    unfold f
    rw [vectorEntry_apply hz,A.deriv hz hy (P.mdiff hu.1),A.agrees _ hz hy,
      vectorEntry_apply (A.mapsTo _ hz hy),show mfderiv I J Φ z (X z) = Y (Φ z) from hD hu.2]
  have hY' : DifferentiableAt ℝ (vectorEntry J (Φ p) Y)
      (writtenInExtChartAt I J p Φ (extChartAt I p p)) := by rwa [A.agrees _ ha A.mem]
  have H := Q.direction_map he' A.mem hX hY' (chartD I p p v)
  rw [A.deriv ha A.mem (P.mdiff hp), A.agrees _ ha A.mem,
    vectorEntry_apply ha,vectorEntry_apply hb] at H
  apply (chartD_invertible J hb).injective
  rw [← A.deriv ha A.mem (P.mdiff hp),Current.tangent_derivative_apply,
    Current.tangent_derivative_apply,fderivWithin_of_mem_nhds
      (mem_interior_iff_mem_nhds.mp (I.isInteriorPoint_iff.mp hi)),
    fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp
      (J.isInteriorPoint_iff.mp (P.interior hg hp hi)))]
  exact H

theorem connection (hp : p ∈ U) (hi : I.IsInteriorPoint p)
    (hX : MDifferentiableAt I I.tangent (T% X) p)
    (hY : MDifferentiableAt J J.tangent (T% Y) (Φ p))
    (he : ∀ᶠ z in 𝓝 p, mfderiv I J Φ z (X z) = Y (Φ z)) (v : TangentSpace I p) :
    mfderiv I J Φ p (hg.vectorDerivative X p v) =
      hh.vectorDerivative Y (Φ p) (mfderiv I J Φ p v) :=
  P.connection_entries hg hh hp hi
    ((Current.vector_entry_diff hX).differentiableAt
      (mem_interior_iff_mem_nhds.mp (I.isInteriorPoint_iff.mp hi)))
    ((Current.vector_entry_diff hY).differentiableAt
      (mem_interior_iff_mem_nhds.mp (J.isInteriorPoint_iff.mp (P.interior hg hp hi)))) he v

end MetricTransport
end Curvature
