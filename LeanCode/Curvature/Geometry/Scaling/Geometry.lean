import Curvature.Geometry.Scaling.Jets
import Curvature.Geometry.InclusionScaling.Second

/-!
# Rescaling the geometry of a spacelike inclusion

Part (a) of `st:sequence:scaling`. The time orientation uses the same
future cones. The given normal remains future after multiplication by
the scale. It lives in the ambient fibre at the same image point.
-/

open Filter MeasureTheory Set Module Manifold IsManifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Scaling

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
    {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace E M] [ChartedSpace K N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold J ∞ N]
    {g : BilinearField J N} {ι : M → N} {T : ∀ p : M, TangentSpace J (ι p)}
    {o : DivCurl.TimeOrientation J g} (h : Hypersurface.Spacelike (E := E) g ι T o)
    {r : ℝ} (hr : 0 < r)

local notation "I" => 𝓘(ℝ, E)

include h in
omit [IsManifold I ∞ M] in
theorem slice_topology [T2Space N] [SecondCountableTopology N] :
    T2Space M ∧ SecondCountableTopology M :=
  ⟨h.embedding.t2Space, h.embedding.secondCountableTopology⟩

include hr in
theorem geometry :
    let h' := h.rescale hr
    (o.rescale hr).future = o.future ∧
    (∀ x, o.future (ι x) (r • T x) ∧ ((r^2)⁻¹ • g) (ι x) (r • T x) (r • T x) = -1) ∧
    inducedField I J ι ((r^2)⁻¹ • g) = (r^2)⁻¹ • inducedField I J ι g ∧
    h'.k = r⁻¹ • h.k ∧
    h'.ambient.vectorDerivative = h.ambient.vectorDerivative ∧
    h'.ambient.jet 0 = (r^2)⁻¹ • h.ambient.jet 0 ∧
    h'.spatial.vectorDerivative = h.spatial.vectorDerivative ∧
    h'.spatial.ricciJet 0 = h.spatial.ricciJet 0 ∧
    (∀ x y : M, h'.spatial.edist x y = ENNReal.ofReal r⁻¹ * h.spatial.edist x y) ∧
    ∀ x : M, ∀ d : ℕ,
      (∀ U : Tensor (TangentSpace J (ι x)) 0 d,
        h'.ambient.observerNorm (h'.unit x) U = r ^ d * h.ambient.observerNorm (h.unit x) U) ∧
      (∀ V : Tensor (TangentSpace I x) 0 d,
        h'.spatial.tensorNorm V = r ^ d * h.spatial.tensorNorm V) := by
  intro h'
  have hc : 0 < (r ^ 2)⁻¹ := by positivity
  obtain ⟨_,hD,_,hR,_⟩ := h.ambient.connection_scaling hc
  obtain ⟨_,hd,_,_,hric⟩ := h.spatial.connection_scaling hc
  exact ⟨rfl,fun x => ⟨h'.future x,h'.unit x⟩,h.induced_scale hr,h.second_scale hr,hD,hR,hd,hric,
    SpatialScaling.edist_scale h.spatial hr h'.spatial,
    fun x _ => ⟨observerNorm_scale h.ambient hr h'.ambient (h.unit x),
      tensorNorm_scale h.spatial hr h'.spatial⟩⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
    [SecondCountableTopology M] (b : OrthonormalBasis (Fin 3) ℝ E)

theorem slice_volume :
    (h.rescale hr).spatial.volumeMeasure b =
      ENNReal.ofReal ((r ^ 3)⁻¹) • h.spatial.volumeMeasure b :=
  SpatialScaling.volume_scale b h.spatial.toSmoothMetric hr

end Curvature.Scaling
