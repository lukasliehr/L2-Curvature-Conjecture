import Curvature.Registration.Crossing.Closure.Cone

/-!
# Extension of registered data to the closure

Step 2 of `sc:registration:crossing-cap`. The pointwise identities
and bounds hold on the entire closure of an arbitrary branch set.
No hypothesis about the time extent of the branch is needed.
-/

open Filter Module Set IsManifold Manifold
open scoped Manifold ContDiff Topology
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Leaf Model)

local notation "S" => 𝓘(ℝ,X)
local notation "B" => 𝓘(ℝ,Einstein.X)

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} {g : BilinearField I M}
    {J : Time.Domain} {t : M → ℝ} {Y : M → Einstein.X}
    {L : ∀ p : M, TangentSpace I p →L[ℝ] Einstein.X}
    {G : Einstein.X → Chart.Form Einstein.X} {N₀ : Einstein.X → Einstein.X}
    {U₁ Q : Set Einstein.X} {p a : M} {Γ C : ℝ} {D : Set M}

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace X N]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N]
    [ConnectedSpace N] [IsManifold S ∞ N]
    {F : ℝ × N → M} {b T : ℝ} {γ : BilinearField S N}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S ∞ (Leaf J t s)]
    (h : Physical I g J t F b T γ)

namespace ClosedData

include h in
theorem close (hY : ContMDiff I B ∞ Y) (hL : Scalar.SmoothLinear I L)
    (hq : IsCompact Q) (hqu : Q ⊆ U₁) (hG : ContinuousOn G Q) (hN : ContinuousOn N₀ Q)
    (hu : ∀ y ∈ Q, G y (N₀ y) (N₀ y) = -1)
    (hD : ∀ q ∈ D, ClosedData I g t Y L G N₀ U₁ Q Γ C q) :
    ∀ p ∈ closure D, ClosedData I g t Y L G N₀ U₁ Q Γ C p := by
  intro p hp
  letI := mem_closure_iff_nhdsWithin_neBot.mp hp
  have hmap : MapsTo Y D Q := fun q hq => (hD q hq).mem
  have he : Y p ∈ Q := hq.isClosed.mem_of_tendsto
    ((hY.continuous.continuousWithinAt (s := D)).tendsto)
    (by filter_upwards [self_mem_nhdsWithin] with q hq; exact hmap hq)
  have hcG := (hG _ he).comp hY.continuous.continuousWithinAt hmap
  have hcN := (hN _ he).comp hY.continuous.continuousWithinAt hmap
  have hm := close_metric h.space.slab.metric.toSmoothMetric hY hcG
    (fun q hq => (hD q hq).r1.metric) hp
  have hi := invertible_of_metric h.space.slab.metric.toSmoothMetric h.space.slab.dimension hm
  refine ⟨he,⟨hqu he,hi,hm,?_⟩,close_linear hY hL (fun q hq => (hD q hq).linear) hp,?_,?_,
    close_speed h hY (fun q hq => (hD q hq).speed) hp⟩
  · intro v hv
    exact ⟨by rw [← hm]; exact hv.1,
      close_orientation h hY hcG hcN (hu _ he) hm hi (fun q hq => (hD q hq).r1) hp hv.1 hv.2⟩
  · apply le_of_tendsto ((h.space.slab.lapse_continuous.continuousWithinAt (s := D)).tendsto)
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (hD q hq).lapse
  · apply le_of_tendsto (h.tilt_continuousWithinAt hY hcG hcN).tendsto
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (hD q hq).tilt

include h in
theorem coordinates_invertible (hY : ContMDiff I B ∞ Y) (ha : FutureAxis G N₀ U₁)
    (hp : ClosedData I g t Y L G N₀ U₁ Q Γ C p) :
    (mfderiv I 𝓘(ℝ,Model) (coordinates t Y) p).IsInvertible :=
  h.coordinates_invertible hY ha hp.r1

end ClosedData

end Curvature.Registration
