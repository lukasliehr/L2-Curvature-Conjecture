import Curvature.Atoms.FaceMeasure.Flatten
import Curvature.Atoms.FaceMeasure.Global

/-!
# Slicing a null face by the clock

Part 16, Lemma 105.1 (`st:fb156-1:face-measure`). The time orientation
is that of the past clock gradient. The generator is future by the
strict sign of its clock derivative. The face measure is exactly the
one from Lemma 19.23, with no restriction on the mass of a slice.
-/

open Filter MeasureTheory Set Module IsManifold Manifold TopologicalSpace
open scoped ENNReal Manifold ContDiff Topology
noncomputable section

namespace Curvature.Atoms.NullFace
open Bel.Boundary
local notation "A" => 𝓡∂ 3

variable {F K M N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) M] [ChartedSpace K N]
    {J : ModelWithCorners ℝ F K} {g : BilinearField J N} {t : N → ℝ} {a b : ℝ}
    {j : M → N} (h : NullFace J g t a b j)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {I : Time.Domain} {Y : I → Type*} [∀ r, TopologicalSpace (Y r)]
    [∀ r, ChartedSpace V (Y r)] {i : ∀ r, Y r → N}
    (H : Coarea.TemporalSlab (V := V) J g I t Y i)

include H in
/-- The extra hypotheses on the temporal slab are exactly a smooth clock
and a compact interval with distinct endpoints. -/
theorem of_temporal (ht : SmoothScalar J t) (hab : a < b) (hI : I.carrier = Icc a b)
    (he : Topology.IsEmbedding j) (hs : ContMDiff A J ∞ j) (hx : HasChartExtensions A J j)
    (hi : ∀ p, Function.Injective (mfderiv A J j p))
    (hn : ∀ p, ∃ u : TangentSpace A p, u ≠ 0 ∧
      ∀ v, g (j p) (mfderiv A J j p u) (mfderiv A J j p v) = 0)
    (hb : ∀ p, (A).IsBoundaryPoint p → t (j p) = a ∨ t (j p) = b) :
    NullFace J g t a b j :=
  ⟨H.dimension, H.metric, ht, H.timelike, hab, fun p => hI ▸ H.values (j p),
    he, hs, hx, hi, hn, hb⟩

variable [IsManifold (𝓡∂ 3) ∞ M] [IsManifold J ∞ N]
include h

theorem unique_normal :
    ∃! W : Along J j, (∀ r : N, ContMDiffOn A 𝓘(ℝ,F) ∞
      (fun p => chartD J r (j p) (W p)) (j ⁻¹' (extChartAt J r).source)) ∧
      ∀ p, NullVector g (W p) ∧ 0 < mvfderiv J t (j p) (W p) ∧
        g (j p) (W p) (normal J g t (j p)) = -1 ∧
        ∀ v, g (j p) (W p) (mfderiv A J j p v) = 0 := by
  refine ⟨h.L, ⟨h.smooth_generator, fun p =>
    ⟨h.nullVector p, h.future p, h.pairing p, h.orthogonal p⟩⟩, ?_⟩
  intro W hW
  exact funext fun p => h.unique p (W p) (hW.2 p).2.2.2 (hW.2 p).2.2.1

include H in
/-- Embeddedness in the original leaf, in the affine slice convention
(C2). The map and its exact metric equality are given by `in_leaf`. -/
theorem embedded [FiniteDimensional ℝ V] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (Y r)] (s : I) :
    IsEmbeddedSlice (V := V) ℝ Plane (i s ⁻¹' range j) := by
  letI := (h.charts s.val).charted
  letI := (h.charts s.val).manifold
  obtain ⟨k, _, he, hs, hi, hr, _⟩ := h.in_leaf (H.smooth s) (H.embedding s)
    (H.immersion s) (H.levels s)
  rw [← hr]
  exact embedded_range H.spatial hs hi he

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]

/-- Both cap sections are included as genuine sections in the Borel
function, but have zero mass for the transverse measure. -/
theorem face_measure {G : M → ℝ≥0∞} (hG : Measurable G) :
    let F (s : ℝ) := ∫⁻ q, G q.val * ENNReal.ofReal (lapse J g t (j q.val)) ∂h.area s
    Measurable F ∧ (∫⁻ p, G p ∂h.faceMeasure) = (∫⁻ s in Icc a b, F s) ∧
    h.faceMeasure {p | t (j p) = a} = 0 ∧ h.faceMeasure {p | t (j p) = b} = 0 := by
  obtain ⟨hm,he⟩ := h.disintegrate hG
  exact ⟨hm,he,h.cap_null (.inl rfl),h.cap_null (.inr rfl)⟩

end Curvature.Atoms.NullFace
