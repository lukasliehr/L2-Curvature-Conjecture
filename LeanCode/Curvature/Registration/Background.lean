import Curvature.Geometry.LocalInverse
import Curvature.Geometry.HarmonicBackground.Integration
import Curvature.Fourier.Background.MeasureRules
import Curvature.Wave.Background.Integration
import Curvature.Weighted.Holder

/-!
# Registration background

`st:registration:background`. Use the same real Lebesgue measure and
Euclidean array lengths as for the wave equation.

* For item (3), `Curvature.smoothLocalInverse` gives the neighbourhood
  version in the prescribed open domain, including order infinity.
* For item (12), `Fourier.holder_integral` includes the extended integral
  bound. `HarmonicBackground.tonelli` needs s-finiteness of the inside
  measure alone. `Fourier.tonelli` and `Wave.product_integrals` give both
  orders and `Wave.finite_measure_decomposition` supplies s-finiteness.
* For the last item, use `IsCompact.prod`, `IsCompact.of_isClosed_subset`
  and `IsClosed.isCompact`. Below we also treat relative closedness.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology

namespace Curvature.Registration

/-- The pointwise inverse theorem makes no regularity assumption at
nearby points beyond the one in ContDiffAt. -/
theorem inverse_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} {p : E} {r : ℕ∞ω} (hr : 1 ≤ r) (hf : ContDiffAt ℝ r f p)
    {A : E ≃L[ℝ] E} (ha : HasFDerivAt f (A : E →L[ℝ] E) p) :
    ∃ e : OpenPartialHomeomorph E E, ⇑e = f ∧ p ∈ e.source ∧
      ContDiffAt ℝ r e.symm (f p) := by
  have hn := ENat.one_le_iff_ne_zero_withTop.mp hr
  exact ⟨hf.toOpenPartialHomeomorph f ha hn,rfl,
    hf.mem_toOpenPartialHomeomorph_source ha hn,hf.to_localInverse ha hn⟩

/-- In particular, corestriction of the original injection, with the
subspace topology, is a homeomorphism. -/
theorem compact_injection {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space Y] {f : X → Y} (hf : Continuous f) (hi : Function.Injective f) :
    Topology.IsClosedEmbedding f ∧ ∃ e : X ≃ₜ range f, ∀ x, (e x).val = f x := by
  have h := hf.isClosedEmbedding hi
  exact ⟨h,h.isEmbedding.toHomeomorph,fun _ => rfl⟩

section Integration

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {p q : ℝ}

theorem conjugate (hp : 1 < p) (h : 1/p + 1/q = 1) : p.HolderConjugate q :=
  Real.holderConjugate_iff.mpr ⟨hp,by simpa only [one_div] using h⟩

/-- The integral of the product of lengths for arbitrary Euclidean arrays. -/
theorem holder_lengths {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {a : X → E} {b : X → F} (hp : 1 < p) (he : 1/p + 1/q = 1)
    (ha : MemLp a (ENNReal.ofReal p) μ) (hb : MemLp b (ENNReal.ofReal q) μ) :
    Integrable (fun x => ‖a x‖ * ‖b x‖) μ ∧
    (∫ x, ‖a x‖ * ‖b x‖ ∂μ) ≤
      (eLpNorm a (ENNReal.ofReal p) μ).toReal * (eLpNorm b (ENNReal.ofReal q) μ).toReal := by
  have hc := conjugate hp he
  have hq := (Real.holderConjugate_iff.mp hc.symm).1
  have ea := Weighted.size_enorm μ (zero_lt_one.trans hp) a
  have eb := Weighted.size_enorm μ (zero_lt_one.trans hq) b
  rw [← ea, ← eb]
  have h := (Fourier.holder_integral hc ha.1.enorm hb.1.enorm).2
    (ea.trans_lt ha.2) (eb.trans_lt hb.2)
  simpa only [Weighted.size,toReal_enorm] using h.2

end Integration

/-- Rectangles of open sets form a basis, with no countability condition. -/
theorem rectangle_basis (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    TopologicalSpace.IsTopologicalBasis
      (Set.image2 (fun (U : Set X) (V : Set Y) => U ×ˢ V) {U | IsOpen U} {V | IsOpen V}) :=
  TopologicalSpace.isTopologicalBasis_opens.prod TopologicalSpace.isTopologicalBasis_opens

/-- Pull a relative ball in the ambient model back into any prescribed
neighbourhood. In particular S can be the Euclidean half-space. -/
theorem chart_ball {X E : Type*} [TopologicalSpace X] [PseudoMetricSpace E] {S : Set E}
    (c : OpenPartialHomeomorph X S) {p : X} (hp : p ∈ c.source) {V : Set X} (hv : V ∈ 𝓝 p) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : S, z.val ∈ ball (c p).val r →
      z ∈ c.target ∧ c.symm z ∈ V := by
  have h := c.image_mem_nhds hp (inter_mem (c.open_source.mem_nhds hp) hv)
  obtain ⟨U,hu,hU⟩ := (mem_nhds_subtype _ _ _).mp h
  obtain ⟨r,hr,hs⟩ := nhds_basis_ball.mem_iff.mp hu
  refine ⟨r,hr,fun z hz => ?_⟩
  obtain ⟨x,⟨hx,hx'⟩,rfl⟩ := hU (show z ∈ Subtype.val ⁻¹' U from hs hz)
  exact ⟨c.map_source hx,by rwa [c.left_inv hx]⟩

/-- Relative product boxes in the subtype presentation of a time slab. -/
theorem relative_box {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] {S : Set E}
    {t : S} {x : F} {W : Set (S × F)} (hw : W ∈ 𝓝 (t,x)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ (Subtype.val ⁻¹' ball t.val a) ×ˢ ball x b ⊆ W := by
  obtain ⟨U,hu,V,hv,h⟩ := mem_nhds_prod_iff.mp hw
  obtain ⟨U',hu',hU⟩ := (mem_nhds_subtype _ _ _).mp hu
  obtain ⟨a,ha,ha'⟩ := nhds_basis_ball.mem_iff.mp hu'
  obtain ⟨b,hb,hb'⟩ := nhds_basis_ball.mem_iff.mp hv
  exact ⟨a,b,ha,hb,(prod_mono ((preimage_mono ha').trans hU) hb').trans h⟩

theorem relative_closed_compact {X : Type*} [TopologicalSpace X] {K : Set X}
    (hk : IsCompact K) {A : Set K} (ha : IsClosed A) : IsCompact (Subtype.val '' A) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  exact ha.isCompact.image continuous_subtype_val

theorem image_compact_closed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} {f : X → Y} (hk : IsCompact K) (hf : ContinuousOn f K) :
    IsCompact (f '' K) ∧ IsClosed (f '' K) :=
  ⟨hk.image_of_continuousOn hf,(hk.image_of_continuousOn hf).isClosed⟩

theorem compact_extrema {X : Type*} [TopologicalSpace X] {K : Set X} {f : X → ℝ}
    (hk : IsCompact K) (hn : K.Nonempty) (hf : ContinuousOn f K) :
    ∃ x ∈ K, ∃ y ∈ K, ∀ z ∈ K, f x ≤ f z ∧ f z ≤ f y := by
  obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn hn hf
  obtain ⟨y,hy,hmax⟩ := hk.exists_isMaxOn hn hf
  exact ⟨x,hx,y,hy,fun _ hz => ⟨hmin hz,hmax hz⟩⟩

end Curvature.Registration
