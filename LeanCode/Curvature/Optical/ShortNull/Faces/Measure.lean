import Curvature.Optical.ShortNull.Faces.Chart
import Curvature.Optical.ShortNull.Half.Trace
import Curvature.Optical.ShortNull.Slab.Norms

/-!
# Measures and the birth trace of a null face in the chart of a slab

For a null face and a short null slab with the same image the areas of the sections, the weighted
measure and all norms agree. The trace on the birth section, defined by the closed form of the
trivial complex line, is the half norm in the transported chart. Together with the derivatives in
`Curvature.Optical.ShortNull.Faces.Chart` this transfers the estimates of the slab to the face, as
needed for `st:fd149-2:predicates`.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature

open Heat.Plane (X)
open Optical.ShortNull (Slab Strip SurfaceChart exists_reparam)

local notation "A" => 𝓡∂ 3
local notation "𝓟" => 𝓘(ℝ,X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}

namespace Optical.ShortNull.SurfaceChart

variable {P : Set M} {C : ℝ} (S : SurfaceChart I g P C) {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace X Y] [IsManifold 𝓘(ℝ,X) ∞ Y] {i : Y → M} (hi : ContMDiff 𝓟 I ∞ i)
    (he : Topology.IsEmbedding i) (hr : range i = P)
    (hd : ∀ q, Function.Injective (mfderiv 𝓟 I i q))

/-- The global chart on an embedded realization of the surface. -/
def planeChart : Atoms.Scalar.PlaneChart (inducedField 𝓟 I i g) C where
  plane := S.plane
  map := (exists_reparam S.smooth S.embedding S.immersion hi he hd
    (S.range_eq.trans hr.symm)).choose
  isometry x u v := by
    let φ := (exists_reparam S.smooth S.embedding S.immersion hi he hd
      (S.range_eq.trans hr.symm)).choose
    have hc : i ∘ φ = S.map := funext (exists_reparam S.smooth S.embedding S.immersion hi he hd
      (S.range_eq.trans hr.symm)).choose_spec
    have h₁ : mfderiv 𝓟 I (i ∘ φ) x = (mfderiv 𝓟 I i (φ x)).comp (mfderiv 𝓟 𝓟 φ x) :=
      mfderiv_comp x (hi.mdifferentiable (by simp) _) (φ.contMDiff.mdifferentiable (by simp) x)
    have h₂ (w : X) : (mfderiv 𝓟 I (i ∘ φ) x w : TangentSpace I (i (φ x))) =
        mfderiv 𝓟 I i (φ x) (mfderiv 𝓟 𝓟 φ x w) := DFunLike.congr_fun h₁ w
    rw [inducedField_apply]
    change g (S.map x) (mfderiv 𝓟 I S.map x u) (mfderiv 𝓟 I S.map x v) =
      g (i (φ x)) (mfderiv 𝓟 I i (φ x) (mfderiv 𝓟 𝓟 φ x u))
        (mfderiv 𝓟 I i (φ x) (mfderiv 𝓟 𝓟 φ x v))
    rw [← h₂,← h₂,← hc]
    rfl

theorem planeChart_val (x : X) : i ((S.planeChart hi he hr hd).map x) = S.map x :=
  (exists_reparam S.smooth S.embedding S.immersion hi he hd
    (S.range_eq.trans hr.symm)).choose_spec x

variable [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

include hi he hr hd in
/-- The trace on a realization is the half norm of the surface. -/
theorem trace_half (hg : IsRiemannian 𝓟 (inducedField 𝓟 I i g)) {f : Y → ℝ} {F : M → ℝ}
    (hf : ∀ q, F (i q) = f q) {r : ℝ} :
    Atoms.Scalar.Trace hg f r ↔ 0 ≤ r ∧ S.half F = ENNReal.ofReal r := by
  rw [(S.planeChart hi he hr hd).trace_iff hg f]
  have h : f ∘ (S.planeChart hi he hr hd).map = F ∘ S.map := funext fun x => by
    rw [Function.comp_apply,Function.comp_apply,← hf,S.planeChart_val hi he hr hd]
  rw [h]
  rfl

end Optical.ShortNull.SurfaceChart

namespace Atoms.NullFace

variable {Q : Type*} [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 3) Q]
    [IsManifold (𝓡∂ 3) ∞ Q] {t : M → ℝ} {a b C : ℝ} {j : Q → M} (h : NullFace I g t a b j)
    (T : Slab I g t a b C) (hr : range j = T.carrier)

include hr in
omit [TopologicalSpace Q] [ChartedSpace (EuclideanHalfSpace 3) Q] [IsManifold (𝓡∂ 3) ∞ Q] in
theorem section_range (τ : ℝ) :
    range (j ∘ (Subtype.val : Section (t ∘ j) τ → Q)) = T.cross τ := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨hr.subset (mem_range_self _),q.property⟩
  · rintro ⟨hp,ht⟩
    obtain ⟨q,rfl⟩ := hr.superset hp
    exact ⟨⟨q,ht⟩,rfl⟩

variable [T2Space Q] [SecondCountableTopology Q] [MeasurableSpace Q] [BorelSpace Q]

include h hr in
/-- The trace on the birth section is the half norm in the chart of the slab. -/
theorem initialTrace_slab (f : Q → ℝ) (r : ℝ) : h.initialTrace f r ↔
    0 ≤ r ∧ T.initial.half (ambient j f) = ENNReal.ofReal r := by
  letI := (h.charts a).charted
  letI := (h.charts a).manifold
  letI : SecondCountableTopology (Section (t ∘ j) a) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  exact T.initial.trace_half (h.section_smooth a) (h.section_embedding a) (section_range T hr a)
    (h.section_immersion a) (h.section_metric a) fun q => h.ambient_apply f q.val

variable [MeasurableSpace M] [BorelSpace M]

include hr in
omit [T2Space Q] in
/-- The areas of the sections agree. -/
theorem area_slab {τ : ℝ} (hτ : τ ∈ Icc a b) :
    (h.area τ).map (j ∘ (Subtype.val : Section (t ∘ j) τ → Q)) = T.areaAt τ := by
  letI := (h.charts τ).charted
  letI := (h.charts τ).manifold
  letI : SecondCountableTopology (Section (t ∘ j) τ) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  rw [T.areaAt_eq hτ]
  exact ((T.chart hτ).area_realization (h.section_smooth τ) (h.section_embedding τ)
    (section_range T hr τ) (h.section_immersion τ) (h.section_metric τ).toSmoothMetric _).symm

include hr in
omit [T2Space Q] in
/-- The weighted measures agree. -/
theorem measure_slab : h.faceMeasure.map j = T.nullMeasure := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hj : Measurable j := h.smooth.continuous.measurable
  rw [lintegral_map hf hj,T.lintegral_null_sections hf]
  refine (h.disintegrate (hf.comp hj)).2.trans ?_
  refine setLIntegral_congr_fun measurableSet_Icc fun τ hτ => ?_
  have hw : Measurable fun q => ENNReal.ofReal (lapse I g t q) * f q :=
    T.lapse_measurable.ennreal_ofReal.mul hf
  rw [← h.area_slab T hr hτ,lintegral_map hw (hj.comp measurable_subtype_coe)]
  exact lintegral_congr fun q => mul_comm _ _

variable [SecondCountableTopology M]

include h hr in
omit [IsManifold (𝓡∂ 3) ∞ Q] [T2Space Q] [SecondCountableTopology Q] in
theorem embedding_measurable : MeasurableEmbedding j :=
  h.embedding.measurableEmbedding (hr ▸ T.carrier_measurable)

include hr in
omit [T2Space Q] in
theorem norm_slab {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] (F : M → ε) (p : ℝ≥0∞) :
    eLpNorm (F ∘ j) p h.faceMeasure = eLpNorm F p T.nullMeasure := by
  rw [← h.measure_slab T hr,(h.embedding_measurable T hr).eLpNorm_map_measure]

end Atoms.NullFace
end Curvature
