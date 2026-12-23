import Curvature.Aggregation.CapInputs.Amplitude
import Curvature.Optical.PhaseSlab.Faces
import Curvature.ProductSlab.PullbackPhase

/-!
# The physical measures of a product slab

For `st:fd143-1:trace-amplitudes`. The spacetime volume of `st:coarea:temporal-slab` is formed over
a Euclidean model space. The identity of `J × ℝ³` is an étale map between the products modelled on
`ℝ × ℝ³` with the Euclidean and with the product norm, so the product is a temporal slab in the
Euclidean model. Its slice measures are `dμ_t`, its volume is `n dt dμ_t`, both finite on compacts.
-/

open Filter Set Module Manifold IsManifold MeasureTheory
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

namespace Curvature.Aggregation.CapInputs

open Angular (Space Sphere ChartPlane)
open Optical Optical.AngularGeometry Optical.AngularGeometry.NormalSlab
open Optical.Canonical (slabMetric)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock cut_clock)
open Slab (side)

set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "S₃" => 𝓘(ℝ,Space)

/-- The Euclidean space `ℝ × ℝ³`. -/
abbrev HilbertEvent : Type := WithLp 2 (ℝ × Space)

/-- The change of the model space. -/
abbrev toHilbert : (ℝ × Space) ≃L[ℝ] HilbertEvent :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ Space).symm

/-- The model of `J × ℝ³` over the Euclidean space `ℝ × ℝ³`. -/
abbrev hilbertModel := (A).transContinuousLinearEquiv toHilbert

local notation "B" => hilbertModel

variable {J : Time.Domain}

/-- The identity from the Euclidean to the product model. -/
def modelIdentity (J : Time.Domain) : Diffeomorph B A (J × Space) (J × Space) ∞ :=
  (ContinuousLinearEquiv.toTransContinuousLinearEquiv A (J × Space) toHilbert).symm

theorem model_dim : finrank ℝ HilbertEvent = finrank ℝ (ℝ × Space) :=
  toHilbert.symm.toLinearEquiv.finrank_eq

theorem model_etale : ProductSlab.Etale B A (id : J × Space → J × Space) where
  dim := model_dim
  smooth := (modelIdentity J).contMDiff
  invertible q := ⟨(modelIdentity J).mfderivToContinuousLinearEquiv (by simp) q,rfl⟩
  extensions := by
    intro q a b ha hb
    have hs (c : J × Space) : (extChartAt B c).source = (extChartAt A c).source := by
      rw [extChartAt_source,extChartAt_source]
    have hc (c z : J × Space) : extChartAt B c z = toHilbert (extChartAt A c z) :=
      congrFun ((A).coe_extChartAt_transContinuousLinearEquiv toHilbert c) z
    obtain ⟨f,W,h⟩ := transitions q a b (hs a ▸ ha) hb
    have hW (z : J × Space) : extChartAt B a z ∈ toHilbert.symm ⁻¹' W ↔
        extChartAt A a z ∈ W := by
      rw [mem_preimage,hc,ContinuousLinearEquiv.symm_apply_apply]
    refine ⟨f ∘ toHilbert.symm,toHilbert.symm ⁻¹' W,
      h.isOpen.preimage toHilbert.symm.continuous,(hW q).mpr h.mem,
      h.smooth.comp toHilbert.symm.contDiff.contDiffOn fun _ hz => hz,
      fun z hz hz' => h.mapsTo z (hs a ▸ hz) ((hW z).mp hz'),fun z hz hz' => ?_⟩
    rw [Function.comp_apply,hc,ContinuousLinearEquiv.symm_apply_apply]
    exact h.agrees z (hs a ▸ hz) ((hW z).mp hz')

theorem model_interior (q : J × Space) : (B).IsInteriorPoint q ↔ (A).IsInteriorPoint q := by
  rw [ModelWithCorners.IsInteriorPoint,ModelWithCorners.IsInteriorPoint,
    ModelWithCorners.coe_extChartAt_transContinuousLinearEquiv,
    ModelWithCorners.transContinuousLinearEquiv_range]
  have h := toHilbert.toHomeomorph.image_interior (range A)
  change toHilbert (extChartAt A q q) ∈ interior (toHilbert.toHomeomorph '' range A) ↔ _
  rw [← h]
  exact toHilbert.injective.mem_set_image

variable (P : SlabMetric J)

/-- The metric `-n²dt² + h` in the Euclidean model. -/
def hilbertMetric : BilinearField B (J × Space) := inducedField B A id P.field

theorem slice_model (r : J) (x v : Space) : mfderiv B A id (slice r x)
    (mfderiv S₃ B (slice r) x v) = mfderiv S₃ A (slice r) x v := by
  have h₁ : ContMDiff S₃ B ∞ (slice r) := (modelIdentity J).symm.contMDiff.comp (slice_smooth r)
  exact (mfderiv_comp_apply x ((modelIdentity J).contMDiff.mdifferentiable (by simp) _)
    (h₁.mdifferentiable (by simp) _) v).symm

/-- The product is a temporal slab over the Euclidean model. -/
theorem hilbert_temporal : Coarea.TemporalSlab (V := Space) B (hilbertMetric P) J (cutClock J)
    (fun _ => Space) slice where
  dimension := model_dim.trans P.temporal.dimension
  spatial := P.temporal.spatial
  metric := model_etale.lorentzian P.lorentzian
  clock := P.temporal.clock.comp ((modelIdentity J).contMDiff.of_le (by simp))
  timelike q := (model_etale.clockSquare P.lorentzian.toSmoothMetric cut_clock q).trans_lt
    (P.timelike q)
  values := P.temporal.values
  interior q := (model_interior q).trans (P.temporal.interior q)
  levels := P.temporal.levels
  embedding := P.temporal.embedding
  smooth r := (modelIdentity J).symm.contMDiff.comp (slice_smooth r)
  immersion r x v w h := P.temporal.immersion r x <| by
    rw [← slice_model,← slice_model r x w,h]

theorem hilbert_clock (J : Time.Domain) : SmoothScalar B (cutClock J) :=
  model_etale.scalar cut_clock

theorem hilbert_lapse (q : J × Space) :
    lapse B (hilbertMetric P) (cutClock J) q = P.n (incl q) :=
  (model_etale.lapse P.lorentzian.toSmoothMetric cut_clock q).trans (P.lapse_eq q)

/-- The time normal is `n⁻¹∂_t`. -/
theorem hilbert_normal (q : J × Space) :
    dι q (mfderiv B A id q (normal B (hilbertMetric P) (cutClock J) q)) = P.T (incl q) :=
  (congrArg (dι q) (model_etale.normal P.lorentzian.toSmoothMetric cut_clock q)).trans
    (P.normal_eq q)

theorem hilbert_slice (r : J) (x v w : Space) :
    inducedField S₃ B (slice r) (hilbertMetric P) x v w = P.h (r,x) v w := by
  rw [inducedField_apply,hilbertMetric,inducedField_apply,slice_model,slice_model]
  refine (SlabMetric.field_apply (P := P) _ _).trans ?_
  have h := P.metric_apply (r.val,x) (0,v) (0,w)
  rw [mul_zero,zero_add] at h
  rw [← h]
  change P.metric (r.val,x) (dι (slice r x) (mfderiv S₃ A (slice r) x v))
    (dι (slice r x) (mfderiv S₃ A (slice r) x w)) = _
  rw [slice_deriv,slice_deriv]

/-! ### The measures -/

variable (D : NormalSlab J Space Space) {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (a : OrthonormalBasis ι ℝ HilbertEvent) (b : OrthonormalBasis κ ℝ Space)

private theorem slab_volume_congr {g g' : BilinearField S₃ Space} (h : IsRiemannian S₃ g)
    (h' : IsRiemannian S₃ g') (he : g = g') :
    h.toSmoothMetric.volumeMeasure b = h'.toSmoothMetric.volumeMeasure b := by
  subst he
  rfl

/-- The slice measures are the Riemannian measures `dμ_t`. -/
theorem hilbert_sliceVolume (r : J) : (hilbert_temporal (slabMetric D)).sliceVolume b r =
    PhaseSlab.sliceVolume D r.val := by
  rw [PhaseSlab.sliceVolume_eq D b r.property]
  refine slab_volume_congr b ((hilbert_temporal (slabMetric D)).slice_metric r)
    (D.riemannian r.val r.property) ?_
  funext x
  ext v w
  exact hilbert_slice (slabMetric D) r x v w

private theorem incl_measurable : Measurable (incl : J × Space → Event) :=
  (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd

/-- The measure `dt dμ_t`. -/
theorem hilbert_joint :
    ((hilbert_temporal (slabMetric D)).joint b).map incl = PhaseSlab.flatVolume D := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf incl_measurable,PhaseSlab.lintegral_flatVolume D hf]
  refine ((hilbert_temporal (slabMetric D)).lintegral_joint b (hf.comp incl_measurable)).trans ?_
  refine setLIntegral_congr_fun J.connected.measurableSet fun r hr => ?_
  rw [Coarea.TemporalSlab.lintegral_slice _ b ⟨r,hr⟩ (hf.comp incl_measurable),
    hilbert_sliceVolume D b ⟨r,hr⟩]
  rfl

/-- The physical volume of the product is `n dt dμ_t`. -/
theorem hilbert_volume :
    ((hilbert_temporal (slabMetric D)).dV a).map incl = PhaseSlab.slabVolume D := by
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf incl_measurable,PhaseSlab.lintegral_slabVolume D hf]
  refine ((hilbert_temporal (slabMetric D)).coarea a (EuclideanSpace.basisFun (Fin 3) ℝ)
    (hf.comp incl_measurable)).trans ?_
  refine setLIntegral_congr_fun J.connected.measurableSet fun r hr => ?_
  have hn : Measurable fun q : J × Space =>
      ENNReal.ofReal (lapse B (hilbertMetric (slabMetric D)) (cutClock J) q) :=
    (hilbert_temporal (slabMetric D)).lapse_continuous.measurable.ennreal_ofReal
  refine ((hilbert_temporal (slabMetric D)).lintegral_slice (EuclideanSpace.basisFun (Fin 3) ℝ)
    ⟨r,hr⟩ ((hf.comp incl_measurable).mul hn)).trans ?_
  rw [hilbert_sliceVolume D _ ⟨r,hr⟩]
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply,hilbert_lapse,mul_comm]
  rfl

/-- The physical measures are finite on `[0,S] × K₀` and on its slices. -/
theorem compact_volumes {S : ℝ} (hS : 0 < S)
    (D : NormalSlab (Time.Domain.closedInterval hS) Space Space) {K₀ : Set Space}
    (hK : IsCompact K₀) : PhaseSlab.slabVolume D (Icc 0 S ×ˢ K₀) < ⊤ ∧
      ∀ t, PhaseSlab.sliceVolume D t K₀ < ⊤ := by
  refine ⟨?_,fun t => (PhaseSlab.sliceVolume_properties D t).2.1 K₀ hK⟩
  let a := stdOrthonormalBasis ℝ HilbertEvent
  have hc : IsCompact ((univ : Set (Time.Domain.closedInterval hS)) ×ˢ K₀) :=
    (isCompact_iff_isCompact_univ.mp (isCompact_Icc : IsCompact (Icc 0 S))).prod hK
  rw [← hilbert_volume D a,Measure.map_apply incl_measurable
    (measurableSet_Icc.prod hK.measurableSet)]
  refine (measure_mono fun q hq => ?_).trans_lt
    (((hilbert_temporal (slabMetric D)).dV_properties a).2.1 _ hc)
  exact ⟨mem_univ _,hq.2⟩

end Curvature.Aggregation.CapInputs
