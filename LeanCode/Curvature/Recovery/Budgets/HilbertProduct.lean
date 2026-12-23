import Curvature.Aggregation.CapInputs.ProductVolume
import Curvature.LowReference.LeafMeasure
import Curvature.LowReference.Potential
import Curvature.Recovery.ProductData

/-!
# The framed product of the normal label data

For Definition `st:fd179-1:prefix`. The recovery norms are formed over a Euclidean model space. The
set `[0,S] × ℝ³` with the model over the Euclidean space `ℝ × ℝ³` carries the metric, the clock and
the adapted frame of the normal label data. The identity to the product model is étale and maps the
frame to the frame. The inclusion in `ℝ × ℝ³` is a product chart, and with it the data of
`st:fm180-5:jet-data` form a framed product with the same constant of comparison.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Recovery.Budgets

open Aggregation.CapInputs (HilbertEvent hilbertMetric hilbertModel hilbert_lapse model_dim
  model_etale modelIdentity toHilbert)
open Connection (HasLevels Level Setting)
open Connection.Temporal (ProductChart inclusion_range)
open Harmonic (X)
open LowReference (JetData)
open Optical.Lapse (Framed slab)
open Optical.Lapse.Framed (incl_slab)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "A₂" => hilbertModel

/-! ### The model over the Euclidean space -/

section Model

variable {J : Time.Domain}

private theorem hilbert_source (b : J × X) :
    (extChartAt A₂ b).source = (extChartAt A b).source := by
  rw [extChartAt_source,extChartAt_source]

private theorem hilbert_chart (b z : J × X) :
    extChartAt A₂ b z = toHilbert (extChartAt A b z) :=
  congrFun ((A).coe_extChartAt_transContinuousLinearEquiv toHilbert b) z

/-- Local extensions in the charts of the product model give such extensions in the charts of the
Euclidean model. -/
theorem hilbert_extensions {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N] {L : ModelWithCorners ℝ F K}
    {f : N → J × X} (hf : HasChartExtensions L A f) : HasChartExtensions L A₂ f := by
  intro p a b ha hb
  obtain ⟨k,W,h⟩ := hf p a b ha (hilbert_source b ▸ hb)
  refine ⟨toHilbert ∘ k,W,h.isOpen,h.mem,toHilbert.contDiff.comp_contDiffOn h.smooth,
    fun z hz hz' => hilbert_source b ▸ h.mapsTo z hz hz',fun z hz hz' => ?_⟩
  rw [Function.comp_apply,h.agrees z hz hz',hilbert_chart]

theorem hilbert_atlas : HasChartExtensions A₂ A₂ (id : J × X → J × X) :=
  hilbert_extensions model_etale.extensions

/-- The levels of the clock are embedded copies of `ℝ³` in the Euclidean model as well. -/
theorem hilbert_levels (J : Time.Domain) : HasLevels A₂ (cutClock J) := by
  intro s hs
  obtain ⟨K,tK,L,cK,hm,h⟩ := ProductSlab.product_levels J s hs
  refine ⟨K,tK,L,cK,hm,h.atlas,h.embedding,(modelIdentity J).symm.contMDiff.comp h.smooth,
    hilbert_extensions h.extension,fun p v w hv => h.injective p ?_,h.full⟩
  have hd := mfderiv_comp (I := L) (I' := A₂) (I'' := A) p
    ((modelIdentity J).contMDiff.mdifferentiable (by simp) _)
    (((modelIdentity J).symm.contMDiff.comp h.smooth).mdifferentiable (by simp) p)
  have hv' := congrArg (mfderiv A₂ A (modelIdentity J) p.val) hv
  exact (DFunLike.congr_fun hd v).trans (hv'.trans (DFunLike.congr_fun hd w).symm)

/-- The coordinates of a tangent vector are those of its image in the product model. -/
theorem hilbert_inclusion_deriv (q : J × X) (v : TangentSpace A₂ q) :
    mfderiv A₂ 𝓘(ℝ,Event) incl q v = dι q (mfderiv A₂ A id q v) :=
  DFunLike.congr_fun (mfderiv_comp (I := A₂) (I' := A) (I'' := 𝓘(ℝ,Event)) q
    (incl_smooth.mdifferentiable (by simp) (id q)) (model_etale.mdiff q)) v

/-- The inclusion in `ℝ × ℝ³` is étale for the Euclidean model. -/
theorem hilbert_inclusion : ProductSlab.Etale A₂ 𝓘(ℝ,Event) (incl : J × X → Event) where
  dim := model_dim
  smooth := incl_smooth.comp (modelIdentity J).contMDiff
  extensions p a b hp _ := by
    refine ⟨bwd a ∘ toHilbert.symm,univ,isOpen_univ,mem_univ _,
      ((bwd_smooth a).comp toHilbert.symm.contDiff).contDiffOn,fun _ _ _ => ?_,fun q hq _ => ?_⟩
    · rw [extChartAt_model_space_eq_id]
      exact mem_univ _
    · rw [Function.comp_apply,hilbert_chart,ContinuousLinearEquiv.symm_apply_apply,
        bwd_chart (hilbert_source a ▸ hq),extChartAt_model_space_eq_id]
      rfl
  invertible q := by
    have h : mfderiv A₂ 𝓘(ℝ,Event) incl q = (dι q).comp (mfderiv A₂ A id q) :=
      ContinuousLinearMap.ext (hilbert_inclusion_deriv q)
    rw [h]
    exact (incl_invertible q).comp (model_etale.invertible q)

end Model

/-! ### The setting and its product chart -/

section Chart

variable {S : ℝ} {B : Framed S} (hm : B.Maximal)

/-- The metric, the clock and the adapted frame of a framed product in the Euclidean model. -/
def hilbertSetting : Setting A₂ (hilbertMetric B.slabMetric) (cutClock B.times) :=
  model_etale.setting (Framed.setting hm) hilbert_atlas (hilbert_levels B.times)

/-- The identity maps the frame to the frame of the product model. -/
theorem hilbert_frame (q : B.times × X) (μ : Fin 4) :
    mfderiv A₂ A id q ((hilbertSetting hm).e μ q) = (Framed.setting hm).e μ q :=
  model_etale.frame_map (Framed.setting hm) hilbert_atlas (hilbert_levels B.times) q μ

/-- The inclusion of the slab is a product chart with the coefficients of the framed product. -/
def hilbertChart : ProductChart (hilbertSetting hm) (slab S) where
  map := incl
  etale := hilbert_inclusion
  embedding := incl_embedding
  range_eq := inclusion_range
  unique := B.unique
  clock _ := rfl
  n := B.n
  h := B.g
  frame i z := (B.e i.succ z).2
  smooth_n := B.smooth_n
  smooth_h := B.smooth_g
  smooth_frame i := (B.smooth_e i.succ).map (ContinuousLinearMap.snd ℝ ℝ X).contDiff
  n_pos := B.n_pos
  h_symm hz := B.symmetric _ hz
  h_pos := B.positive
  metric q u v := by
    rw [hilbert_inclusion_deriv,hilbert_inclusion_deriv]
    exact SlabMetric.field_apply _ _
  frame_eq i q := by
    rw [hilbert_inclusion_deriv,hilbert_frame,Framed.dι_e]
    exact Prod.ext (B.spatial_time (incl_slab q) i) rfl

end Chart

end Curvature.Recovery.Budgets

namespace Curvature.LowReference.JetData

open Aggregation.CapInputs (hilbertMetric hilbertModel hilbert_lapse model_etale)
open Optical.NormalizedPhase.Product (cutClock)
open Recovery (FramedProduct)
open Recovery.Budgets

attribute [local instance] Time.Domain.charts Time.Domain.manifold

variable {S Λ : ℝ} (D : JetData S Λ)

/-- The setting of the data in the Euclidean model. -/
def euclidean : Connection.Setting hilbertModel (hilbertMetric D.slabMetric)
    (cutClock D.times) := hilbertSetting D.maximal

theorem euclidean_vacuum : D.euclidean.metric.Vacuum :=
  model_etale.vacuum_map D.setting D.euclidean D.setting_vacuum

theorem euclidean_coulomb : D.euclidean.Coulomb :=
  model_etale.coulomb_map D.setting D.euclidean (hilbert_frame D.maximal) D.setting_coulomb

/-- The framed product of the data. Its leaves are the slices `{t} × ℝ³` and its chart is the
inclusion in `ℝ × ℝ³`. -/
def framedProduct : FramedProduct D.euclidean 0 S Λ :=
  .ofChart D.length (by linarith [D.time]) (hilbertChart D.maximal) D.euclidean_vacuum
    D.euclidean_coulomb (fun q => by
      rw [hilbert_lapse]
      exact D.lapse _ (Optical.Lapse.Framed.incl_slab q)) D.one
    fun s hs x v => D.comparison (s,x) ⟨hs,mem_univ x⟩ v

end Curvature.LowReference.JetData
