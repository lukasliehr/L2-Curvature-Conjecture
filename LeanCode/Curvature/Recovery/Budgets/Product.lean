import Curvature.LowReference.LowEstimates
import Curvature.Recovery.AtomData.EntryProduct
import Curvature.Recovery.Budgets.HilbertProduct
import Curvature.Strategy.Provisional.JointPhase

/-!
# One product with its frame, potential and phases

For Definition `st:fd179-1:prefix`. A reference product consists of one framed product
`[0,S] × ℝ³` with the data of `st:fm180-5:jet-data`, one normalized potential in mixed indices and
one pair of signed phases. The framed product with the faces of all labels, on which the recovery
norms are formed, and the wave product, on which the waves live, are read off from these fields.
They have the same points, the same metric, the same frame and the same phases.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Recovery.Budgets

open Aggregation.CapInputs (HilbertEvent hilbertMetric hilbertModel model_dim model_etale
  modelIdentity toHilbert)
open Angular (Sphere)
open AtomData (SameProduct place)
open Bel (ChartPoint ChartSmooth)
open Harmonic (X)
open Optical.Lapse (slab)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "A₂" => hilbertModel

section Model

variable {J : Time.Domain}

/-- The identity to the Euclidean model is étale. -/
theorem hilbert_etale : ProductSlab.Etale A A₂ (id : J × X → J × X) where
  dim := model_dim.symm
  smooth := (modelIdentity J).symm.contMDiff
  extensions := hilbert_extensions transitions
  invertible q := ⟨(modelIdentity J).symm.mfderivToContinuousLinearEquiv (by simp) q,rfl⟩

theorem hilbert_inverse (q : J × X) (v : TangentSpace A q) :
    mfderiv A₂ A id q (mfderiv A A₂ id q v) = v := by
  have h := mfderiv_comp_apply (I := A) (I' := A₂) (I'' := A) q
    (model_etale.mdiff (id q)) (hilbert_etale.mdiff q) v
  rw [Function.comp_id,mfderiv_id] at h
  exact h.symm

/-- Joint smoothness in the point and the direction is the same in both models. -/
theorem hilbert_parameter {f : (J × X) × Sphere → ℝ} (hf : SmoothScalar ((A).prod (𝓡 2)) f) :
    SmoothScalar ((A₂).prod (𝓡 2)) f := by
  intro p a hp
  let L : (HilbertEvent × EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] (Event × EuclideanSpace ℝ (Fin 2)) :=
    toHilbert.symm.prodCongr (.refl ℝ _)
  have hs : (extChartAt ((A₂).prod (𝓡 2)) a).source = (extChartAt ((A).prod (𝓡 2)) a).source := by
    rw [extChartAt_source,extChartAt_source]
  have hc (z : (J × X) × Sphere) :
      L (extChartAt ((A₂).prod (𝓡 2)) a z) = extChartAt ((A).prod (𝓡 2)) a z := by
    rw [extChartAt_prod,extChartAt_prod]
    refine Prod.ext ?_ rfl
    exact (congrArg toHilbert.symm (congrFun
      ((A).coe_extChartAt_transContinuousLinearEquiv toHilbert a.1) z.1)).trans
        (toHilbert.symm_apply_apply _)
  obtain ⟨τ,D,h⟩ := hf p a (hs ▸ hp)
  refine ⟨τ ∘ L,L ⁻¹' D,h.isOpen.preimage L.continuous,?_,
    h.smooth.comp L.contDiff.contDiffOn fun _ hz => hz,fun z hz hz' => ?_⟩
  · rw [mem_preimage,hc]
    exact h.mem
  · rw [mem_preimage,hc] at hz'
    rw [Function.comp_apply,hc]
    exact h.agrees z (hs ▸ hz) hz'

end Model

/-- One product with its frame, one normalized potential in mixed indices and one pair of signed
phases. The metric, the lapse and the frame satisfy `st:fm180-5:jet-data` with `Λ = 2`. -/
structure ReferenceProduct (S : ℝ) where
  jet : LowReference.JetData S 2
  phases : Strategy.Provisional.PhasePair jet.toFramed
  potential : Fin 3 → ChartPoint → Connection.Mat
  smooth : ∀ i α β, ChartSmooth (slab S) fun z => potential i z α β
  normalized : LowReference.IsPotential jet.toFramed potential

namespace ReferenceProduct

variable {S : ℝ} (D : ReferenceProduct S)

/-- The product and the phases as a wave product. -/
def wave : ProductSlab.Data S where
  pos := D.jet.length
  le_one := D.jet.time
  G := D.jet.field
  frame := D.jet.setting
  product := D.jet.field_form
  vacuum := D.jet.setting_vacuum
  coulomb := D.jet.setting_coulomb
  u σ θ := D.phases.phase σ θ ∘ incl
  smooth_u σ θ := (D.phases.signed σ θ).smooth_u
  slope_pos σ θ := (D.phases.signed σ θ).slope_pos
  signed σ θ := (D.phases.signed σ θ).signed

/-- The product as a framed product over the Euclidean model. -/
abbrev framed : FramedProduct D.jet.euclidean 0 S 2 := D.jet.framedProduct

theorem framed_leaf (s : D.framed.J) (x : X) : D.framed.leaf s x = (s,x) :=
  D.framed.chart.embedding.injective (D.framed.chart.map_slice _ _)

/-- The phases with all the labels `(σ,ω,h)`. -/
def faces : FaceFamily A₂ (hilbertMetric D.jet.slabMetric) (cutClock D.jet.times) where
  u := D.phases.joint
  smooth σ := hilbert_parameter (D.phases.joint_smooth σ)
  positive σ θ p := ((D.phases.signed σ θ).slope_pos p).trans_eq
    (model_etale.slope D.jet.setting.metric.toSmoothMetric D.jet.setting.clock
      (D.phases.signed σ θ).smooth_u p).symm
  equation σ θ p := by
    have hu := (D.phases.signed σ θ).smooth_u
    have hg := D.jet.setting.metric.toSmoothMetric
    refine (model_etale.deriv hu.mdifferentiable p _).trans ?_
    refine (congrArg _ (model_etale.normal hg D.jet.setting.clock p)).trans ?_
    exact ((D.phases.signed σ θ).signed p).trans
      (congrArg (-σ.val * ·) (model_etale.slope hg D.jet.setting.clock hu p).symm)
  labels := univ

theorem faces_labels : D.faces.labels = univ := rfl

/-- The coordinates of the leaves are the labels of the wave product. -/
theorem place_eq : place D.framed D.wave.full = id :=
  funext fun q => (AtomData.place_leaf D.framed D.wave.full q.1 q.2).trans (D.framed_leaf _ _)

private theorem same_of_eq {f : D.jet.times × X → D.jet.times × X} (h : f = id) :
    ProductSlab.Etale A A₂ f ∧
      D.jet.field = inducedField A A₂ f (hilbertMetric D.jet.slabMetric) ∧
        ∀ q μ, mfderiv A A₂ f q (D.jet.setting.e μ q) = D.jet.euclidean.e μ (f q) := by
  subst h
  refine ⟨hilbert_etale,?_,fun q μ => ?_⟩
  · funext q
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    exact (congrArg₂ (fun a b => D.jet.field q a b) (hilbert_inverse q u)
      (hilbert_inverse q v)).symm
  · refine (model_etale.invertible q).injective ?_
    exact (hilbert_inverse q _).trans (hilbert_frame D.jet.maximal q μ).symm

/-- The wave product is the framed product, with the same metric and the same frame. -/
theorem same : SameProduct D.wave.toFramed D.framed :=
  let h := D.same_of_eq D.place_eq
  ⟨h.1,h.2.1,h.2.2⟩

/-- The phases of the wave product are the phases of the faces. -/
theorem same_phases (σ : Strategy.Sign) (θ : Sphere) (q : D.wave.full.J × X) :
    D.wave.u σ θ q = D.faces.u σ (place D.framed D.wave.full q,θ) := by
  rw [D.place_eq]
  rfl

end ReferenceProduct
end Curvature.Recovery.Budgets
