import Curvature.ProductSlab.PullbackPhase
import Curvature.Recovery.Budgets.Product

/-!
# Fixed phases over the Euclidean model

For `st:fd180-6:budgets`. The recovery norms are formed over the model with the Euclidean space
`ℝ × ℝ³`, and the fixed phase data of the strategy live over the product model. The identity between
the two models is étale. The slopes of the phases agree and the unit normals correspond under the
differential of the identity, also after an angular derivative at a fixed point. Hence the fixed
phase data of `st:fm145-1:fixed-phase` over the product model give those over the Euclidean model
with the same comparison number.
-/

open Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048
set_option maxSynthPendingDepth 3

namespace Curvature.Recovery.Budgets.ReferenceProduct

open Aggregation.CapInputs (HilbertEvent hilbertMetric hilbertModel model_etale)
open Angular (Sphere planeAt)
open Dispersive (Target angularD angularD_comp)
open Harmonic (X)
open Optical (opticalMap)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval
open Optical.NormalizedPhase.Product (cutClock)
open Strategy (Sign)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "A₂" => hilbertModel

variable {S : ℝ} (D : ReferenceProduct S) (σ : Sign)

/-- The phase `u_σ` over the Euclidean model is a phase of sign `σ`. -/
theorem hilbert_phase : Strichartz.Phase A₂ (hilbertMetric D.jet.slabMetric)
    (cutClock D.jet.times) σ.val (D.faces.u σ) :=
  D.faces.phase (D.framed.slab.temporal D.framed.long) σ

theorem hilbert_phase_b (q : D.jet.times × X) (θ : Sphere) :
    (D.hilbert_phase σ).b q θ = (D.phases.strichartz σ).b q θ :=
  congrArg Inv.inv (model_etale.slope D.jet.setting.metric.toSmoothMetric D.jet.setting.clock
    (D.phases.signed σ θ).smooth_u q)

/-- The unit normals correspond under the identity of the models. -/
theorem hilbert_phase_N (q : D.jet.times × X) (θ : Sphere) :
    mfderiv A₂ A id q ((D.hilbert_phase σ).N q θ) = (D.phases.strichartz σ).N q θ := by
  rw [Strichartz.Phase.N,map_smul,D.hilbert_phase_b]
  exact congrArg ((D.phases.strichartz σ).b q θ • ·) (model_etale.sliceGradient
    D.jet.setting.metric.toSmoothMetric D.jet.setting.clock (D.phases.signed σ θ).smooth_u q)

variable {σ} {K : ℝ}

/-- The angular derivatives of the unit normals correspond as well. -/
theorem hilbert_phase_dN (h : D.phases.Fixed σ K) (q : D.jet.times × X) (θ : Sphere)
    (ζ : planeAt θ) :
    mfderiv A₂ A id q (angularD (F := HilbertEvent) ((D.hilbert_phase σ).N q) θ ζ) =
      angularD (F := Event) ((D.phases.strichartz σ).N q) θ ζ := by
  let L : Event →L[ℝ] HilbertEvent :=
    (((model_etale (J := D.jet.times)).push q).symm :
      TangentSpace A (id q) →L[ℝ] TangentSpace A₂ q)
  have hL (x : Event) : mfderiv A₂ A id q (L x) = x := model_etale.push_symm q x
  let f : Sphere → Event := (D.phases.strichartz σ).N q
  have hN : ((D.hilbert_phase σ).N q : Sphere → HilbertEvent) = L ∘ f := by
    funext ν
    refine (model_etale.invertible q).injective ((D.hilbert_phase_N σ q ν).trans ?_)
    exact (hL (f ν)).symm
  have hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ,Event) f θ := (h.N_angle q θ).mdifferentiableAt (by simp)
  have hc : angularD (L ∘ f) θ ζ = L (angularD f θ ζ) := by
    rw [angularD_comp L.differentiableAt hf ζ,ContinuousLinearMap.fderiv]
  refine (congrArg (fun e : Sphere → HilbertEvent =>
    mfderiv A₂ A id q (angularD e θ ζ)) hN).trans ?_
  exact (congrArg (mfderiv A₂ A id q) hc).trans (hL _)

theorem hilbert_phase_gram (h : D.phases.Fixed σ K) (q : D.jet.times × X) (θ : Sphere)
    (ζ : planeAt θ) :
    hilbertMetric D.jet.slabMetric q
      (angularD (F := HilbertEvent) ((D.hilbert_phase σ).N q) θ ζ)
      (angularD (F := HilbertEvent) ((D.hilbert_phase σ).N q) θ ζ) =
    D.jet.field q (angularD (F := Event) ((D.phases.strichartz σ).N q) θ ζ)
      (angularD (F := Event) ((D.phases.strichartz σ).N q) θ ζ) :=
  congrArg₂ (fun v w => D.jet.field q v w) (D.hilbert_phase_dN h q θ ζ) (D.hilbert_phase_dN h q θ ζ)

/-- The fixed phase data of both signs on the framed product of the recovery norms. -/
theorem fixed_phases (h : ∀ σ, D.phases.Fixed σ K) : D.framed.FixedPhases D.faces.u K := by
  intro σ
  refine D.framed.fixedPhase (D.hilbert_phase σ) (fun r θ => ?_) (h σ).one_le (fun q θ => ?_)
    (fun q θ => ?_) fun q θ ζ => ?_
  · obtain ⟨e,he⟩ := (h σ).charts r θ
    refine ⟨e,he.trans (funext fun x => ?_)⟩
    exact congrArg (fun q => (WithLp.toLp 2 (D.phases.joint σ (q,θ),
      Dispersive.angularGradient (fun ν => D.phases.joint σ (q,ν)) θ) : Target θ))
        (D.framed_leaf r x).symm
  · rw [D.hilbert_phase_b]
    exact (h σ).null_lapse q θ
  · rw [show (D.hilbert_phase σ).b q = (D.phases.strichartz σ).b q from
      funext (D.hilbert_phase_b σ q)]
    exact (h σ).angular q θ
  · rw [D.hilbert_phase_gram (h σ) q θ ζ]
    exact (h σ).gram q θ ζ

end Curvature.Recovery.Budgets.ReferenceProduct
