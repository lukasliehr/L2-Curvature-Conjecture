import Curvature.Strategy.FaceRecords.FirstAngular
import Curvature.Strategy.FaceRecords.Inputs
import Curvature.Strategy.FaceRecords.Traces

/-!
# Larger constants in the optical estimates

For Step 2 of `st:a28-optical-prefix:main`. The lapse, ordinary, first angular and trace estimates
of the face records keep their form when the constant of their right side is enlarged. This allows
one constant `C_opt` for all linear bounds.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072

namespace Curvature.Strategy.PrefixWaves

open Initial.Annulus (CutoffInput Parameters)
open Optical (SignedFaces)
open Optical.AngularGeometry (ChartNorm)
open Optical.FixedFace (TurnLength)
open Optical.Lapse (UniformProduct)
open Optical.NormalizedPhase.Product (cutClock)
open Provisional

attribute [local instance] Time.Domain.charts Time.Domain.manifold
attribute [local instance] Optical.ReferenceCut.leafCharts Optical.ReferenceCut.leafManifold

section Rows

theorem angularRows_mono {M : ChartNorm → TurnLength → ℝ≥0∞} {C C' e e' : ℝ}
    (h : AngularRows M C e) (hC : C ≤ C') (he : e ≤ e') : AngularRows M C' e' where
  normal := h.normal.trans (ENNReal.ofReal_le_ofReal hC)
  fields := h.fields.trans (ENNReal.ofReal_le_ofReal he)
  lapse := h.lapse.trans (ENNReal.ofReal_le_ofReal he)
  rays := h.rays.trans (ENNReal.ofReal_le_ofReal he)

theorem faceEstimates_mono {S Λ a K v s : ℝ} {B : Optical.Lapse.Data S Λ a}
    {C : Optical.FixedFace.Charts B K} {hs : s ∈ Ioc 0 S} {r r' : ℝ≥0∞}
    (h : FaceEstimates C v hs r) (hr : r ≤ r') : FaceEstimates C v hs r' where
  initial := h.initial.trans hr
  second m hm := (h.second m hm).trans hr
  transverse m hm := (h.transverse m hm).trans hr
  ordinary hs' := ⟨(h.ordinary hs').1.trans hr,(h.ordinary hs').2.trans hr⟩

end Rows

section Records

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {S d : ℝ} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {z : Sizes}
    {I : Inputs P D hs S d z} {C C' : ℝ}

theorem size_le_size (hC : C ≤ C') : ENNReal.ofReal (C * z.η) ≤ ENNReal.ofReal (C' * z.η) :=
  ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC z.η_mem.1.le)

theorem lapseEstimates_mono {e : ℝ} {N : NormalRecord I e} {L : I.Labels N.comparison} {D₀ : ℝ}
    {H : L.Comparison D₀} (h : LapseEstimates I N H C) (hC : C ≤ C') :
    LapseEstimates I N H C' := by
  obtain ⟨ha,hm,ht,h₁,h₂,h₃⟩ := h
  have hr : ENNReal.ofReal (C * z.m) ≤ ENNReal.ofReal (C' * z.m) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC z.m_mem.1.le)
  refine ⟨ha,hm,ht,h₁.mono hC z.m_mem.1.le le_rfl,h₂.trans hr,fun σ θ v s₀ s₁ h₀ h h' => ?_⟩
  obtain ⟨a,b⟩ := h₃ σ θ v s₀ s₁ h₀ h h'
  exact ⟨⟨a.area,a.flux,a.bound.trans hr,a.singleton⟩,⟨b.area,b.flux,b.bound.trans hr,b.singleton⟩⟩

theorem ordinaryEstimates_mono {Λ : ℝ} {hc : Compared I.toFramed Λ} {L : I.Labels hc} {D₀ K : ℝ}
    {H : L.Comparison D₀} {hK : D₀ ≤ K} {h : ℝ} (ho : OrdinaryEstimates I hc H hK h C)
    (hC : C ≤ C') : OrdinaryEstimates I hc H hK h C' := by
  obtain ⟨ha,hm,ht,h₁,h₂⟩ := ho
  refine ⟨ha,hm,ht,h₁.mono hC z.η_mem.1.le le_rfl,fun σ θ v => ?_⟩
  obtain ⟨⟨a,b⟩,a',b'⟩ := h₂ σ θ v
  exact ⟨⟨a,faceEstimates_mono b (size_le_size hC)⟩,a',faceEstimates_mono b' (size_le_size hC)⟩

end Records

section Traces

variable {S Λ : ℝ} {D : UniformProduct S Λ} {W : SignedFaces D} {E E' : ℝ}

theorem restrictedBounds_mono {r s : ℝ} {hrs : r < s}
    {hK : (Time.Domain.closedInterval hrs).carrier ⊆ D.times.carrier}
    (h : W.RestrictedBounds hrs hK E) (hE : E ≤ E') : W.RestrictedBounds hrs hK E' := by
  unfold SignedFaces.RestrictedBounds at h ⊢
  intro K B
  letI := B.charts
  letI := B.manifold
  letI := TimeCut.leafCharts (t := cutClock D.times) (K := K) (J := D.times) hK
  letI := TimeCut.leafManifold (t := cutClock D.times) (K := K) (J := D.times) hK
  intro F σ
  obtain ⟨⟨h₁,h₂,h₃⟩,h₄⟩ := h σ
  have he := ENNReal.ofReal_le_ofReal hE
  exact ⟨⟨h₁.trans he,h₂,fun i k θ v => (h₃ i k θ v).trans
    (ENNReal.coe_le_coe.mpr (Real.toNNReal_le_toNNReal hE))⟩,fun θ v => (h₄ θ v).trans he⟩

theorem singletonBounds_mono {t : ℝ} (h : W.SingletonBounds t E) (hE : E ≤ E') :
    W.SingletonBounds t E' :=
  ⟨h.hessian_face,h.derivatives,fun σ θ v i k => (h.hessian_trace σ θ v i k).trans
    (ENNReal.ofReal_le_ofReal hE)⟩

end Traces

end Curvature.Strategy.PrefixWaves
