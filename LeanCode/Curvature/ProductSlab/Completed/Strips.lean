import Curvature.ProductSlab.Completion
import Curvature.ProductSlab.Restriction

/-!
# Restriction of the conditions of a cut to smaller windows

For `st:fm160-1:chart` and `st:fd160-1:restrict-chart`. Every label is a face over its own closed
strip `[r,r'] × ℝ³`. The balance on this strip for all tests of the strip implies the balance over
every window which contains the strip. The bounds of the slices and the sections and the
coefficient norms pass to smaller windows.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology ENNReal
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.ProductSlab

open Angular (Space)
open Atoms (Test stress bulk differentialSupport)
open Optical.NormalizedPhase.Interval
open Optical.ReferenceCut

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model

variable {S : ℝ} {V W : Window S} (h : V.J.carrier ⊆ W.J.carrier) {f : W.J × Space → ℝ}

section Tests

theorem cut_closed : Topology.IsClosedEmbedding (cut h : V.J × Space → W.J × Space) := by
  refine ⟨cut_embedding h,?_⟩
  rw [cut_range]
  exact (isClosed_Icc (a := V.a) (b := V.b)).preimage (continuous_subtype_val.comp continuous_fst)

/-- Restriction to a closed strip preserves smoothness and compact differential support. -/
theorem test_cut (hf : Test A f) : Test A (f ∘ cut h) := by
  refine ⟨(cut_etale h).scalar hf.smooth,((cut_closed h).isCompact_preimage
    hf.compact).of_isClosed_subset isClosed_closure (closure_minimal (fun q hq => ?_)
      (isClosed_closure.preimage (cut_embedding h).continuous))⟩
  by_contra hn
  refine hq (ContinuousLinearMap.ext fun v => ?_)
  rw [(cut_etale h).deriv hf.smooth.mdifferentiable q v,Atoms.derivative_zero hn]
  rfl

end Tests

namespace Framed

variable (D : Framed S)

theorem stress_cut (hf : SmoothScalar A f) (q : V.J × Space) :
    stress (g := D.metric V) (f ∘ cut h) q ((D.setting V).e 0 q) ((D.setting V).e 0 q) =
      stress (g := D.metric W) f (cut h q) ((D.setting W).e 0 (cut h q))
        ((D.setting W).e 0 (cut h q)) := by
  have hT := D.T_cut h hf.mdifferentiable q
  have hd := D.d_cut h hf.mdifferentiable q
  rw [Atoms.stress_time (D.setting V),Atoms.stress_time (D.setting W),hT,hd]

theorem cap_cut (hf : SmoothScalar A f) (R : Set (W.J × Space)) (r : V.J) :
    D.cap V (cut h ⁻¹' R) (f ∘ cut h) r = D.cap W R f (V.J.inclusion h r) :=
  integral_congr_ae (.of_forall fun x => D.stress_cut h hf (r,x))

/-- The bulk integral over a region of the smaller strip. -/
theorem source_cut (hf : SmoothScalar A f) {R : Set (W.J × Space)} (hR : MeasurableSet R)
    (hs : ∀ q ∈ R, q.1.val ∈ V.J.carrier) :
    D.source V (cut h ⁻¹' R) (f ∘ cut h) = D.source W R f := by
  have hc := cut_measurableEmbedding h
  have he : (∫ q in cut h ⁻¹' R, bulk (D.setting W) f (cut h q) ∂D.vol V) =
      ∫ q in R, bulk (D.setting W) f q ∂(D.vol V).map (cut h) :=
    (hc.setIntegral_map _ _).symm
  refine (integral_congr_ae (.of_forall fun q => D.bulk_cut h hf q)).trans (he.trans ?_)
  rw [D.vol_cut h,Measure.restrict_restrict hR]
  exact congrArg (fun s => ∫ q in s, bulk (D.setting W) f q ∂D.vol W)
    (inter_eq_left.mpr hs)

end Framed

namespace Face

variable {D : Data S} (H : Face D W)

/-- The label as a face over its own closed strip `[r,r'] × ℝ³`. -/
def own : Face D H.window where
  σ := H.σ
  θ := H.θ
  c := H.c
  r := H.r
  r' := H.r'
  lt := H.lt
  sub := Subset.rfl
  nonempty := by
    obtain ⟨q,hq,hr⟩ := H.nonempty
    exact ⟨(⟨q.1.val,hr⟩,q.2),hq,hr⟩

/-- The energy balance on the strip of the label implies the one over the window. -/
theorem balance_of_own (hb : H.own.Balance) : H.Balance := by
  intro f hf
  have hs : H.window.J.carrier ⊆ W.J.carrier := H.sub
  have hR : H.own.region = cut hs ⁻¹' H.region := rfl
  have he := hb (f ∘ cut hs) (test_cut hs hf)
  have h₁ := D.cap_cut hs hf.smooth H.region H.own.last
  have h₂ := D.cap_cut hs hf.smooth H.region H.own.first
  have h₃ := D.source_cut hs hf.smooth H.region_measurable fun q hq => hq.2
  have h₄ : H.own.flux (f ∘ cut hs) = H.flux f := by
    refine congrArg ((1/2) * ·) ?_
    have hm : H.measure = H.own.measure.map (cut hs) := H.own.extend_measure hs
    rw [hm,(cut_measurableEmbedding hs).lintegral_map]
    refine lintegral_congr fun q => ?_
    rw [H.own.extend_ray hs hf.smooth.mdifferentiable q,H.own.extend_screen hs hf.smooth q]
    rfl
  rw [hR,h₁,h₂,h₃,h₄] at he
  exact he

end Face

namespace Data

variable (D : Data S) (W)

/-- Condition (i) of the cut for all tests on the closed strip `[r,r'] × ℝ³` of each face. -/
def StripBalance : Prop := ∀ H : Face D W, H.own.Balance

variable {D W}

theorem StripBalance.balance (hb : D.StripBalance W) : D.Balance W :=
  fun H => H.balance_of_own (hb H)

end Data
end Curvature.ProductSlab
