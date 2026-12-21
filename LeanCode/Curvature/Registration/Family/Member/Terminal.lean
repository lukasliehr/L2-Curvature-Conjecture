import Curvature.Registration.Family.Member.Scaling
import Curvature.Registration.Family.Member.Flux
import Curvature.Registration.Family.Cylinder.Volume
import Curvature.Registration.Family.Scalar.Basic

/-!
# The terminal contribution and the full-face contribution

Lemma 125.16 (`st:fd188-2:member`). Use the actual upper time in
the slice supremum. The flux uses every level of both full phase
families, with no masks or lapse in the face measure.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration.Family.Base

open Harmonic (X)
open Regional (length energy flux)
open Extension.Classical (Choices Setup)

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η} (I : Base W F A)

def fullFlux := unweightedFlux I.cap.B.phases (I.cap.R.C.metric.jetTensor 0) I.D

theorem terminal_energy :
    (∫⁻ p in I.G.inner, W.leafSq W.b 0 p ∂W.leafVolume W.b) ≤
      energy I.cap.R (I.cap.R.C.metric.jetTensor 0) I.D ^ 2 := by
  let R := I.cap.R
  let t := UnitTime.zero true
  let e := R.label t
  let C := Family.cylinder I.cap.B I.G I.size
  let f := length R (R.C.metric.jetTensor 0) ∘ R.j t
  let E := R.j t ⁻¹' I.D
  have he : MeasurableSet E := I.compactD.measurableSet.preimage measurable_subtype_coe
  have hm : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hs : ball (0:X) F.Rin ⊆ e ⁻¹' E :=
    fun x hx => ⟨(0,x),I.G.terminal_sub ⟨x,hx,rfl⟩,rfl⟩
  have hν : (R.μ t).restrict E = ((C.μ 0).restrict (e ⁻¹' E)).map e := by
    have hu : (C.μ 0).map e = R.μ t := Family.coordMeasure I.cap.B I.G I.size t
    rw [← hu,Measure.restrict_map hm.measurable he]
  have hc : I.G.inducedB.restrict (ball (0:X) F.Rin) = (C.μ 0).restrict (ball (0:X) F.Rin) := by
    unfold FamilyGeometry.inducedB Caps.induced SpatialCap.Cylinder.μ
    rw [restrict_withDensity measurableSet_ball,restrict_withDensity measurableSet_ball,
      Measure.restrict_restrict_of_subset (ball_subset_ball (F.inner.trans F.R₁_lt).le)]
    rfl
  have hle : eLpNorm f 2 ((R.μ t).restrict E) ≤ energy R (R.C.metric.jetTensor 0) I.D :=
    le_iSup_of_le t le_rfl
  rw [hν,hm.eLpNorm_map_measure] at hle
  rw [← (I.G.caps 0).1,hc]
  refine Eq.trans_le ?_ (pow_le_pow_left₀ zero_le ((eLpNorm_mono_measure
    (f ∘ e) (Measure.restrict_mono_set (C.μ 0) hs)).trans hle) _)
  rw [← Family.integral_sq]
  exact lintegral_congr fun x => R.capSq_eq 0 x

theorem joint :
    (1/2 : ℝ≥0∞) * I.fullFlux ^ 2 +
      (∫⁻ p in I.G.inner, W.leafSq W.b 0 p ∂W.leafVolume W.b) ≤
      energy I.cap.R (I.cap.R.C.metric.jetTensor 0) I.D ^ 2 +
        flux I.cap.B.phases (I.cap.R.C.metric.jetTensor 0) I.D ^ 2 :=
  (add_le_add (unweightedFlux_bound I.cap.B _ _) I.terminal_energy).trans_eq (add_comm _ _)

end Curvature.Registration.Family.Base
