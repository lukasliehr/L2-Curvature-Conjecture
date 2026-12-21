import Curvature.Registration.Family.Member.Scaling
import Curvature.Regional.Balance.Tensor
import Curvature.Regional.Interior.Chart

/-!
# Comparing the graph current with the graph observer

On the entire earlier graph the Bel current uses three copies of
the reference normal. Its upper bound uses the observer norm at
the graph normal. The change of observer uses all four slots.
-/

open Filter MeasureTheory Metric Set IsManifold Manifold
open scoped ENNReal ContDiff Topology Manifold
noncomputable section

namespace Curvature.Registration

open Harmonic (X)
open Temporal (Model)
open Regional (frame curvature_weyl)
open Regional.Balance (current current_apply)
open Extension.Classical (Choices Setup)
local notation "L" => 𝓡∂ 4

namespace FamilyConstants
variable (F : FamilyConstants)

theorem tilt_factor {a : ℝ} (ha : 0 < a) (hh : a ≤ F.Λ) :
    a/4 * (1+4*a^2)^4 ≤ F.CE / 24 := by
  refine le_trans (b := F.Λ/4 * (1+4*F.Λ^2)^4) ?_ ?_
  · have h := F.Λ_pos
    gcongr
  · rw [CE]
    exact le_of_eq (by ring)
end FamilyConstants

namespace UnitSlab

theorem graph_current (R : UnitSlab true) (F : FamilyConstants) (p : R.M)
    (u : TangentSpace L p) (hu : R.g p u u = -1)
    (hf : R.g p (R.T p) u < 0) (ht : -R.g p (R.T p) u ≤ F.Λ) :
    ENNReal.ofReal (current R p u) ≤ ENNReal.ofReal (F.CE/24) *
      ‖R.C.metric.observerNorm hu (R.C.metric.jetTensor 0 p)‖ₑ ^ 2 := by
  letI := tangent_finite L p
  have hw := curvature_weyl R p
  have he := Bel.Q_pairs hw (Regional.frame R p).frame (R.C.frame p).orientation
  have hU : Bel.FutureUnit R.C.orientation u := by
    refine ⟨(DivCurl.TimeOrientation.future_iff_reference R.C.metric
      (Regional.frame R p).future.1 u).mpr ⟨hu.trans_lt neg_one_lt_zero,?_⟩,hu⟩
    exact (R.C.metric.symm p _ _).trans_lt hf
  have hc := ((Regional.frame R p).unit_comparison R.C.metric hw hU).2.2.2
  have hpos : 0 ≤ R.C.metric.observerNorm hu (R.C.metric.jetTensor 0 p) :=
    Real.sqrt_nonneg _
  rw [current_apply,he.exchange,he.second,Real.enorm_of_nonneg hpos,
    ← ENNReal.ofReal_pow hpos,← ENNReal.ofReal_mul (div_pos F.CE_pos (by norm_num)).le]
  exact ENNReal.ofReal_le_ofReal (hc.trans (mul_le_mul_of_nonneg_right
    (F.tilt_factor (neg_pos.mpr hf) ht) (sq_nonneg _)))

end UnitSlab

namespace Family.Base

variable {c : Choices} {s : Setup c} {cStar Cext M η K v₀ : ℝ} {F : FamilyConstants}
    {W : StripWindow K v₀} {A : SignedReference s cStar Cext M η} (I : Base W F A)

theorem current_bound {x : X} (hx : x ∈ I.G.graphBase) :
    ENNReal.ofReal (I.belRegion.P (I.G.graph x) (I.G.T₀ x)) ≤
      ENNReal.ofReal (F.CE/24) * I.G.graphSq 0 x := by
  have hV := ball_subset_ball F.outer.le (I.G.graph_base_sub hx)
  have hz : I.G.graph x ∈ I.belRegion.O :=
    I.belRegion.omega_subset (I.region_omega.symm ▸ (show I.G.graph x ∈ I.G.Ω from hx))
  have hs : (I.G.h x,x) ∈ SpatialCap.slab := I.bel_sub hz
  have hu := I.G.unit x hV
  have hf := I.G.future x hV
  have ht := I.G.tilt x hV
  change I.cap.R.coordMetric (I.G.graph x) (I.G.T₀ x) (I.G.T₀ x) = -1 at hu
  rw [I.belChart.P_apply hz,I.belChart_dY hz,FamilyGeometry.graphSq,UnitSlab.jetSq,dif_pos hu]
  rw [UnitSlab.coordMetric_apply,I.cap.R.coordT_push hs] at hf ht
  exact I.cap.R.graph_current F _ _ hu hf ht

end Family.Base
end Curvature.Registration
