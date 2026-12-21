import Curvature.Parabolic.Continuation.Weighted
import Curvature.Parabolic.Continuation.Sobolev.Integer

/-!
# Uniform Fourier bounds of weighted mixed derivatives

Lemma 53.31 (`st:fd067-2:parameters`). Use the integer norm
comparison after proving that every weighted spatial slice is
smooth. The estimate provides the actual real Hᵐ class, with a
bound independent of the parameter and time.
-/

open Filter MeasureTheory Metric Set
open scoped ENNReal ContDiff Topology
noncomputable section

namespace Curvature.Initial.Continuity.Parameters
open Parabolic
open Parabolic.Graph (Plane)
open Parabolic.Continuation
open Curvature.Parabolic.Pointwise (Point strip)
open Sobolev (MultiIndex)
open Weighted (weightedSlice)

def Bounds (U : Set Plane) (b : ℝ) (r : Point Plane → ℝ) : Prop :=
  ∀ K : Set Plane, IsCompact K → K ⊆ U →
    ∀ {n : ℕ} (e : Fin n → Point Plane) (α : MultiIndex n) (q : ℝ), 0 ≤ q → ∀ m : ℕ,
    let G := Mixed.derivsWithin e α r (strip (-2) b U)
    (∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ strip (-2) b K, Weight.power q z.2.2 * ‖G z‖ ≤ C) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ K, ∀ t ∈ Icc (-2) b, ∃ v : H (m:ℝ),
      Represents m (weightedSlice q G p t) v ∧ ‖v‖ ≤ B

theorem bounds {U : Set Plane} {b : ℝ} {r : Point Plane → ℝ}
    (h : Weighted.Incoming (-2) b 1 U r) : Bounds U b r := by
  intro K hk hK n e α q hq m G
  obtain ⟨hl,hu⟩ := h.mixed e α
  obtain ⟨B,hB,hb⟩ := hu K hk hK q hq m
  refine ⟨hl K hk hK q hq,(3:ℝ)^((m:ℝ)/2) * B.toReal,by positivity,?_⟩
  intro p hp t ht
  have hc : ContDiff ℝ ∞ (weightedSlice q G p t) :=
    (Weight.smooth q).mul (Weighted.slice_smooth h.lt h.open_set h.smooth
      ((Mixed.word α).map e).get (hK hp) ht)
  obtain ⟨v,hv,_⟩ := represents_of_finite hc ((hb p hp t ht).trans_lt hB)
  exact ⟨v,hv,(hv.bounds hc).2.trans (mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono hB.ne (hb p hp t ht)) (by positivity))⟩

end Curvature.Initial.Continuity.Parameters
