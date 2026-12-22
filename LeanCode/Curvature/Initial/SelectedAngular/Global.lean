import Curvature.Initial.SelectedCutoff
import Curvature.Initial.SelectedRound

/-!
# Summing the five separate supremum bounds after spatial cutoff
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SelectedAngular
open Angular (Sphere planeAt)
open ForcedStrip (Phase Types Direction Datum)
open Parabolic.Graph (Field Ambient Label Plane)
open CutoffData (R U Spatial)
open Continuity (times box)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

open StripSelection (Frame phase)
open ForcedStrip (S2)
open SelectedCutoff (cost cost_nonneg)

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

def pointSize (V : Seed) (w : Sphere) (x : Ambient) :=
  ‖V (x,w)‖ₑ + ‖Optical.angular V w x‖ₑ + secondSize V w x +
    ‖Optical.Dx V w x‖ₑ + mixedSize V w x

variable {V : Seed} {w : Sphere} {x : Ambient} {M : ℝ}

private theorem five (hM : 0 ≤ M) :
    ENNReal.ofReal M + ENNReal.ofReal M + ENNReal.ofReal M + ENNReal.ofReal M + ENNReal.ofReal M =
      ENNReal.ofReal (5*M) := by
  simp (disch := positivity) only [← ENNReal.ofReal_add]
  congr 1
  ring

theorem Pointwise.bounds (h : Pointwise V w x M) :
    ‖V (x,w)‖ₑ ≤ ENNReal.ofReal M ∧ ‖Optical.angular V w x‖ₑ ≤ ENNReal.ofReal M ∧
    secondSize V w x ≤ ENNReal.ofReal M ∧ ‖Optical.Dx V w x‖ₑ ≤ ENNReal.ofReal M ∧
    mixedSize V w x ≤ ENNReal.ofReal M := by
  refine ⟨?_,?_,iSup₂_le fun v hv => iSup₂_le fun e he => ?_,?_,
    iSup₂_le fun v hv => iSup₂_le fun e he => ?_⟩
  · rw [← ofReal_norm,Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal h.value
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal h.angular
  · rw [← ofReal_norm,Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (h.second v e hv he)
  · rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal h.spatial
  · rw [← ofReal_norm,Real.norm_eq_abs]
    exact ENNReal.ofReal_le_ofReal (h.mixed v e hv he)

theorem Pointwise.sum (h : Pointwise V w x M) :
    pointSize V w x ≤ ENNReal.ofReal (5*M) := by
  obtain ⟨hu,ha,hb,hc,hd⟩ := h.bounds
  rw [← five ((abs_nonneg _).trans h.value)]
  exact add_le_add (add_le_add (add_le_add (add_le_add hu ha) hb) hc) hd

theorem total (hM : 0 ≤ M) (h : ∀ x w, Pointwise V w x M) :
    globalSize V ≤ ENNReal.ofReal (5*M) := by
  rw [← five hM,add_assoc _ (ENNReal.ofReal M) (ENNReal.ofReal M)]
  refine add_le_add (iSup_le fun x => ?_) (iSup₂_le fun x w =>
    add_le_add (h x w).bounds.2.2.2.1 (h x w).bounds.2.2.2.2)
  exact add_le_add (add_le_add (iSup_le fun w => (h x w).bounds.1)
    (iSup_le fun w => (h x w).bounds.2.1)) (iSup_le fun w => (h x w).bounds.2.2.1)

theorem local_point {F : Phase} (h : S2 F) (hx : x ∈ F.inside w)
    (ha : ArcBounds (R F) w x M) : Pointwise (R F) w x M :=
  SelectedRound.pointwise ((h.smooth_joint.contMDiffAt
    (h.open_interior.mem_nhds (show (x,w) ∈ F.interiorSet from hx))).sub
      (Inversion.flat_smooth_phase (x,w))) ha

variable {ε D CL CG : ℝ} {g k : Field} (S : Strip.Uniform ε D CL CG g k) (B : Frame)
local notation "F" => phase S B

theorem cutoff (a : CutoffData.Spatial) (hM : 0 ≤ M)
    (h : ∀ w x, x ∈ (F).inside w → ArcBounds (R F) w x M) :
    ContMDiff I 𝓘(ℝ,ℝ) ∞ (U a F) ∧
      globalSize (Bounds.deviation (U a F)) ≤ ENNReal.ofReal (5 * ((1+cost a)*M)) := by
  have ht := SelectedCutoff.smooth S B a
  refine ⟨ht,total (mul_nonneg (add_nonneg zero_le_one (cost_nonneg a)) hM)
    fun x w => SelectedRound.pointwise ?_ (SelectedCutoff.multiply S B a hM h x w)⟩
  exact (ht (x,w)).sub (Inversion.flat_smooth_phase (x,w))

end Curvature.Initial.SelectedAngular
