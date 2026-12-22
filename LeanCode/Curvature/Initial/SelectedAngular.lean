import Curvature.Initial.SelectedAngular.Strip
import Curvature.Initial.SelectedAngular.Global

/-!
# Two angular derivatives by vertical integration, `st:initial-bounds:selected-phase:angular`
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

open Annulus (CutoffInput Parameters)
open SelectedStrip (Preparation)
open StripSelection (Frame phase)
open NormalPacket (Member)
open ForcedStrip

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {CL M ε₀ : ℝ} (P : Preparation p) (D : CutoffInput p)
    (S : Member P D) (B : Frame)
local notation "F" => phase S B
local notation "ε" => D.d.η.toReal

local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

def constant (M : ℝ) (a : CutoffData.Spatial) := (1 + SelectedCutoff.cost a) * M

theorem constant_ge (h : 0 ≤ M) (a : CutoffData.Spatial) : M ≤ constant M a :=
  le_mul_of_one_le_left h (le_add_of_nonneg_right (SelectedCutoff.cost_nonneg a))

structure Estimates (P : Preparation p) (D : CutoffInput p) (S : Member P D)
    (B : Frame) (M : ℝ) : Prop where
  local_bound : ∀ w x, x ∈ (phase S B).inside w →
    pointSize (R (phase S B)) w x ≤ ENNReal.ofReal (M * D.d.η.toReal)
  smooth : ∀ a : CutoffData.Spatial, ContMDiff I 𝓘(ℝ,ℝ) ∞ (U a (phase S B))
  full : ∀ a : CutoffData.Spatial, globalSize (Bounds.deviation (U a (phase S B))) ≤
    ENNReal.ofReal (constant M a * D.d.η.toReal)

theorem estimates (H : Datum CutoffData.types CL ε D.g D.k F)
    (hd : ε ≤ P.threshold) (hs : ε ≤ Second.threshold CL) :
    Estimates P D S B (5 * bound CL P.Cp) := by
  have ha := strip P D S B H hd hs
  have hm := mul_nonneg (zero_le_one.trans (bound_one H.ambient.constant P.Cp))
    H.ambient.positive.le
  refine ⟨fun w x hx => ?_,fun a => (cutoff S B a hm ha).1,fun a => ?_⟩
  · rw [mul_assoc]
    exact (local_point H.inverse hx (ha w x hx)).sum
  · refine (cutoff S B a hm ha).2.trans_eq ?_
    unfold constant
    congr 1
    ring

theorem uniform :
    ∃ M : ℝ, 1 ≤ M ∧ ∃ ε₀ ∈ Ioc (0:ℝ) P.threshold,
      ∀ D : CutoffInput p, 0 < D.d.η.toReal → D.d.η.toReal ≤ ε₀ →
        ∀ (S : Member P D) (B : Frame), Estimates P D S B M := by
  obtain ⟨CL,hCL,δ,hδ,_,_,hin⟩ := StripInputs.uniform P CutoffData.types
  have hr := (Second.threshold_mem hCL).1
  refine ⟨5*bound CL P.Cp,le_trans (bound_one hCL P.Cp)
    (le_mul_of_one_le_left (zero_le_one.trans (bound_one hCL _)) (by norm_num)),
    min δ (Second.threshold CL),⟨lt_min hδ.1 hr,(min_le_left ..).trans hδ.2⟩,?_⟩
  intro D hp hs S B
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hs
  exact estimates P D S B (hin D hp h₁ S B) (h₁.trans hδ.2) h₂

/-- Neither the strip threshold nor its constant uses the spatial
cutoff. The final multiplier uses only its first derivative norm. -/
theorem angular (β : ℝ) (_hβ : β ∈ Ioo (0:ℝ) (1/2)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∃ ε₀ ∈ Ioc (0:ℝ) P.threshold,
      (∀ a, M ≤ constant M a) ∧
      ∀ (D : CutoffInput p) (_ : 0 < D.d.η.toReal) (_ : D.d.η.toReal ≤ ε₀)
        (hs : D.d.η.toReal ≤ P.threshold) (B : Frame),
          Estimates P D (P.uniform D hs) B M := by
  obtain ⟨L,hL,δ,hδ,h⟩ := uniform P
  exact ⟨L,hL,δ,hδ,constant_ge (zero_le_one.trans hL),
    fun D hp hd hs B => h D hp hd (P.uniform D hs) B⟩

end Curvature.Initial.SelectedAngular
