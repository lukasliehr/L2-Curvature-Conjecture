import Curvature.Initial.StripSelection.Joint

/-!
# Identification with the maximal chart for the same cutoff input

Every choice of preparation certificate supplies the same
time interval and the same heights in fixed axes. For arbitrary
horizontal bases the normalized Cartesian phase, cutoff, and all
orders of spatial derivatives agree through both boundary leaves.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.StripSelection
open Parabolic.Graph (Field Ambient Label Plane Φ strip)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open ForcedStrip (Phase S2)
open Continuity (times box Incoming)
open Extension.Classical (Setup Matrix3)
open Sobolev (axis)
open Local (rotate)
open Strip (Uniform Directional)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {e D CL CG : ℝ} {g k : Field}
open CutoffData (Chart Datum Choices)
open SelectedStrip (Preparation)

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}

variable (P : Preparation p) (d : Datum p) (hs : d.val.d.η.toReal ≤ P.threshold) (B : Frame)
local notation "sel" => P.uniform d.val hs
local notation "stripPhase" => phase sel B


def chart (w : Sphere) : Chart d w where
  C := P.Cp
  prepared := P.prepared d.val hs d.property
  Q := B.Q w
  orthogonal := B.orthogonal w
  last := B.last w
  T := (sel).S (B.Q w)
  graph := ((sel).member (B.Q w) (B.orthogonal w)).graph

theorem through (w : Sphere) : ((2 : ℝ) : WithTop ℝ) < (chart P d hs B w).T :=
  ((sel).member (B.Q w) (B.orthogonal w)).later

theorem trial (w : Sphere) :
    TrialPrefix P.Cp d.val.d.η.toReal d.val.g d.val.k (B.Q w)
      (chart P d hs B w).graph 2 P.D₀ :=
  P.trial d.val hs d.property sel _ (B.orthogonal w)

theorem agree (w : Sphere) (G : Chart d w) :
    G.T = (sel).S (B.Q w) ∧ G.S = (stripPhase).S w ∧
    EqOn G.u (spatial sel B w) G.S ∧
    (G.Q = B.Q w → EqOn G.f ((stripPhase).f w) (box 2)) ∧
    (∀ a : CutoffData.Spatial, G.U a = fun x => CutoffData.U a stripPhase (x,w)) ∧
    ∀ n : ℕ, EqOn (iteratedFDeriv ℝ n G.u) (iteratedFDeriv ℝ n (spatial sel B w)) G.S := by
  let H := chart P d hs B w
  have ht := through P d hs B w
  have hf : EqOn H.f ((stripPhase).f w) (box 2) := fun _ _ => rfl
  obtain ⟨hT,hS,he⟩ := G.overlap H
  obtain ⟨hS',he'⟩ := H.full stripPhase ht rfl hf
  have hh : G.S = (stripPhase).S w := hS.trans hS'
  refine ⟨hT,hh,fun x hx => (he hx).trans (he' (hS ▸ hx)),?_,?_,?_⟩
  · intro hQ z hz
    have hu := G.height_eq H hQ
    have ht' : ((2:ℝ):WithTop ℝ) < G.T := ht.trans_eq hT.symm
    exact (hu (show z ∈ strip (Parabolic.Continuation.domain (-2) G.T) from
      ⟨⟨hz.1.1,(WithTop.coe_le_coe.mpr hz.1.2).trans_lt ht'⟩,trivial⟩)).trans (hf hz)
  · exact fun a => (G.U_eq H a).trans (H.full_U stripPhase ht rfl hf a)
  · intro n x hx
    exact ((jets sel B G.orthogonal G.last G.graph (x := x) (hh ▸ hx)).2 n).symm

end Curvature.Initial.StripSelection
