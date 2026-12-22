import Curvature.Initial.StripSelection.Choice

/-!
# Selection of the incoming strip for a cutoff input

Lemma `st:fg057-1:selection`. One preparation is chosen for every
positive input below the stated threshold, uniformly in direction.
The same order-64 heat profile and Fourier cutoffs are retained.
The spatial cutoff remains arbitrary, and all horizontal frames
give the same inverse and continuous spatial jets.
-/

open scoped Manifold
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


structure Result : Prop where
  prepared : Continuity.Prepared P.Cp d.val.d.η.toReal d.val.g d.val.k
  through : ∀ w, ((2:ℝ):WithTop ℝ) < (chart P d hs B w).T
  trial : ∀ w, TrialPrefix P.Cp d.val.d.η.toReal d.val.g d.val.k (B.Q w)
    (chart P d hs B w).graph 2 P.D₀
  initial : ∀ w y, (stripPhase).f w (-2,y) = -2
  positive : ∀ w z, z ∈ box 2 → 0 < (stripPhase).dt w z
  margin : ∀ w, ball (0:Ambient) (7/4) ⊆ (stripPhase).inside w
  regular : S2 stripPhase
  joint : ContMDiffOn (𝓘(ℝ,Ambient).prod (𝓡 2)) 𝓘(ℝ,ℝ) ∞
    (stripPhase).u (stripPhase).interiorSet
  continuous : ∀ w n, ContinuousOn (iteratedFDeriv ℝ n (spatial sel B w)) ((stripPhase).S w)
  independence : ∀ w (G : Chart d w),
    G.T = (sel).S (B.Q w) ∧ G.S = (stripPhase).S w ∧
    EqOn G.u (spatial sel B w) G.S ∧
    (G.Q = B.Q w → EqOn G.f ((stripPhase).f w) (box 2)) ∧
    (∀ a : CutoffData.Spatial, G.U a = fun x => CutoffData.U a stripPhase (x,w)) ∧
    ∀ n : ℕ, EqOn (iteratedFDeriv ℝ n G.u) (iteratedFDeriv ℝ n (spatial sel B w)) G.S

theorem selected : Result P d hs B :=
  ⟨P.prepared d.val hs d.property,through P d hs B,trial P d hs B,
    fun w => ((stripPhase).pre w).start,fun w => ((stripPhase).pre w).positive,
    ball_subset sel B,s2 sel B,smooth_joint sel B,continuous_jet sel B,agree P d hs B⟩

theorem selection (a : CutoffData.Choices p) :
    ∃ P : Preparation p, P.dyadic = a.dyadic ∧
      P.dyadic.cutoff = Heat.Bands.Cutoff.standard ∧
      P.Cp = max a.C₀ (√2 * P.Cdata) ∧
      P.threshold = min P.εL (min 1 (Parabolic.Continuation.Threshold.ε / (3*P.Cp))) ∧
      0 < P.threshold ∧
      ∀ (d : Datum p) (hs : d.val.d.η.toReal ≤ P.threshold) (B : Frame), Result P d hs B := by
  obtain ⟨P,hD,hP⟩ := SelectedStrip.of_cutoff a
  exact ⟨P,hD,(congrArg Dyadic.cutoff hD).trans a.standard,hP,
    P.threshold_eq,P.threshold_pos,selected P⟩

end Curvature.Initial.StripSelection
