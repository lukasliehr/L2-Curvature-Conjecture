import Curvature.Initial.OverlapCylinder.Geometry

/-!
# A common cylinder on the normalized shell

Lemma `st:fd096-2:overlap-cylinder`. The cylinder center uses the
actual inverse of the selected maximal strip. Its horizontal
coordinates may be taken in any orthogonal chart of the direction.
The center, solutions and thresholds are independent of any proposed
upper derivative order.
-/

open Filter MeasureTheory Metric Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.OverlapCylinder
open Parabolic.Graph (Field Ambient Label Plane Φ point slope strip horizontal vertical)
open Parabolic.Continuation (remainder)
open Parabolic.Interior (Event Q D)
open Angular (Sphere)
open Annulus (Parameters CutoffInput)
open Continuity (times box Prefix)
open Extension.Classical (Setup Matrix3)
open Strip (Uniform)
open StripSelection (Frame phase)
open SelectedStrip (Preparation)

set_option maxHeartbeats 450000
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}
    {f dt : Label → ℝ} {M η : ℝ} {z z₀ : Event} {x : Ambient}

open StripSelection (ball_subset axes_region axes_phase)
open ForcedStrip (Phase)
open Sobolev (axis)

def center (F : Phase) (w : Sphere) (R : Matrix3) (x : Ambient) : Event :=
  (F.u (x,w),horizontal (euclideanOperator Rᵀ x))

section Frame
variable {e D₀ CL CG : ℝ} {g k : Field} {R : Matrix3} {w : Sphere}
    (U : Uniform e D₀ CL CG g k) (B : Frame)
    (hR : Rᵀ*R = 1) (hw : euclideanOperator R (axis 2) = w.val)

theorem inside (hx : x ∈ shell) : x ∈ (phase U B).inside w :=
  ball_subset U B w (mem_ball_zero_iff.mpr (by linarith only [hx.2]))

include hw hR

theorem inverse_center (hx : x ∈ shell) :
    let a := center (phase U B) w R x
    a ∈ box 2 ∧ euclideanOperator R (Φ (U.member R hR).graph.solution.f a) = x ∧
      Φ (U.member R hR).graph.solution.f a ∈ shell := by
  have hm := (inside U B (w := w) hx).1
  obtain ⟨⟨s,y⟩,hz,he⟩ := (axes_region U B hR hw x).mp hm
  have ht := (WithTop.coe_le_coe.mpr hz.1.2).trans_lt (U.member R hR).later
  have hi : center (phase U B) w R x = (s,y) := by
    rw [center,axes_phase U B hR hw hm,Strip.Charts.physical,Function.comp_apply,← he,
      Parabolic.Graph.horizontal_Φ,← GraphExtension.Phi_at (f :=
        (U.member R hR).graph.solution.f) hz.1.1 y,Strip.Charts.identity _ ht y]
  dsimp only
  rw [hi,he,Continuity.Transport.transpose_right hR]
  refine ⟨hz,rfl,?_⟩
  have hr : Rᵀᵀ * Rᵀ = 1 := by rw [transpose_transpose,mul_eq_one_comm.mp hR]
  simpa only [shell,mem_setOf,Local.norm_map hr] using hx

end Frame

variable (P : Preparation p) (d : CutoffInput p) (hs : d.d.η.toReal ≤ threshold P)
    (U : Uniform d.d.η.toReal P.D₀ P.CL P.CG d.g d.k)
    (B : Frame) {R : Matrix3} {w : Sphere}

include hs

theorem cylinder (hR : Rᵀ*R = 1) (hw : euclideanOperator R (axis 2) = w.val)
    (hx : x ∈ shell) :
    Cylinder (U.member R hR).graph.solution.f (K P) d.d.η.toReal
      (center (phase U B) w R x) := by
  obtain ⟨hz,_,he⟩ := inverse_center U B hR hw hx
  exact (estimate P d hs U hR).cylinder hz he

theorem selected (w : Sphere) (hx : x ∈ shell) :
    Result ((phase U B).f w) ((phase U B).dt w) (K P) d.d.η.toReal ∧
    Cylinder ((phase U B).f w) (K P) d.d.η.toReal ((phase U B).labels w x) :=
  ⟨estimate P d hs U (B.orthogonal w),cylinder P d hs U B (B.orthogonal w) (B.last w) hx⟩

omit hs in
theorem uniform (P : Preparation p) :
    ∃ M : ℝ, 1 ≤ M ∧ ∃ η₀ ∈ Ioc (0:ℝ) P.threshold,
      ∀ a : SelectedStrip.Datum P, 0 < a.ε → a.ε ≤ η₀ →
      ∀ (B : Frame) (R : Matrix3) (hR : Rᵀ*R = 1), euclideanOperator R (axis 2) = a.w.val →
        let v := a.uniform.member R hR
        Result v.graph.solution.f v.graph.solution.dt M a.ε ∧
        ∀ x ∈ shell, Cylinder v.graph.solution.f M a.ε (center (phase a.uniform B) a.w R x) :=
  ⟨K P,K_one P,threshold P,threshold_mem P,fun a _ h B _ hR hw =>
    ⟨estimate P a.input h a.uniform hR,fun _ hx => cylinder P a.input h a.uniform B hR hw hx⟩⟩

end Curvature.Initial.OverlapCylinder
