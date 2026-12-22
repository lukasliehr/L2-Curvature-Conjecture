import Curvature.Initial.HorizontalGraph.Realization
import Curvature.Initial.IncomingAll

/-!
# Comparing fields at a single graph direction

Lemma `st:fd062-2:products`. Determine the lapse from the
normalization of the pulled-back gradient. The vertical part of
the velocity drops out of the horizontal drift even at the caps.
-/

open Filter MeasureTheory Set Matrix
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.HorizontalGraph
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ slope metric horizontal)
open RicciCoordinates (Mat form)
open Sobolev (axis)
open Local (rotate)
open Continuity (times box)
open ForcedStrip (Phase)
open HorizontalCalculus (Coeff LeafData symbols)
open StripParabolic.Transport (position)
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {C ε d : ℝ} {g k : Field} {F : Phase} {w : Sphere} {S : WithTop ℝ}
    {u : Continuity.Incoming (rotate (F.Q w) g) (rotate (F.Q w) k) S}
    (H : TrialPrefix C ε g k (F.Q w) u 2 d) (he : EqOn (F.f w) u.solution.f (box 2))

include H he

theorem normal_lapse {z : Label} (hz : z ∈ box 2) :
    F.a g w (F.X w z) = Continuity.a (rotate (F.Q w) g) u.solution.f u.solution.dt z ∧
    F.N g w (F.X w z) = euclideanOperator (F.Q w)
      (Parabolic.Graph.normal (rotate (F.Q w) g) u.solution.f z) := by
  let G := rotate (F.Q w) g
  let f := u.solution.f
  let dt := u.solution.dt
  let v := F.gradient g w (F.X w z)
  let t := Continuity.a G f dt z
  let n := Parabolic.Graph.normal G f z
  have ht : 0 < t := StripParabolic.lapse_pos H.measures hz
  have hg (x) := H.prepared.positive x
  have hn : euclideanOperator (F.Q w) n = t • v := by
    apply (RicciCoordinates.form_invertible (hg (F.X w z)).det_pos.ne').injective
    ext1 r
    obtain ⟨r,rfl⟩ := (Local.iso (F.orthogonal w)).surjective r
    rw [Local.iso_apply,map_smul,_root_.smul_apply,smul_eq_mul]
    unfold v
    rw [ForcedStrip.S2.form_gradient hg,du H he hz,position he hz,← Local.form_rotate]
    change form (G (Φ f z)) (Parabolic.Graph.N _ _) _ = t * (_ * _)
    rw [Parabolic.Graph.form_N (H.measures.definite _)]
    have ht' := H.measures.positive z hz
    have hw := Parabolic.Graph.W_pos (H.measures.definite (Φ f z)) (slope f z)
    change _ = (dt z / Parabolic.Graph.W _ _) * (_ * _)
    unfold G f dt at *
    field_simp
  have hu : form (g (F.X w z)) (euclideanOperator (F.Q w) n)
      (euclideanOperator (F.Q w) n) = 1 := by
    rw [position he hz,← Local.form_rotate]
    exact Parabolic.Graph.form_N_self (H.measures.definite _) _
  rw [hn,map_smul,map_smul,_root_.smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq] at hu
  have ha : F.a g w (F.X w z) = t := by
    have hv : form (g (F.X w z)) v v = (t^2)⁻¹ := eq_inv_of_mul_eq_one_right hu
    change (√(form (g (F.X w z)) v v))⁻¹ = t
    rw [hv,Real.sqrt_inv,Real.sqrt_sq ht.le,inv_inv]
  exact ⟨ha,by rw [Phase.N,ha]; exact hn.symm⟩

theorem drift {z : Label} (hz : z ∈ box 2) :
    F.foot w (F.drift g w (F.X w z)) =
      -IncomingCoefficients.B (rotate (F.Q w) g) u.solution.f u.solution.dt z := by
  obtain ⟨ha,hn⟩ := normal_lapse H he hz
  have hz' : horizontal (axis 2) = 0 := IncomingCoefficients.horizontal_zero
  rw [Phase.drift,ha,hn,Phase.foot,EntireGraph.foot,map_sub,map_smul,map_smul,
    ← F.last w,← euclideanOperator_mul,F.orthogonal,euclideanOperator_one,
    ← euclideanOperator_mul,F.orthogonal,euclideanOperator_one,map_sub,map_smul,map_smul,
    hz',smul_zero,zero_sub]
  rfl

variable {s : ℝ} (ht : s ∈ times 2)
include ht

omit H in
theorem slope_eq (y : Plane) : slope (F.f w) (s,y) = slope u.solution.f (s,y) :=
  Local.Maximal.slice_slope (fun _ => he ⟨ht,trivial⟩) y

omit H in
theorem push (y : Plane) (i : Fin 2) :
    F.push w s y (axis i) = euclideanOperator (F.Q w)
      (Parabolic.Graph.X (slope u.solution.f (s,y)) i) := by
  change fderiv ℝ (EntireGraph.F (F.Q w) (fun u => F.f w (s,u))) y (axis i) = _
  rw [EntireGraph.tangent (F.slice w ht),← F.slope_eq w ht y,slope_eq he ht,
    Parabolic.Graph.lift_axis]

theorem gamma_eq : F.gamma g w s = fun y => metric (rotate (F.Q w) g) u.solution.f (s,y) :=
  StripParabolic.Transport.metric_eq H.measures he ht

theorem rho_eq (y : Plane) :
    F.rho g w s y = Continuity.rho (rotate (F.Q w) g) u.solution.f (s,y) :=
  congrArg (fun A : Mat 2 => √A.det) (congrFun (gamma_eq H he ht) y)

end Curvature.Initial.HorizontalGraph
