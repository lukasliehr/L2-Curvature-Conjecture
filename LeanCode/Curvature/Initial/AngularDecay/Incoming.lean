import Curvature.Initial.AngularDecay.Normal
import Curvature.Initial.ForcedStrip.Angular.Collar

/-!
# Incoming values from the affine collar

The fixed spatial point remains in the collar for an open interval
of angles. The three angular lapse fields vanish there, and hence
on the incoming face by continuity.
-/

open Filter Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.AngularDecay
open Angular (Sphere)
open Parabolic.Graph (Field Ambient Label Plane Φ)
open Parabolic.Continuation.Weight (power power_pos)
open Continuity (times box)
open ForcedStrip (Phase Direction S2 Regular JointRegular AmbientTensor)
open Sobolev (axis)
open RicciCoordinates (Mat form field)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {F : Phase} {g k : Field} {w : Sphere} {d : Direction w}
variable {V E G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

open ForcedStrip (collar open_collar collar_exterior regular_incoming collar_arc Jet)
open Parabolic.Graph (Data form_one)

private theorem collar_one (hg : Data 1 g k) {x : Ambient} (hx : x ∈ collar w) :
    F.a g w x = 1 := by
  have hm := (open_collar w).mem_nhds hx
  have hs : F.S w ∈ 𝓝 x := mem_of_superset hm fun _ hy => (F.collar_inverse w hy).1.1
  have h₁ := (hg.exterior x (collar_exterior hx)).1
  have he : (fun y => F.u (y,w)) =ᶠ[𝓝 x] form (g x) w.val := by
    filter_upwards [hm] with y hy
    rw [h₁,form_one,real_inner_comm]
    exact (F.collar_inverse w hy).2
  have hd : F.du w x = form (g x) w.val := by
    rw [Phase.du,fderivWithin_of_mem_nhds hs,he.fderiv_eq]
    exact (form (g x) w.val).hasFDerivAt.fderiv
  have hh : F.gradient g w x = w.val := by
    rw [Phase.gradient,hd]
    exact (RicciCoordinates.form_invertible (hg.positive x).det_pos.ne').inverse_apply_self _
  rw [Phase.a,hh,h₁,form_one]
  simp

open Parabolic.Graph (Data form_one)
namespace ArcChart

variable (B : ArcChart F w d)

variable (hg : Data 1 g k) (hs : S2 F)
include hg hs

include B

theorem affine {x : Ambient} (hx : x ∈ collar w) :
    F.v w g d x = 0 ∧ F.secondLapse w g d x = 0 := by
  refine ((B.lapse hg hs).regular.jet d hs (F.collar_inverse w hx).1).eq
    (Jet.const 1) ?_
  filter_upwards [collar_arc d hx] with t ht using collar_one hg ht

theorem affine_r {x : Ambient} (hx : x ∈ collar w) : F.r w g d x = 0 := by
  have hm := (open_collar w).mem_nhds hx
  have he : F.v w g d =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hm] with y hy using (B.affine hg hs hy).1
  have h₁ : F.S w ∈ 𝓝 x := mem_of_superset hm fun _ hy => (F.collar_inverse w hy).1.1
  rw [Phase.r,F.nScalar_eq hg.positive,fderivWithin_of_mem_nhds h₁,he.fderiv_eq]
  simp

theorem incoming {x : Ambient} (hx : x ∈ F.P w (-2)) :
    F.v w g d x = 0 ∧ F.secondLapse w g d x = 0 ∧ F.r w g d x = 0 := by
  have hl := (B.lapse hg hs).regular
  have hv : Regular (F.S w) (F.v w g d) := hl.variation hs d 1
  have hw : Regular (F.S w) (F.secondLapse w g d) := hl.variation hs d 2
  have hr : Regular (F.S w) (F.r w g d) := by
    have he : F.r w g d = fun y => fderivWithin ℝ (F.v w g d) (F.S w) y (F.N g w y) :=
      funext fun _ => F.nScalar_eq hg.positive _ _ _
    rw [he]
    exact (hv.differential (F.unique w)).apply ((B.normal hg hs).regular.restrict w)
  exact ⟨regular_incoming hv (fun _ hy => (B.affine hg hs hy).1) hx,
    regular_incoming hw (fun _ hy => (B.affine hg hs hy).2) hx,
    regular_incoming hr (fun _ hy => B.affine_r hg hs hy) hx⟩

end ArcChart
end Curvature.Initial.AngularDecay
