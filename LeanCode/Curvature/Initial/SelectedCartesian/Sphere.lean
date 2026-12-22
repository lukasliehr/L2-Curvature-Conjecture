import Curvature.Initial.SelectedCartesian.Smooth

/-!
# Smooth angular maps in both metrics

Restrict the smooth radial representatives to the sphere. The
identity of the retraction there gives the actual angular fields.
-/

open Filter MeasureTheory Set Metric
open scoped ENNReal Real ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.SelectedCartesian
open Annulus (CutoffInput Parameters)
open Extension.Classical (Choices Setup)
open Angular (Sphere Space)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (Γ grad form field)
open Sobolev (classicalGradient Gradient axis)
open PacketInput (H2real)
open DiagonalCaps (H1real)
open ForcedStrip (Low)
open Continuity (frame length dV)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

open Manifold
open scoped Manifold
open Coercivity (radial radial_unit)

private theorem restrict {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : Sphere → Ambient → E} {x : Ambient}
    (h : ∀ w : Sphere, ContDiffAt ℝ ∞ (fun p : Ambient × Ambient => J (radial p.2) p.1) (x,w.val)) :
    ContMDiff (𝓡 2) 𝓘(ℝ,E) ∞ (fun w => J w x) := by
  intro w
  have hh : ContDiffAt ℝ ∞ (fun y => J (radial y) x) w.val :=
    (h w).comp (f := fun z => (x,z)) w.val (contDiffAt_const.prodMk contDiffAt_id)
  have he := hh.contMDiffAt.comp w ((contMDiff_coe_sphere (n := 2)) w)
  simpa only [Function.comp_def,radial_unit] using he

variable {g : Field} {u : Inversion.Seed} (r : Bounds.Regular g u) (x : Ambient)

theorem angular_normal :
    ContMDiff (𝓡 2) 𝓘(ℝ,Ambient) ∞ (fun w => r.N w x) :=
  restrict (J := r.N) fun w => radial_N r w x

theorem angular_a :
    ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun w => r.a w x) :=
  restrict (J := r.a) fun w => radial_a r w x

theorem angular_theta (v z : Ambient) :
    ContMDiff (𝓡 2) 𝓘(ℝ,ℝ) ∞ (fun w => r.theta w x v z) :=
  restrict (J := fun w y => r.theta w y v z) fun w => radial_theta r w x v z

end Curvature.Initial.SelectedCartesian
