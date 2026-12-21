import Curvature.Initial.ForcedStrip.Cap.Regular
import Curvature.Initial.ForcedStrip.Finiteness

/-!
# Angular derivatives up to both strip faces

Definition 49.5 (`st:initial-angular:setting`), parts (P1) and (Q).
The angular derivatives here are taken at fixed ambient points.
No finiteness hypothesis or smooth choice of the rotating frame
enters the identification of their boundary restrictions.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Initial.ForcedStrip.S2
open Angular (Sphere)
open Parabolic.Graph (Field Ambient)

variable {CL ε : ℝ} {F : Phase} {g k : Field} (h : S2 F) (H : S1 CL ε g k)
    {w : Sphere} (d : Direction w)
include h H

theorem lapse_variation (n : ℕ) :
    Regular (F.S w) (F.variation w d (F.a g) n) ∧
    ∀ x ∈ F.inside w, F.variation w d (F.a g) n x =
      iteratedDeriv n (fun t => F.a g (d.arc t) x) 0 :=
  ⟨(h.joint_a H).variation h d n,fun _ hx => (h.joint_a H).variation_inside h d n hx⟩

theorem normal_variation (n : ℕ) :
    Regular (F.S w) (F.variation w d (F.N g) n) ∧
    ∀ x ∈ F.inside w, F.variation w d (F.N g) n x =
      iteratedDeriv n (fun t => F.N g (d.arc t) x) 0 :=
  ⟨(h.joint_N H).variation h d n,fun _ hx => (h.joint_N H).variation_inside h d n hx⟩

theorem theta_variation (n : ℕ) :
    Regular (F.S w) (F.variation w d (F.thetaArray g) n) ∧
    ∀ x ∈ F.inside w, F.variation w d (F.thetaArray g) n x =
      iteratedDeriv n (fun t => F.thetaArray g (d.arc t) x) 0 :=
  ⟨(h.joint_thetaArray H).variation h d n,
    fun _ hx => (h.joint_thetaArray H).variation_inside h d n hx⟩

theorem regular_v : Regular (F.S w) (F.v w g d) :=
  (h.lapse_variation H d 1).1

theorem regular_r : Regular (F.S w) (F.r w g d) :=
  h.regular_nScalar H (h.regular_v H d)

theorem regular_secondLapse : Regular (F.S w) (F.secondLapse w g d) :=
  (h.lapse_variation H d 2).1

theorem regular_W : Regular (F.S w) (F.W w g d) :=
  (h.normal_variation H d 1).1

theorem regular_Z : Regular (F.S w) (F.Z w g d) :=
  (h.normal_variation H d 2).1

theorem regular_T₁ : Regular (F.S w) (F.T₁ w g d) :=
  (h.theta_variation H d 1).1

theorem regular_T₂ : Regular (F.S w) (F.T₂ w g d) :=
  (h.theta_variation H d 2).1

theorem regular_firstRemainder : Regular (F.S w) (F.firstRemainder w g d) :=
  (h.regular_W H d).post (φ := fun z => z - d.e) (contDiff_id.sub contDiff_const)

theorem regular_secondRemainder : Regular (F.S w) (F.secondRemainder w g d) :=
  (h.regular_Z H d).post (φ := fun z => z + w.val) (contDiff_id.add contDiff_const)

end Curvature.Initial.ForcedStrip.S2
