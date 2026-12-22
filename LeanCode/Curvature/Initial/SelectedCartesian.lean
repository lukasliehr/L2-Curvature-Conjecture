import Curvature.Initial.SelectedCartesian.Angular
import Curvature.Initial.SelectedCartesian.Sphere

/-!
# Cartesian and angular controls on the selected graphs

In `st:fd089-2:selected-graphs`, `normal` bounds the auxiliary
normal error in H² and the first Cartesian derivative in L⁴.
Combine the spatially restricted estimates for the angular arrays
and transfer the core to the physical metric by equality of germs.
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

variable {c : Choices} {S : Setup c} {p : Parameters S} {C Cm : ℝ} {D : CutoffInput p}
    {u : Inversion.Seed}
local notation "ε" => D.d.η.toReal

variable (r : Bounds.Regular D.g u) (R : Bounds.Regular D.h u) (w : Sphere)
    {A : ℝ}

theorem theta_core : EqOn (dTheta r w) (dTheta R w) core := by
  have hh : EqOn D.g D.h core := fun x hx => (D.inner (mem_ball_zero_iff.mp hx).le).1
  intro x hx
  have ht (z : Sphere) : r.theta z x = R.theta z x :=
    (PhysicalSeed.core r R (hh.eventuallyEq_of_mem (core_open.mem_nhds hx)) z).2.2
  apply PiLp.ext
  rintro ⟨i,j,k⟩
  rw [dTheta_apply,dTheta_apply]
  simp_rw [ht]

structure AngularBounds (r : Bounds.Regular D.g u) (R : Bounds.Regular D.h u) (w : Sphere)
    (C : ℝ) : Prop where
  lapse : H1real (da r w) ≤ ENNReal.ofReal (C * ε)
  normal : H1real (dN r w) ≤ ENNReal.ofReal (C * ε)
  theta : H1real (dTheta r w) ≤ ENNReal.ofReal (C * ε)
  physical : H1real (dTheta R w) ≤ ENNReal.ofReal (C * ε)

theorem angular (hc : 0 ≤ C) (ha : 0 ≤ A)
    (hi : FirstBounds inner (da r w) C ε)
    (hn : FirstBounds inner (dN r w) C ε)
    (ht : FirstBounds inner (dTheta r w) C ε)
    (hi' : FirstBounds outer (da r w) A ε)
    (hn' : FirstBounds outer (dN r w) A ε)
    (ht' : FirstBounds outer (dTheta r w) A ε)
    (hp' : FirstBounds outer (dTheta R w) A ε) :
    AngularBounds (D := D) r R w (2 * (C + A)) :=
  ⟨hi.combine hi' ((da_smooth r w).of_le (by simp)) hc ha ENNReal.toReal_nonneg,
   hn.combine hn' ((dN_smooth r w).of_le (by simp)) hc ha ENNReal.toReal_nonneg,
   ht.combine ht' ((dTheta_smooth r w).of_le (by simp)) hc ha ENNReal.toReal_nonneg,
   (ht.core_eq (theta_core r R w)).combine hp' ((dTheta_smooth R w).of_le (by simp))
      hc ha ENNReal.toReal_nonneg⟩

theorem physical_of_bounds (h : Result (r.N w) w C ε) (hc : 0 ≤ C) (ha : 0 ≤ A)
    (ho : FirstBounds outer (classicalGradient (R.N w)) A ε) :
    H1real (classicalGradient (R.N w)) ≤ ENNReal.ofReal (2 * (C + A) * ε) :=
  physical r R w h hc ha ho.value ho.gradient

end Curvature.Initial.SelectedCartesian
