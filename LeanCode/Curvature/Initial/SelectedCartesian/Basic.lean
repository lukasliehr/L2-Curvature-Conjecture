import Curvature.Initial.AuxiliaryMetric

/-!
# Cartesian representations of the graph normal derivatives

Use the ambient Christoffel operator in every slot. The second
covariant derivative differentiates the whole first derivative
endomorphism and includes the correction on its covariant slot.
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

def firstLength (M : Double.Metric) (V : Ambient → Ambient) (x : Ambient) :=
  √(∑ i, M.length x (M.nabla V x (frame (M.g x) i)) ^ 2)

def second (M : Double.Metric) (V : Ambient → Ambient) (x U Y : Ambient) :=
  fderiv ℝ (M.nabla V) x U Y + M.Γ x U (M.nabla V x Y) - M.nabla V x (M.Γ x U Y)

def secondLength (M : Double.Metric) (V : Ambient → Ambient) (x : Ambient) :=
  √(∑ i, ∑ j, M.length x (second M V x (frame (M.g x) i) (frame (M.g x) j)) ^ 2)

def error (V : Ambient → Ambient) (w : Sphere) (x : Ambient) := V x - w.val

structure Result (V : Ambient → Ambient) (w : Sphere) (C ε : ℝ) : Prop where
  h2 : H2real (error V w) ≤ ENNReal.ofReal (C * ε)
  four : eLpNorm (classicalGradient V) 4 volume ≤ ENNReal.ofReal (C * ε)
  first : eLpNorm (classicalGradient V) 2 volume ≤ ENNReal.ofReal (C * ε)
  second : eLpNorm (classicalGradient (classicalGradient V)) 2 volume ≤ ENNReal.ofReal (C * ε)
  h1 : H1real (classicalGradient V) ≤ ENNReal.ofReal (C * ε)

theorem normal_smooth {g : Field} {u : Inversion.Seed} (r : Bounds.Regular g u) (w : Sphere) :
    ContDiff ℝ (∞:ℕ∞ω) (r.N w) := by
  let M := r.cartesian
  let q := r.phase w
  have hd : ContDiff ℝ (∞:ℕ∞ω) M.dot :=
    contDiffOn_univ.mp (RicciCoordinates.field_regular r.metric.smooth.contDiffOn)
  have hi : ContDiff ℝ (∞:ℕ∞ω) (fun x => (M.dot x).inverse) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    exact (M.invertible (mem_univ x)).contDiffAt_map_inverse.comp x hd.contDiffAt
  have ha : ContDiff ℝ (∞:ℕ∞ω) (M.grad q.u) :=
    hi.clm_apply ((r.spatial w).fderiv_right (by simp))
  have hp (x : Ambient) := M.pos (mem_univ x) (q.nonzero x (mem_univ x))
  have hl : ContDiff ℝ (∞:ℕ∞ω) q.a :=
    ((((hd.clm_apply ha).clm_apply ha).sqrt (fun x => (hp x).ne')).inv
      (fun x => (Real.sqrt_pos.mpr (hp x)).ne'))
  exact hl.smul ha

end Curvature.Initial.SelectedCartesian
