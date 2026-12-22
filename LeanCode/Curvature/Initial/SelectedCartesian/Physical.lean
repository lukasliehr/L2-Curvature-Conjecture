import Curvature.Initial.SelectedCartesian.Normal
import Curvature.Initial.PhysicalSeed.Core

/-!
# Physical normal velocity in H¹

On the open core use equality of germs in the two metrics. The
complement estimates concern the derivatives themselves, including
the boundary. The Fourier norm is taken on the global field.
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

def core := ball (0:Ambient) (3/4)
def outer := volume.restrict coreᶜ

theorem core_open : IsOpen core := isOpen_ball

theorem mem_outer {x : Ambient} : x ∈ coreᶜ ↔ 3/4 ≤ ‖x‖ := by
  rw [mem_compl_iff,core,mem_ball_zero_iff,not_lt]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Ambient → E} {a b d e : ℝ≥0∞}

theorem gradient_eq {U : Set Ambient} (hu : IsOpen U) (hh : EqOn f g U) :
    EqOn (classicalGradient f) (classicalGradient g) U := by
  intro x hx
  rw [classicalGradient,classicalGradient,(hh.eventuallyEq_of_mem (hu.mem_nhds hx)).fderiv_eq]

omit [NormedSpace ℝ E] in
theorem core_lp (hh : EqOn f g core) (ha : eLpNorm f 2 volume ≤ a) :
    eLpNorm g 2 (volume.restrict core) ≤ a := by
  rw [eLpNorm_congr_ae ((ae_restrict_mem core_open.measurableSet).mono fun _ hx => hh.symm hx)]
  exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ha

theorem transfer {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F G : Ambient → V} (hg : ContDiff ℝ 1 G) (hh : EqOn F G core)
    (ha : eLpNorm F 2 volume ≤ a) (hb : eLpNorm (classicalGradient F) 2 volume ≤ b)
    (hd : eLpNorm G 2 outer ≤ d) (he : eLpNorm (classicalGradient G) 2 outer ≤ e) :
    H1real G ≤ (a + d) + (b + e) :=
  h1_split core_open.measurableSet hg (core_lp hh ha)
    (core_lp (gradient_eq core_open hh) hb) hd he

variable {c : Choices} {S : Setup c} {p : Parameters S} {C Cm : ℝ} {D : CutoffInput p}
    {u : Inversion.Seed}
local notation "ε" => D.d.η.toReal

theorem agree (r : Bounds.Regular D.g u) (R : Bounds.Regular D.h u) (w : Sphere) :
    EqOn (r.N w) (R.N w) core := by
  have hh : EqOn D.g D.h core := fun x hx => (D.inner (mem_ball_zero_iff.mp hx).le).1
  exact fun _ hx =>
    (PhysicalSeed.normal_germ r R (hh.eventuallyEq_of_mem (core_open.mem_nhds hx)) w).self_of_nhds

theorem physical (r : Bounds.Regular D.g u) (R : Bounds.Regular D.h u) (w : Sphere)
    (h : Result (r.N w) w C ε) {A : ℝ} (hc : 0 ≤ C) (ha : 0 ≤ A)
    (h₁ : eLpNorm (classicalGradient (R.N w)) 2 outer ≤ ENNReal.ofReal (A * ε))
    (h₂ : eLpNorm (classicalGradient (classicalGradient (R.N w))) 2 outer ≤
      ENNReal.ofReal (A * ε)) :
    H1real (classicalGradient (R.N w)) ≤ ENNReal.ofReal (2 * (C + A) * ε) := by
  have hp : 0 ≤ ε := ENNReal.toReal_nonneg
  refine (transfer ((Cap.gradient_smooth (normal_smooth R w)).of_le (by simp))
    (gradient_eq core_open (agree r R w)) h.first h.second h₁ h₂).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Curvature.Initial.SelectedCartesian
