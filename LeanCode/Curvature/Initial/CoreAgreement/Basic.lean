import Curvature.Initial.StripSelection
import Curvature.Initial.SelectedCartesian.Physical
import Curvature.Initial.ForcedStrip.Angular.Round

/-!
# The open core of the two graph metrics

For `st:fd089-2:selected-graphs`, take equality on the whole
product of the open ball with the angular sphere. The two
applications below use the very same incoming strip and cutoff.
There is no differentiation of a restricted characteristic function.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped Real ContDiff Topology Matrix.Norms.Frobenius Manifold RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.CoreAgreement
open Parabolic.Graph (Field Ambient Label Plane)
open Angular (Sphere planeAt)
open Annulus (Parameters CutoffInput)
open StripSelection (Frame phase)
open CutoffData (U)
open Extension.Classical (Setup Matrix3)
open Sobolev (axis classicalGradient)
open RicciCoordinates (form field)
open Inversion (Seed)
open ForcedStrip (Phase Datum Direction Types AmbientTensor)
open SelectedCartesian (core core_open)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {c : Extension.Classical.Choices} {A : Setup c} {p : Parameters A}
    {τ : Types} {CL ε : ℝ} {w : Sphere} {x : Ambient} {g h k : Field} {u : Seed}
    {F : Phase} {r : Bounds.Regular h u}

def thetaArray (r : Bounds.Regular h u) (w : Sphere) (x : Ambient) : AmbientTensor 0 2 :=
  WithLp.toLp 2 fun I => r.theta w x (axis (I.2 0)) (axis (I.2 1))

structure Match (g : Field) (F : Phase) (r : Bounds.Regular h u) : Prop where
  metric : EqOn h g core
  phase : ∀ w, EqOn (fun x => u (x,w)) (fun x => F.u (x,w)) core
  inside : ∀ w, core ⊆ F.inside w

section Selection
variable {η d L G : ℝ} (S : Strip.Uniform η d L G g k) (B : Frame)
    (a : CutoffData.Spatial)

theorem inside (w : Sphere) : core ⊆ (phase S B).inside w :=
  (ball_subset_ball (by norm_num : (3:ℝ)/4 ≤ 7/4)).trans (StripSelection.ball_subset S B w)

theorem identity (w : Sphere) :
    EqOn (fun x => U a (phase S B) (x,w)) (fun x => (phase S B).u (x,w)) core :=
  fun x hx => CutoffData.U_core a _ (StripSelection.ball_subset S B w)
    ((mem_ball_zero_iff.mp hx).le.trans (by norm_num))

theorem auxiliary (r : Bounds.Regular g (U a (phase S B))) : Match g (phase S B) r :=
  ⟨fun _ _ => rfl,identity S B a,inside S B⟩

theorem physical (D : CutoffInput p) (S : Strip.Uniform η d L G D.g D.k) (B : Frame)
    (a : CutoffData.Spatial) (r : Bounds.Regular D.h (U a (phase S B))) :
    Match D.g (phase S B) r :=
  ⟨fun _ hx => (D.inner (mem_ball_zero_iff.mp hx).le).1.symm,identity S B a,inside S B⟩

end Selection

section Germs
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f b : Ambient → E} (he : EqOn f b core)
include he

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem germ (hx : x ∈ core) : f =ᶠ[𝓝 x] b :=
  he.eventuallyEq_of_mem (core_open.mem_nhds hx)

theorem jets (n : ℕ) :
    EqOn (iteratedFDeriv ℝ n f) (iteratedFDeriv ℝ n b) core :=
  fun _ hx => ((germ he hx).iteratedFDeriv ℝ n).eq_of_nhds

theorem gradient : EqOn (classicalGradient f) (classicalGradient b) core :=
  SelectedCartesian.gradient_eq core_open he

end Germs

namespace Match
variable (m : Match g F r)
include m

theorem strip (w : Sphere) (hx : x ∈ core) : F.S w ∈ 𝓝 x :=
  mem_of_superset ((F.open_inside w).mem_nhds (m.inside w hx)) fun _ hy => hy.1

theorem derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f b : Ambient → E} (he : EqOn f b core) (w : Sphere) :
    EqOn (fderiv ℝ f) (fderivWithin ℝ b (F.S w)) core := by
  intro x hx
  rw [fderivWithin_of_mem_nhds (m.strip w hx),(germ he hx).fderiv_eq]

theorem du (w : Sphere) : EqOn (Optical.Dx u w) (F.du w) core :=
  m.derivative (m.phase w) w

theorem scalar {f b : Ambient → ℝ} (he : EqOn f b core) (w : Sphere) :
    EqOn (r.cartesian.grad f) (F.gradScalar g w b) core := by
  intro x hx
  change (form (h x)).inverse (fderiv ℝ f x) = _
  rw [Phase.gradScalar,m.metric hx,m.derivative he w hx]

theorem grad (w : Sphere) :
    EqOn (r.cartesian.grad (r.phase w).u) (F.gradient g w) core :=
  m.scalar (m.phase w) w

theorem lapse (w : Sphere) : EqOn (r.a w) (F.a g w) core := by
  intro x hx
  change (Continuity.length (h x) (r.cartesian.grad (r.phase w).u x))⁻¹ = _
  rw [m.metric hx,m.grad w hx]
  rfl

theorem normal (w : Sphere) : EqOn (r.N w) (F.N g w) core :=
  fun _ hx => congrArg₂ (· • ·) (m.lapse w hx) (m.grad w hx)

theorem project (w : Sphere) (hx : x ∈ core) (v : Ambient) :
    r.project w x v = F.projection g w x v := by
  change v - r.cartesian.dot x (r.N w x) v • r.N w x = _
  rw [r.cartesian.symmetric (mem_univ x)]
  change v - form (h x) v (r.N w x) • r.N w x = _
  rw [m.metric hx,m.normal w hx]
  rfl

theorem tangential {f b : Ambient → ℝ} (he : EqOn f b core) (w : Sphere) :
    EqOn (r.tangential w f) (F.dP g w b) core := by
  intro x hx
  change r.project w x (r.cartesian.grad f x) = _
  rw [m.project w hx,m.scalar he w hx]
  rfl

end Match
end Curvature.Initial.CoreAgreement
