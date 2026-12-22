import Curvature.Initial.SelectedAngular.Basic
import Curvature.Initial.ForcedStrip.Angular.Mixed
import Curvature.Initial.ForcedStrip.Angular.Round
import Curvature.Initial.ForcedStrip.Angular.Unit

/-!
# Spatial differentials of the phase and its first two angular jets

For `st:initial-bounds:selected-phase:angular`, all three differentials are taken at a
fixed physical point of the open strip. Joint smoothness allows
the angular derivatives to commute with the spatial differential.
The metric stays fixed and the affine phase contributes its own
great-circle jet in each of the three orders.
-/

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace
noncomputable section

namespace Curvature.Initial.SelectedGradient
open Angular (Sphere)
open ForcedStrip (Phase Types Direction Datum JointRegular Jet)
open Parabolic.Graph (Field Ambient)
open RicciCoordinates (form)
open CutoffData (R)
open SelectedAngular (jet)

set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1536
set_option backward.isDefEq.respectTransparency false

variable {τ : Types} {CL ε : ℝ} {g k : Field} {F : Phase} {w : Sphere}
    {x : Ambient} (H : Datum τ CL ε g k F) (d : Direction w) (hx : x ∈ F.inside w)

include H

private theorem regular : JointRegular F (fun z y => R F (y,z)) := by
  have hh : JointRegular F (fun z y => ⟪y,z.val⟫) := by
    intro z y _
    exact ⟨univ,fun p => ⟪p.1,p.2⟫,isOpen_univ,mem_univ _,
      (contDiff_fst.inner ℝ contDiff_snd).contDiffOn,fun _ _ _ _ => rfl⟩
  exact H.inverse.joint_u.sub hh

include hx

theorem differentiable_zero : DifferentiableAt ℝ (fun y => R F (y,w)) x :=
  (((regular H).restrict w).smooth.contDiffAt (F.strip_mem w hx)).differentiableAt (by simp)

theorem jet_germ (i : ℕ) :
    jet (R F) w d i =ᶠ[𝓝 x] F.variation w d (fun z y => R F (y,z)) i := by
  filter_upwards [(F.open_inside w).eventually_mem hx] with y hy
  exact ((regular H).variation_inside H.inverse d i hy).symm

theorem smooth (i : ℕ) : ContDiffAt ℝ ∞ (jet (R F) w d i) x :=
  (((regular H).variation H.inverse d i).smooth.contDiffAt (F.strip_mem w hx)).congr_of_eventuallyEq
    (jet_germ H d hx i)

theorem differentiable (i : ℕ) : DifferentiableAt ℝ (jet (R F) w d i) x :=
  (smooth H d hx i).differentiableAt (by simp)

theorem zero : Optical.Dx (R F) w x =
    form (g x) ((F.a g w x)⁻¹ • F.N g w x) - innerSL ℝ w.val := by
  have he : (fun y => R F (y,w)) = (fun y => F.u (y,w)) - ⇑(innerSL ℝ w.val) :=
    funext fun _ => congrArg (_ - ·) (real_inner_comm _ _)
  have hd := ((H.inverse.smooth_u w).contDiffAt (F.strip_mem w hx)).differentiableAt (by simp)
  have ha := (H.inverse.a_pos H.ambient.data.positive w hx.1).ne'
  rw [Optical.Dx,he,(hd.hasFDerivAt.sub (innerSL ℝ w.val).hasFDerivAt).fderiv,
    Phase.N,inv_smul_smul₀ ha,ForcedStrip.S2.form_gradient H.ambient.data.positive,
    Phase.du,fderivWithin_of_mem_nhds (F.strip_mem w hx)]

local notation "a" => F.a g w x
local notation "N" => F.N g w x
local notation "v" => F.v w g d x
local notation "W" => F.W w g d x
local notation "Z" => F.Z w g d x
local notation "b" => F.secondLapse w g d x

theorem variations :
    fderiv ℝ (jet (R F) w d 1) x =
      form (g x) (a⁻¹ • W - (a⁻¹^2 * v) • N) - innerSL ℝ d.e ∧
    fderiv ℝ (jet (R F) w d 2) x =
      form (g x) (a⁻¹ • Z - (2 * a⁻¹^2 * v) • W +
        (2 * a⁻¹^3 * v^2 - a⁻¹^2 * b) • N) - innerSL ℝ (-w.val) := by
  have hl := (H.lapse_jet d hx).inv (H.inverse.a_pos H.ambient.data.positive w hx.1).ne'
  have hn := (hl.smul (H.normal_jet d hx)).linear (form (g x))
  have hh := hn.sub (d.arc_jet.linear (innerSL ℝ))
  have he := ((regular H).differential_jet H d hx).eq hh
    ((H.inverse.arc_inside d hx).mono fun t ht => by
      dsimp only
      rw [fderivWithin_of_mem_nhds (F.strip_mem (d.arc t) ht)]
      exact zero H ht)
  rw [(jet_germ H d hx 1).fderiv_eq,(jet_germ H d hx 2).fderiv_eq,
    ← fderivWithin_of_mem_nhds (F.strip_mem w hx) (f := F.variation w d _ 1),
    ← fderivWithin_of_mem_nhds (F.strip_mem w hx) (f := F.variation w d _ 2),he.1,he.2]
  constructor <;> congr 2 <;> module

theorem first :
    fderiv ℝ (jet (R F) w d 1) x =
      form (g x) (a⁻¹ • W - (a⁻¹^2 * v) • N) - innerSL ℝ d.e :=
  (variations H d hx).1

theorem second :
    fderiv ℝ (jet (R F) w d 2) x =
      form (g x) (a⁻¹ • Z - (2 * a⁻¹^2 * v) • W +
        (2 * a⁻¹^3 * v^2 - a⁻¹^2 * b) • N) - innerSL ℝ (-w.val) :=
  (variations H d hx).2

end Curvature.Initial.SelectedGradient
