import Curvature.Initial.ShellRound.Basic
import Curvature.Initial.Cap.Outer.Calculus

/-!
# Spatial smoothness of the angular frame entries

At order two the head and tail of the frame word give the
two tangent arguments. The correction in the round Hessian
is a radial derivative of a zero-homogeneous function.
-/

open Filter Metric Set Manifold
open scoped ContDiff Topology Matrix.Norms.Frobenius RealInnerProductSpace Real Manifold
noncomputable section

namespace Curvature.Initial.ShellRound
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Label Plane)
open Local.Rotation (Index)
open RotationCharts (Q coords)
open Strip (Uniform)
open StripSelection (Frame phase)
open SelectedAngular (Seed)
open CutoffData (R)
open InverseJets (Source Target Letter Restricted coordinates arguments xAxis parameterAxis)
open ShellAngular (family)
open OverlapCylinder (shell center)
open Sobolev (axis directional)
open ShellInverse (angle rep)
open CapArea (frame)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

variable {V : Seed} {w : Sphere} {x : Ambient} {j l : ℕ}

open SelectedRound (extension)
open Coercivity (radial)
local notation "I" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))
variable (hs : ContMDiffAt I 𝓘(ℝ,ℝ) ∞ V (x,w))

private def partial₂ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Ambient × Ambient → E) (p : Ambient × Ambient) :=
  fderiv ℝ (fun y => f (p.1,y)) p.2

private theorem partial₂_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Ambient × Ambient → E} {p : Ambient × Ambient}
    (hf : ContDiffAt ℝ ∞ f p) : ContDiffAt ℝ ∞ (partial₂ f) p := by
  apply ContDiffAt.fderiv (f := fun z : Ambient × Ambient => fun y => f (z.1,y))
    (g := Prod.snd) _ contDiffAt_snd (by simp : (∞:ℕ∞ω)+1 ≤ ∞)
  exact hf.comp (f := fun z : (Ambient × Ambient) × Ambient => (z.1.1,z.2)) (p,p.2)
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)

private theorem component_two_aux
    (he : ContDiffAt ℝ 2 (extension V) (x,w.val)) (a : Fin 2 → Fin 2) :
    component V w a x =
      fderiv ℝ (fderiv ℝ (Coercivity.ext (fun z => V (x,z)))) w.val
        (frame w (a 0)).val (frame w (a 1)).val := by
  have hh : ContDiffAt ℝ 2 (Coercivity.ext (fun z => V (x,z))) w.val :=
    he.comp (f := fun y => (x,y)) w.val (contDiffAt_const.prodMk contDiffAt_id)
  have hz : fderiv ℝ (Coercivity.ext (fun z => V (x,z))) w.val w.val = 0 :=
    Cap.Outer.radial_zero (f := fun z => V (x,z)) (hh.differentiableAt (by norm_num))
  have hv : (fun i => (frame w (a i)).val) =
      ![(frame w (a 0)).val,(frame w (a 1)).val] := by
    funext k
    fin_cases k <;> rfl
  rw [component,hv,Coercivity.jet_second hh,map_smul,hz,smul_zero,sub_zero]

include hs

theorem component_two (a : Fin 2 → Fin 2) :
    component V w a x =
      fderiv ℝ (fderiv ℝ (Coercivity.ext (fun z => V (x,z)))) w.val
        (frame w (a 0)).val (frame w (a 1)).val :=
  component_two_aux ((SelectedRound.smooth_extension hs).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)) a

theorem smooth_component (a : Fin l → Fin 2) (hl : l ≤ 2) :
    ContDiffAt ℝ ∞ (component V w a) x := by
  have he := SelectedRound.smooth_extension hs
  have hc : ContDiffAt ℝ ∞ (fun y : Ambient => (y,w.val)) x :=
    contDiffAt_id.prodMk contDiffAt_const
  interval_cases l
  · rw [show component V w a = fun y => V (y,w) from funext (component_zero V w a)]
    exact (hs.comp (f := fun y : Ambient => (y,w)) x
      (contMDiffAt_id.prodMk contMDiffAt_const)).contDiffAt
  · rw [show component V w a = _ from funext (component_one V w a)]
    exact ((partial₂_smooth he).comp x hc).clm_apply contDiffAt_const
  have hc' := (((partial₂_smooth (partial₂_smooth he)).comp x hc).clm_apply
    (contDiffAt_const (c := (frame w (a 0)).val))).clm_apply
      (contDiffAt_const (c := (frame w (a 1)).val))
  refine hc'.congr_of_eventuallyEq ?_
  have h₂ : ContDiffAt ℝ 2 (extension V) (x,w.val) :=
    he.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  filter_upwards [hc.continuousAt.eventually (h₂.eventually (by simp))] with y hy
  exact component_two_aux hy a

end Curvature.Initial.ShellRound
